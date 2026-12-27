import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s34999 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424567) (lf 8117450172732132589576) (lf 57349)) (node (lf 12953329821) (lf 1135009371618508858) (lf 1098997067743658026) (lf 12953329821)) (node (lf 56630687948871) (lf 1116992774421282870) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584194667) (lf 12818186276) (lf 7584194667) (lf 7584194667))) (node (node (lf 1188963496839159812) (lf 3195235) (lf 9003001976861882023948) (lf 1188963496839159812)) (node (lf 4094042125) (lf 95660598820880) (lf 9002956961756329164850) (lf 4094042125)) (node (lf 50033618231379) (lf 963870382258569270) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130791) (lf 1044957720505810986) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013723795) (lf 10939383824) (lf 9002893894868871446548) (lf 12013723795)) (node (lf 7852040213) (lf 7516880912) (lf 7852040213) (lf 7852040213)) (node (lf 104576584825608357357895706) (lf 138546787516500) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68726792364093) (lf 122610043519032) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51129505521685) (lf 107214867333178) (lf 990895278289027108) (lf 51129505521685)) (node (lf 68723839311931) (lf 119854284357656) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876069) (lf 1004403881369075724) (lf 1876069) (lf 1876069)) (node (lf 17249050873) (lf 1062972121162809418) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1204359) (lf 3522881) (lf 76969035464716) (lf 1204359)) (node (lf 100617059377319) (lf 117660831105102) (lf 891813885987192880) (lf 100617059377319)) (node (lf 14564253833) (lf 119858042454100) (lf 14564253833) (lf 14564253833)) (node (lf 62129722695729) (lf 122609103093796) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13624254603) (lf 3482023) (lf 747678905225494548) (lf 13624254603)) (node (lf 131403384938639) (lf 85767544340496) (lf 9003002001051137835064) (lf 131403384938639)) (node (lf 133605361344659) (lf 1116994970223018042) (lf 133605361344659) (lf 133605361344659)) (node (lf 13872496543863466164280) (lf 122609640030256) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 85771907383428) (lf 107212852920344) (lf 8707908119275567382548) (lf 85771907383428)) (node (lf 135801968418983) (lf 864776894657298456) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057693) (lf 122608834625599) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104664527069) (lf 990895278490615868) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 103914654638229) (lf 864786796906020910) (lf 1098993765584617508) (lf 103914654638229)) (node (lf 106115557187741) (lf 1116985077034582044) (lf 106115557187741) (lf 106115557187741)) (node (lf 16443547845) (lf 1044940126306500620) (lf 16443547845) (lf 16443547845)) (node (lf 3293449) (lf 129756869156972) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630683653) (lf 3260747) (lf 7231889365801174908940) (lf 4630683653)) (node (lf 101166412513416) (lf 13087146068) (lf 990899676335603760) (lf 101166412513416)) (node (lf 12175256455500754599946) (lf 819750795330633774) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16443662547) (lf 122606686961702) (lf 16443662547) (lf 16443662547))) (node (node (lf 3154255887) (lf 3416479) (lf 945837291111579668) (lf 3154255887)) (node (lf 11216124835161333678096) (lf 819750793317302288) (lf 972892981386952772) (lf 11216124835161333678096)) (node (lf 12544308438262509879364) (lf 981890278326222912) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 141303956185273) (lf 1004403883919212594) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14429905047) (lf 119859854393368) (lf 97859890708516) (lf 14429905047)) (node (lf 8120639513) (lf 136350717116440) (lf 8120639513) (lf 8120639513)) (node (lf 1827035) (lf 891787499385962504) (lf 1827035) (lf 1827035)) (node (lf 1007711) (lf 1004423676336767044) (lf 1007711) (lf 1007711))) (node (node (lf 221207) (lf 1135002774548742190) (lf 882796790993518630) (lf 221207)) (node (lf 1564847) (lf 864776896805077020) (lf 1564847) (lf 1564847)) (node (lf 9076870068535266164902) (lf 860285395295158292) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490073) (lf 630578717038575624) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9597689991) (lf 3490135) (lf 972878683977482252) (lf 9597689991)) (node (lf 1053937981793255562) (lf 1135026965952036954) (lf 1044956066809086000) (lf 1053937981793255562)) (node (lf 1810629) (lf 1116988373153480750) (lf 1810629) (lf 1810629)) (node (lf 112434676557187077582389332) (lf 1098983323579875366) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10035244958226898321416) (lf 10938941456) (lf 7748461254658811691028) (lf 10035244958226898321416)) (node (lf 7852204083) (lf 102260219002896) (lf 9002956974950468698186) (lf 7852204083)) (node (lf 9076798002144061571270) (lf 119853210615886) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980599019) (lf 1062954527366152242) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107127827) (lf 107212853329948) (lf 118759201587236) (lf 6107127827)) (node (lf 94905178124558541550600218) (lf 1116998268757737496) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106994141370981130044981282) (lf 666609717040283660) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023615) (lf 1004423676470984774) (lf 2023615) (lf 2023615))) (node (node (lf 1237135) (lf 1116999922186387510) (lf 118758664699946) (lf 1237135)) (node (lf 565315) (lf 1134992876326617116) (lf 565315) (lf 565315)) (node (lf 7315742763) (lf 118760074805268) (lf 7315742763) (lf 7315742763)) (node (lf 3326247) (lf 828737101985251336) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548869) (lf 3359035) (lf 990910674404868104) (lf 548869)) (node (lf 352291) (lf 963877535526600768) (lf 828760191729549360) (lf 352291)) (node (lf 12027736546106338197510) (lf 102265856589882) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16980484325) (lf 105015708942372) (lf 16980484325) (lf 16980484325))) (node (node (lf 1138699) (lf 3178857) (lf 81367081975828) (lf 1138699)) (node (lf 7315365925) (lf 5234688016) (lf 9003056040948131495986) (lf 7315365925)) (node (lf 50033483997203) (lf 1116992771199991862) (lf 50033483997203) (lf 50033483997203)) (node (lf 16577880247) (lf 1099000916034355242) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161436819) (lf 117660831105040) (lf 972888580119150612) (lf 14161436819)) (node (lf 11363716799950965997588) (lf 119853210615824) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 9224371956933029675162) (lf 119854284406874) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672121417788) (lf 1098983324787834936) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51131384569877) (lf 13087604820) (lf 945863679390810148) (lf 51131384569877)) (node (lf 4094124061) (lf 138546787385368) (lf 4094124061) (lf 4094124061)) (node (lf 7047258149) (lf 882782499154460684) (lf 7047258149) (lf 7047258149)) (node (lf 3162371) (lf 122610043732050) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597579) (lf 3227973) (lf 891789696731217932) (lf 1597579)) (node (lf 127005875314855) (lf 10939662414) (lf 1062950674377408560) (lf 127005875314855)) (node (lf 15638143173) (lf 138549740404820) (lf 15638143173) (lf 15638143173)) (node (lf 13577312605488510992432) (lf 14496292900) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 13624500363) (lf 3277173) (lf 765693303735009300) (lf 13624500363)) (node (lf 1071961176664227982) (lf 95668786282512) (lf 9002893916859104002108) (lf 1071961176664227982)) (node (lf 1089990970752647314) (lf 1135009369001033786) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136905775554777) (lf 14967046192) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 85771907383428) (lf 100066497314840) (lf 828753594659684388) (lf 85771907383428)) (node (lf 9076653869361651925142) (lf 85769423388696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12839492372788973043740) (lf 860264503768612872) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445872513900345131228) (lf 1062952873400983612) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121506572181645) (lf 95663149137955) (lf 134154915053604) (lf 121506572181645)) (node (lf 105565801365660) (lf 783712103512260636) (lf 105565801365660) (lf 105565801365660)) (node (lf 7986815079) (lf 1062926485121916940) (lf 7986815079) (lf 7986815079)) (node (lf 3375377) (lf 134155385634932) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10000375941) (lf 3457359) (lf 801717702841729036) (lf 10000375941)) (node (lf 1044936279962468488) (lf 138549404860500) (lf 118760543928368) (lf 1044936279962468488)) (node (lf 15772377291) (lf 864786791604420654) (lf 15772377291) (lf 15772377291)) (node (lf 16846315731) (lf 860290894061338662) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301985295) (lf 3539325) (lf 1062930883168043028) (lf 5301985295)) (node (lf 92487031319406406267060242) (lf 95663954444304) (lf 9002956971651933814852) (lf 92487031319406406267060242)) (node (lf 65426781003847) (lf 1116998268757999680) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445854497302812360888) (lf 882803389875388466) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 31337759285257) (lf 136350381572120) (lf 108856349163556) (lf 31337759285257)) (node (lf 136901614297257) (lf 95665028186136) (lf 136901614297257) (lf 136901614297257)) (node (lf 12987084341976450695200) (lf 1004418174752014344) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 115457138689183988937637950) (lf 1062957277017636932) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 778263) (lf 864791194952532022) (lf 118758396264486) (lf 778263)) (node (lf 96718788228421268288241696) (lf 85768350056476) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1621357445551800420) (lf 1004403881905946644) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3440925) (lf 666607514057605128) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208351879) (lf 3178845) (lf 7305757406889440149516) (lf 11208351879)) (node (lf 4094042155) (lf 13087146080) (lf 1099005860212703280) (lf 4094042155)) (node (lf 1810573) (lf 837769593765707830) (lf 1810573) (lf 1810573)) (node (lf 1135043461982863588) (lf 122606955397162) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1204243) (lf 11275624464) (lf 9002839851673342902292) (lf 1204243)) (node (lf 3422855189) (lf 105558351282192) (lf 1044953874899468370) (lf 3422855189)) (node (lf 9076798001593970114710) (lf 981902372551442516) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315707) (lf 860290895269298232) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361555) (lf 89620667432988) (lf 1098976173398310948) (lf 10537361555)) (node (lf 103916399583387) (lf 6443089944) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876163) (lf 122604942032908) (lf 1876163) (lf 1876163)) (node (lf 9445859000902036996286) (lf 1062972120894373958) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8191210140627507527822) (lf 878307492936286266) (lf 1098971775351783466) (lf 8191210140627507527822)) (node (lf 1614019) (lf 864786797241565230) (lf 1614019) (lf 1614019)) (node (lf 109412288176133265261412394) (lf 1004423673115541524) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3457327) (lf 1098953083654012936) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 286739) (lf 3506491) (lf 6272559594774731063308) (lf 286739)) (node (lf 1466531) (lf 105564055928896) (lf 945853783786012720) (lf 1466531)) (node (lf 1035945575395639430) (lf 105564391473216) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584210991) (lf 107764957872164) (lf 7584210991) (lf 7584210991))) (node (node (lf 2885804043) (lf 3506539) (lf 882786895388770324) (lf 2885804043)) (node (lf 1433647) (lf 6442647568) (lf 9002857885863061717048) (lf 1433647)) (node (lf 102158438020456222141603906) (lf 8043645209526441345082) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9150697582724241866934) (lf 122607894986800) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5704425491) (lf 13087014928) (lf 9002956945263654748180) (lf 5704425491)) (node (lf 93696104730989123407855638) (lf 7516979216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555817045) (lf 138546787516512) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105067245757) (lf 1004410481660166204) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 85837127663781805736280084) (lf 11275624560) (lf 1062957271447273508) (lf 85837127663781805736280084)) (node (lf 4362575901) (lf 819747501627588636) (lf 4362575901) (lf 4362575901)) (node (lf 7852564549) (lf 909804096918732812) (lf 7852564549) (lf 7852564549)) (node (lf 3227907) (lf 1062964968028889170) (lf 3227907) (lf 3227907)))) (node (node (node (lf 872488965) (lf 3162439) (lf 1062926485121433612) (lf 872488965)) (node (lf 6715398561535624495238) (lf 117658683621460) (lf 118759872757808) (lf 6715398561535624495238)) (node (lf 1908873) (lf 119858042503258) (lf 1908873) (lf 1908873)) (node (lf 1990771) (lf 122610311200804) (lf 1990771) (lf 1990771))) (node (node (lf 1140957189) (lf 3424633) (lf 8707628896098669903892) (lf 1140957189)) (node (lf 7583703087) (lf 11274928144) (lf 9002956967253887303740) (lf 7583703087)) (node (lf 51132995624981) (lf 105560633098304) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905775325369) (lf 129749620351024) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5838675991) (lf 105564055535640) (lf 93461709930532) (lf 5838675991)) (node (lf 4362543159) (lf 102265856147480) (lf 4362543159) (lf 4362543159)) (node (lf 139103053766813) (lf 105012487553032) (lf 139103053766813) (lf 139103053766813)) (node (lf 9335178535360133824700) (lf 1004411581708681284) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8117414157133615939732) (lf 963877534318641198) (lf 1062977062656868388) (lf 8117414157133615939732)) (node (lf 138551351550108) (lf 819740901605031964) (lf 138551351550108) (lf 138551351550108)) (node (lf 16040927463) (lf 105013292859412) (lf 16040927463) (lf 16040927463)) (node (lf 3522833) (lf 1062972122370768988) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1105927) (lf 3195219) (lf 891789696731316236) (lf 1105927)) (node (lf 3154468875) (lf 117660831318102) (lf 1098989367538040880) (lf 3154468875)) (node (lf 1810635) (lf 963865983540953134) (lf 1810635) (lf 1810635)) (node (lf 2007157) (lf 1004413778718703654) (lf 2007157) (lf 2007157))) (node (node (lf 9346855575561) (lf 3441023) (lf 7231925398996240449556) (lf 9346855575561)) (node (lf 837769598262853778) (lf 837769590141796368) (lf 8707908145663846449220) (lf 837769598262853778)) (node (lf 12618104422856248573974) (lf 9298276011418640646208) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9445854496202495295672) (lf 1004413779524010034) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10330428896601853558792) (lf 107213659275292) (lf 120952453464100) (lf 10330428896601853558792)) (node (lf 136352328261814) (lf 100063074762776) (lf 136352328261814) (lf 136352328261814)) (node (lf 876645) (lf 1004423672310235144) (lf 876645) (lf 876645)) (node (lf 2105567) (lf 1099000917779185732) (lf 2105567) (lf 2105567))) (node (node (lf 1319063) (lf 963870386754863158) (lf 6936804525309719674918) (lf 1319063)) (node (lf 141300197728441) (lf 85768350105628) (lf 141300197728441) (lf 141300197728441)) (node (lf 136904835915945) (lf 882786897200971796) (lf 136904835915945) (lf 136904835915945)) (node (lf 3408159) (lf 7748299118475156291592) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13356032135) (lf 3375457) (lf 8707709956493916209164) (lf 13356032135)) (node (lf 2885984269) (lf 136350381572208) (lf 8707691962986127622194) (lf 2885984269)) (node (lf 15906414733) (lf 9298023804341949300790) (lf 15906414733) (lf 15906414733)) (node (lf 138555110105316) (lf 882810541734133802) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 5570224147) (lf 100066497314832) (lf 8117414150532183326740) (lf 5570224147)) (node (lf 4094107669) (lf 105559559241744) (lf 1098999269853921372) (lf 4094107669)) (node (lf 51133398278219) (lf 119853210615892) (lf 51133398278219) (lf 51133398278219)) (node (lf 9298289549712696230074) (lf 1004410481391730744) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550627475) (lf 1116982328255512604) (lf 990893079265738788) (lf 12550627475)) (node (lf 7010609527555859234970) (lf 6443139096) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892547) (lf 860280996711710732) (lf 1892547) (lf 1892547)) (node (lf 8658067553) (lf 1004418179181199434) (lf 8658067553) (lf 8658067553))) (node (node (lf 4362346525) (lf 963877535123947578) (lf 8707691958588081111082) (lf 4362346525)) (node (lf 1613893) (lf 95668786823214) (lf 1613893) (lf 1613893)) (node (lf 15906726059) (lf 1062930883168428052) (lf 15906726059) (lf 15906726059)) (node (lf 3309873) (lf 828737101985349640) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 8707529812508821061644) (lf 1204357)) (node (lf 10846928735012479320070) (lf 1135012670153392192) (lf 1062947375842476080) (lf 10846928735012479320070)) (node (lf 1777863) (lf 11275075662) (lf 1777863) (lf 1777863)) (node (lf 16040911023) (lf 108858027065380) (lf 16040911023) (lf 16040911023))) (node (node (lf 5033517067) (lf 3375473) (lf 990873288056274964) (lf 5033517067)) (node (lf 91277957943850287122137102) (lf 92369445945360) (lf 972892980581646392) (lf 91277957943850287122137102)) (node (lf 102158438020456222074355730) (lf 102261024473146) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 70926621122665) (lf 122608700391472) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5704458261) (lf 136352529055760) (lf 1098997066267262996) (lf 5704458261)) (node (lf 135802102669491) (lf 138546787516432) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398294557) (lf 14965792804) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224719069) (lf 1004418178241675324) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 86322065875085) (lf 138551552704636) (lf 1098987168514752548) (lf 86322065875085)) (node (lf 499741) (lf 92369446404124) (lf 499741) (lf 499741)) (node (lf 16443580645) (lf 118756651819020) (lf 16443580645) (lf 16443580645)) (node (lf 3326211) (lf 120960775348316) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409392645) (lf 3342663) (lf 765688905688498188) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 6443139107) (lf 891820483057057840) (lf 8486322024707295297670)) (node (lf 58829979639883) (lf 138549740404832) (lf 58829979639883) (lf 58829979639883)) (node (lf 8255332435) (lf 129755190755364) (lf 8255332435) (lf 8255332435))) (node (node (lf 10537246853) (lf 3187075) (lf 846758097833033748) (lf 10537246853)) (node (lf 4362477585) (lf 11275075600) (lf 9003002003250161090620) (lf 4362477585)) (node (lf 64327672045637) (lf 105560633147456) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905641238745) (lf 134153237332016) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12282159251) (lf 10939432984) (lf 118758664650788) (lf 12282159251)) (node (lf 66524816023607) (lf 117659019165720) (lf 66524816023607) (lf 66524816023607)) (node (lf 794719) (lf 860280996443275272) (lf 794719) (lf 794719)) (node (lf 1056879) (lf 1004418178778546244) (lf 1056879) (lf 1056879))) (node (node (lf 270363) (lf 95668451278894) (lf 6936741474914936373286) (lf 270363)) (node (lf 516143) (lf 9297996768450533867548) (lf 516143) (lf 516143)) (node (lf 16040911015) (lf 1004396185324437524) (lf 16040911015) (lf 16040911015)) (node (lf 3375385) (lf 1099005865245966440) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4764803079) (lf 3424597) (lf 1062926485121531916) (lf 4764803079)) (node (lf 129205167055019) (lf 119857707090010) (lf 120960775323696) (lf 129205167055019)) (node (lf 13624713357) (lf 1116988373153251374) (lf 13624713357) (lf 13624713357)) (node (lf 66528306045013) (lf 1004423674323501094) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 26939175837705) (lf 107212852977692) (lf 8707664924895688933396) (lf 26939175837705)) (node (lf 8929061901273685835922) (lf 100062001020944) (lf 1098997069622706246) (lf 8929061901273685835922)) (node (lf 135804250415255) (lf 7516880974) (lf 135804250415255) (lf 135804250415255)) (node (lf 8255332443) (lf 122610043469874) (lf 8255332443) (lf 8255332443))) (node (node (lf 1946378259) (lf 837759151358033948) (lf 828760191729549348) (lf 1946378259)) (node (lf 33539064487979) (lf 105558753935384) (lf 33539064487979) (lf 33539064487979)) (node (lf 843843) (lf 1062924286098661384) (lf 843843) (lf 843843)) (node (lf 2056415) (lf 1004418178912763974) (lf 2056415) (lf 2056415))) (node (node (lf 1269911) (lf 107214598307894) (lf 828755793683021866) (lf 1269911)) (node (lf 9445602264933595545760) (lf 981870487116922908) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16712016041) (lf 909808494965243924) (lf 16712016041) (lf 16712016041)) (node (lf 3522847) (lf 9002677715489687502856) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13745036271621) (lf 3490145) (lf 8117513225325939146764) (lf 13745036271621)) (node (lf 7315218445) (lf 1135043456478969976) (lf 8707709977384637136946) (lf 7315218445)) (node (lf 43435743043599) (lf 100062001266742) (lf 43435743043599) (lf 43435743043599)) (node (lf 8121147447) (lf 118760074985514) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 105557411520528) (lf 972885281584218132) (lf 10134659219)) (node (lf 7852204053) (lf 5637783568) (lf 7852204053) (lf 7852204053)) (node (lf 67626072694859) (lf 7516979284) (lf 67626072694859) (lf 67626072694859)) (node (lf 70926889558109) (lf 1004413779926663224) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 14698373275) (lf 95668787241006) (lf 882808885621522468) (lf 14698373275)) (node (lf 9224227823600260169882) (lf 981902372551442456) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990851) (lf 860285394758287372) (lf 1990851) (lf 1990851)) (node (lf 8658034753) (lf 990902975072010314) (lf 8658034753) (lf 8658034753))) (node (node (lf 6509830169) (lf 102265521045562) (lf 9002857878166480322602) (lf 6509830169)) (node (lf 11953940565910645915652) (lf 100066833104950) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846250155) (lf 105014500835364) (lf 16846250155) (lf 16846250155)) (node (lf 3506485) (lf 1098953083654111240) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 90117) (lf 3473719) (lf 9002893888271801679880) (lf 90117)) (node (lf 12886220956) (lf 1135014320964337722) (lf 9003001993354556440618) (lf 12886220956)) (node (lf 47834057990151) (lf 1135007172930797622) (lf 47834057990151) (lf 47834057990151)) (node (lf 8389533805) (lf 14965669924) (lf 8389533805) (lf 8389533805))) (node (node (lf 11342520455) (lf 3228003) (lf 8707908114877520871436) (lf 11342520455)) (node (lf 7315365937) (lf 100059182202896) (lf 1062968271261499442) (lf 7315365937)) (node (lf 63227757764691) (lf 963870383332311094) (lf 63227757764691) (lf 63227757764691)) (node (lf 16712130775) (lf 1062954526829281322) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161207443) (lf 13086867472) (lf 972886381095862292) (lf 14161207443)) (node (lf 11363464596172407341076) (lf 136347495596048) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 138003407855819) (lf 1135043453861691476) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658419804) (lf 1004423675531460664) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51129505521677) (lf 107215269986368) (lf 1044938474622779428) (lf 51129505521677)) (node (lf 499771) (lf 1135026961187029016) (lf 499771) (lf 499771)) (node (lf 7315726437) (lf 846753702135431180) (lf 7315726437) (lf 7315726437)) (node (lf 17249050817) (lf 1099000918181838922) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1597575) (lf 3547567) (lf 828739301008506892) (lf 1597575)) (node (lf 96218610196615) (lf 119859854393422) (lf 118759604289584) (lf 96218610196615)) (node (lf 1777861) (lf 11275075668) (lf 1777861) (lf 1777861)) (node (lf 70926084153393) (lf 115461539381284) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 11476787339) (lf 3506545) (lf 6936723450620822208532) (lf 11476787339)) (node (lf 855780147877691534) (lf 85768349646864) (lf 7748515319844572790844) (lf 855780147877691534)) (node (lf 1089990970954113218) (lf 9150566947541339553850) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13872528070710259417144) (lf 14496030768) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 85771907383428) (lf 13087604760) (lf 9003056024455457079316) (lf 85771907383428)) (node (lf 135801968320663) (lf 85767544340504) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725718556701) (lf 122609103093823) (lf 68725718556701) (lf 68725718556701)) (node (lf 139104664527037) (lf 1004423675799896124) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 103914654638221) (lf 878307492130979886) (lf 120960775323684) (lf 103914654638221)) (node (lf 139101174472891) (lf 1134999475544096796) (lf 139101174472891) (lf 139101174472891)) (node (lf 1099008067021611204) (lf 1044912086343999500) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3326217) (lf 129756868477023) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630814725) (lf 3293515) (lf 972870987395973132) (lf 4630814725)) (node (lf 127555698237606) (lf 136347495596067) (lf 1044942872669356080) (lf 127555698237606)) (node (lf 12175328513094792527882) (lf 819750797209681966) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16443662515) (lf 860285396503117862) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301739535) (lf 3441021) (lf 118757188304916) (lf 5301739535)) (node (lf 1466419) (lf 837765192095219728) (lf 8117513256112264724548) (lf 1466419)) (node (lf 12544200348022960848916) (lf 981890279399964736) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 141303956054201) (lf 860290894866645042) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 963870385950048390) (lf 13087014936) (lf 101158828245028) (lf 963870385950048390)) (node (lf 66524816023577) (lf 138549740404760) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827031) (lf 1004411577682149384) (lf 1827031) (lf 1827031)) (node (lf 974959) (lf 1044942878508122180) (lf 974959) (lf 974959))) (node (node (lf 221199) (lf 1135014320159031342) (lf 891803990382477350) (lf 221199)) (node (lf 1581121) (lf 864776897878818844) (lf 1581121) (lf 1581121)) (node (lf 1908841) (lf 801722103908155412) (lf 1908841) (lf 1908841)) (node (lf 3244315) (lf 630578717843881992) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10134560903) (lf 3359067) (lf 8707691942095406694412) (lf 10134560903)) (node (lf 1053944578863022218) (lf 7516979235) (lf 1062970465587003440) (lf 1053944578863022218)) (node (lf 1941701) (lf 1135002771931398190) (lf 1941701) (lf 1941701)) (node (lf 139104933028083) (lf 1099000915765919782) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10035244966473436872716) (lf 13086425104) (lf 972878684514353172) (lf 10035244966473436872716)) (node (lf 4094058533) (lf 102261024309264) (lf 9003002010946742485066) (lf 4094058533)) (node (lf 8191327264458147414166) (lf 7516979278) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980599003) (lf 1062972119552196658) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107127819) (lf 107212853379100) (lf 990889780730806308) (lf 6107127819)) (node (lf 103916399648939) (lf 5637783576) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892581) (lf 1004384090159480844) (lf 1892581) (lf 1892581)) (node (lf 1958111) (lf 1044943972181205062) (lf 1958111) (lf 1958111))) (node (node (lf 1826967) (lf 1135007172595253302) (lf 990885382684278826) (lf 1826967)) (node (lf 581699) (lf 1116978477548830748) (lf 581699) (lf 581699)) (node (lf 7449960523) (lf 118757188689940) (lf 7449960523) (lf 7449960523)) (node (lf 3457325) (lf 846751500763168776) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 90119) (lf 3391803) (lf 1062968268442927112) (lf 90119)) (node (lf 417827) (lf 981891934036115520) (lf 846774590507466800) (lf 417827)) (node (lf 12027736550504384708614) (lf 105564391243840) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 138554371817700) (lf 122607894986788) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1812045835) (lf 3211625) (lf 801722100888141844) (lf 1812045835)) (node (lf 7315169293) (lf 5637341200) (lf 9003074055346641010738) (lf 7315169293)) (node (lf 63228026216531) (lf 1135007169977909302) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577781975) (lf 97860763140144) (lf 16577781975) (lf 16577781975))) (node (node (lf 7748434236364146507923) (lf 119857706909712) (lf 972892978165727252) (lf 7748434236364146507923)) (node (lf 1499191) (lf 119854284357648) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029609626) (lf 1117012562409160794) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792886373586534460) (lf 1099000916973879352) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 51131384569869) (lf 117660831776854) (lf 118760409694244) (lf 51131384569869)) (node (lf 8389107771) (lf 136347495825432) (lf 8389107771) (lf 8389107771)) (node (lf 7852630117) (lf 1004410478438940684) (lf 7852630117) (lf 7852630117)) (node (lf 3187075) (lf 990907373118521426) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335443) (lf 3260741) (lf 118756651335692) (lf 1335443)) (node (lf 100617059360903) (lf 13087146062) (lf 1098979471933243440) (lf 100617059360903)) (node (lf 14564237449) (lf 117659019247702) (lf 14564237449) (lf 14564237449)) (node (lf 13577380161132323242032) (lf 14967046180) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 7453250302387237781643) (lf 3309941) (lf 6567806583544469602324) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 100066832859152) (lf 8707773033276978577468) (lf 8781505959233624260750)) (node (lf 8929206034056095482002) (lf 1116994970223247418) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775554745) (lf 120952655151152) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10470203524) (lf 107214597963800) (lf 846767993437601828) (lf 10470203524)) (node (lf 9076653869361651826838) (lf 1116978477548142616) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12839492374438441811996) (lf 630578720997998600) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 9445872513900345131196) (lf 1062972120223285308) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 121508719730837) (lf 95668451049518) (lf 1044956066809085988) (lf 121508719730837)) (node (lf 138551351550138) (lf 783712104586002460) (lf 138551351550138) (lf 138551351550138)) (node (lf 7047274567) (lf 1062972117002059788) (lf 7047274567) (lf 7047274567)) (node (lf 3408145) (lf 1044956066809110620) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13221601413) (lf 3490127) (lf 828739301008605196) (lf 13221601413)) (node (lf 127555698237576) (lf 138551552344148) (lf 1062958370958917680) (lf 127555698237576)) (node (lf 14698504331) (lf 864786793483468846) (lf 14698504331) (lf 14698504331)) (node (lf 16846315699) (lf 1004406082137194534) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745222795) (lf 3359103) (lf 1098959680723877908) (lf 11745222795)) (node (lf 102816619585683) (lf 95665028186128) (lf 990910678431400004) (lf 102816619585683)) (node (lf 47834326425623) (lf 1135012667535917120) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445854497302812229816) (lf 1004410480989077554) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 84626873552489231146975240) (lf 136352529055768) (lf 111055640854564) (lf 84626873552489231146975240)) (node (lf 136902151184553) (lf 1116988373152940056) (lf 136902151184553) (lf 136902151184553)) (node (lf 12987084341976450695200) (lf 118756383383560) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105595) (lf 1062957271447494724) (lf 2105595) (lf 2105595))) (node (node (lf 778255) (lf 878307492667850806) (lf 990883183661023270) (lf 778255)) (node (lf 96718788228421268288176160) (lf 1116978477548552220) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1621361843598311524) (lf 860290892853379092) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3490077) (lf 666607514862911496) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355835527) (lf 3244381) (lf 972880883000770572) (lf 13355835527)) (node (lf 3288686605) (lf 136352529055840) (lf 1099008059235991600) (lf 3288686605)) (node (lf 1941645) (lf 864791189650931766) (lf 1941645) (lf 1941645)) (node (lf 138555110105330) (lf 860285396771553322) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 1812111379) (lf 13087604752) (lf 7453331363877431509012) (lf 1812111379)) (node (lf 7852154917) (lf 105558753935376) (lf 1098997070428012626) (lf 7852154917)) (node (lf 16711885015) (lf 117654187327572) (lf 16711885015) (lf 16711885015)) (node (lf 16846250203) (lf 1004406083345154104) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361547) (lf 107212853477404) (lf 846777889042399268) (lf 10537361547)) (node (lf 138001394393259) (lf 7516831768) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876131) (lf 860278797688422412) (lf 1876131) (lf 1876131)) (node (lf 2105473) (lf 1098987173548294214) (lf 2105473) (lf 2105473))) (node (node (lf 1318945) (lf 102265520767034) (lf 6936777505910978658346) (lf 1318945)) (node (lf 1630403) (lf 95668786593838) (lf 1630403) (lf 1630403)) (node (lf 16040960235) (lf 1044916484390510612) (lf 16040960235) (lf 16040960235)) (node (lf 3506479) (lf 765686706665242632) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 666609713886167052) (lf 77978150488493595035746308)) (node (lf 303109) (lf 107215269527616) (lf 118759201587248) (lf 303109)) (node (lf 1630405) (lf 1116998271979421760) (lf 1630405) (lf 1630405)) (node (lf 7449960527) (lf 107758515421220) (lf 7449960527) (lf 7449960527))) (node (node (lf 5033287691) (lf 3244397) (lf 891794094777729044) (lf 5033287691)) (node (lf 26941189349415) (lf 7516389392) (lf 7748515317645549535288) (lf 26941189349415)) (node (lf 102157552558725185994768402) (lf 864793389479493690) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2039929) (lf 105015977410608) (lf 2039929) (lf 2039929))) (node (node (lf 1946361877) (lf 10939662352) (lf 990910675210174484) (lf 1946361877)) (node (lf 93696104730989123407757334) (lf 136347495694352) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057755) (lf 1135043453861691488) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067180253) (lf 891816086688284732) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 85837127663781805736280076) (lf 13087604848) (lf 1098986069003108388) (lf 85837127663781805736280076)) (node (lf 8389140541) (lf 837761900137103388) (lf 8389140541) (lf 8389140541)) (node (lf 7852564517) (lf 1004413776973873164) (lf 7852564517) (lf 7852564517)) (node (lf 3285391) (lf 1062972121699680338) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409359877) (lf 3211591) (lf 1098955282677268492) (lf 1409359877)) (node (lf 8486322024707362447522) (lf 117660831105108) (lf 990895278289027120) (lf 8486322024707362447522)) (node (lf 15638143113) (lf 119858042634330) (lf 15638143113) (lf 15638143113)) (node (lf 7852679251) (lf 127556167467044) (lf 7852679251) (lf 7852679251))) (node (node (lf 1946296333) (lf 3449251) (lf 9002776801278559600660) (lf 1946296333)) (node (lf 35737416622097) (lf 11274977296) (lf 1062968271932588092) (lf 35737416622097)) (node (lf 64327135158341) (lf 963875879145603136) (lf 64327135158341) (lf 64327135158341)) (node (lf 141303956283625) (lf 129755190755376) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5838659603) (lf 107215269134360) (lf 828755793682972708) (lf 5838659603)) (node (lf 3825655833) (lf 105564391079960) (lf 3825655833) (lf 3825655833)) (node (lf 16980353181) (lf 74773166325768) (lf 16980353181) (lf 16980353181)) (node (lf 9445872510601273245884) (lf 909834883244310596) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8117414157133615939724) (lf 981891932828155950) (lf 1099005860212703268) (lf 8117414157133615939724)) (node (lf 532543) (lf 7084387479601361141788) (lf 532543) (lf 532543)) (node (lf 16577798375) (lf 122605478903828) (lf 16577798375) (lf 16577798375)) (node (lf 3178773) (lf 1062977068226936936) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1006706695) (lf 3227987) (lf 118756651433996) (lf 1006706695)) (node (lf 7181033515) (lf 1117010366271782998) (lf 118761349333040) (lf 7181033515)) (node (lf 1941707) (lf 981880382318870574) (lf 1941707) (lf 1941707)) (node (lf 68727597867123) (lf 1004418176765280294) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 26939175854093) (lf 3473791) (lf 7305712375291212873748) (lf 26939175854093)) (node (lf 1089973376620322978) (lf 864791188308672528) (lf 9003056050843736145988) (lf 1089973376620322978)) (node (lf 119311441748167) (lf 117653516222542) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056315) (lf 1004418177570586674) (lf 2056315) (lf 2056315))) (node (node (lf 10330428900450345598984) (lf 783715955829489692) (lf 127550328537124) (lf 10330428900450345598984)) (node (lf 136351858475176) (lf 1116992771199516696) (lf 136351858475176) (lf 136351858475176)) (node (lf 942181) (lf 1044909887320743944) (lf 942181) (lf 942181)) (node (lf 2105535) (lf 909835982755938374) (lf 2105535) (lf 2105535))) (node (node (lf 1319055) (lf 963877534855512118) (lf 8707709970787567370278) (lf 1319055)) (node (lf 141300197728417) (lf 85769423847452) (lf 141300197728417) (lf 141300197728417)) (node (lf 16712016101) (lf 1004410478975811604) (lf 16712016101) (lf 16712016101)) (node (lf 3440927) (lf 972858892499451912) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7305658333200028598407) (lf 3408225) (lf 9002857861673805905932) (lf 7305658333200028598407)) (node (lf 7315218469) (lf 136352529055856) (lf 9002839868166017318962) (lf 7315218469)) (node (lf 15906611341) (lf 100061195911222) (lf 15906611341) (lf 15906611341)) (node (lf 2023543) (lf 1004410480452206634) (lf 2023543) (lf 2023543))) (node (node (lf 3422773267) (lf 107214597963792) (lf 8707709960891962720276) (lf 3422773267)) (node (lf 7852236857) (lf 105560632983568) (lf 1099008065946943596) (lf 7852236857)) (node (lf 51133398278171) (lf 119854284357716) (lf 51133398278171) (lf 51133398278171)) (node (lf 2072701) (lf 891813887665029176) (lf 2072701) (lf 2072701))) (node (node (lf 14698111123) (lf 1116999920441557020) (lf 1044936275599491108) (lf 14698111123)) (node (lf 9224227824150620029098) (lf 7516880920) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990891) (lf 1004396184787566604) (lf 1990891) (lf 1990891)) (node (lf 8658067521) (lf 118760813355082) (lf 8658067521) (lf 8658067521))) (node (node (lf 6509830173) (lf 981891933633462330) (lf 9002839863767970807850) (lf 6509830173)) (node (lf 1459221260487139394) (lf 1135002774884286510) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16040943819) (lf 1062972117538930708) (lf 16040943819) (lf 16040943819)) (node (lf 3326259) (lf 882780298319101960) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 9002677717688710758412) (lf 1335429)) (node (lf 10847144907794593103878) (lf 1135014321366990912) (lf 1098976173398310960) (lf 10847144907794593103878)) (node (lf 1908935) (lf 11275206734) (lf 1908935) (lf 1908935)) (node (lf 131407344877742) (lf 122608834625572) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 9597722763) (lf 3408241) (lf 1044916484390027284) (lf 9597722763)) (node (lf 96218744414351) (lf 783712100156669968) (lf 9002956965054864048184) (lf 96218744414351)) (node (lf 133605361377491) (lf 981886979388637242) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528306077753) (lf 122608834625584) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5704491029) (lf 138549404860432) (lf 8560280123490093989908) (lf 5704491029)) (node (lf 101717107859607) (lf 1135043453861691408) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605853) (lf 122606687084582) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224719037) (lf 118760075132988) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 103914386186389) (lf 819750800632234030) (lf 118760812396580) (lf 103914386186389)) (node (lf 1024061) (lf 981877088213221404) (lf 1024061) (lf 1024061)) (node (lf 15638241477) (lf 122610043158540) (lf 15638241477) (lf 15638241477)) (node (lf 3350935) (lf 122610312216668) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3162443) (lf 6567806579146423091212) (lf 2483134469)) (node (lf 101716168335497) (lf 6443139139) (lf 909834881834975280) (lf 101716168335497)) (node (lf 50033081278475) (lf 136350717116528) (lf 50033081278475) (lf 50033081278475)) (node (lf 7718199347) (lf 129757338239012) (lf 7718199347) (lf 7718199347))) (node (node (lf 85771370446980) (lf 3219847) (lf 882786895388868628) (lf 85771370446980)) (node (lf 7583834161) (lf 11275206672) (lf 8707908141265799938108) (lf 7583834161)) (node (lf 51132995510293) (lf 1116998268757901376) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905641238713) (lf 134148203995184) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429642899) (lf 13086916632) (lf 1044928579017981988) (lf 14429642899)) (node (lf 66524279136281) (lf 119858042454040) (lf 66524279136281) (lf 66524279136281)) (node (lf 778331) (lf 882810539452432392) (lf 778331) (lf 778331)) (node (lf 1056863) (lf 118760409915460) (lf 1056863) (lf 1056863))) (node (node (lf 270359) (lf 107214061568046) (lf 8707628905994274553894) (lf 270359)) (node (lf 1581247) (lf 864776895597117468) (lf 1581247) (lf 1581247)) (node (lf 16577781959) (lf 105013292957716) (lf 16577781959) (lf 16577781959)) (node (lf 3408153) (lf 1099005867393450088) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4764852231) (lf 3359063) (lf 1098955282677366796) (lf 4764852231)) (node (lf 129205167022219) (lf 119859854573658) (lf 127557845188656) (lf 129205167022219)) (node (lf 15906611403) (lf 1135002771931168814) (lf 15906611403) (lf 15906611403)) (node (lf 8121131109) (lf 1044957720237375526) (lf 8121131109) (lf 8121131109))) (node (node (lf 26940249612297) (lf 107215269134371) (lf 9002812830075578630164) (lf 26940249612297)) (node (lf 4094107699) (lf 100063074762768) (lf 9003002008747719229510) (lf 4094107699)) (node (lf 135804116164807) (lf 136347495596110) (lf 135804116164807) (lf 135804116164807)) (node (lf 8255266907) (lf 990889780932476978) (lf 8255266907) (lf 8255266907))) (node (node (lf 3959660571) (lf 878304192388087836) (lf 846774590507466788) (lf 3959660571)) (node (lf 94902964506261946789871642) (lf 981890277923356696) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 843811) (lf 1098983321566609416) (lf 843811) (lf 843811)) (node (lf 2056383) (lf 118760544133190) (lf 2056383) (lf 2056383))) (node (node (lf 1269903) (lf 100066497790006) (lf 846770192460939306) (lf 1269903)) (node (lf 1153027620231151776) (lf 9298140883638609985564) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1117020816129425576) (lf 1004413777510744084) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3162407) (lf 765686706262540296) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9739988966106397196292) (lf 3514795) (lf 990910674673303564) (lf 9739988966106397196292)) (node (lf 4094042149) (lf 1135043458626453624) (lf 9002857882564526833714) (lf 4094042149)) (node (lf 12322920488879339945998) (lf 100063075008566) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7986798647) (lf 122610043404330) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403094675) (lf 105564055535632) (lf 8117450179329202356244) (lf 10403094675)) (node (lf 4093943829) (lf 6443089936) (lf 4093943829) (lf 4093943829)) (node (lf 50033349713947) (lf 136347495694420) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727329366109) (lf 1004418177973239864) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1286173) (lf 107214062026798) (lf 891816085010481188) (lf 1286173)) (node (lf 1548349) (lf 117654187327512) (lf 1548349) (lf 1548349)) (node (lf 1990819) (lf 801717705861644300) (lf 1990819) (lf 1990819)) (node (lf 8657969249) (lf 1044946171204460618) (lf 8657969249) (lf 8657969249))) (node (node (lf 4362346513) (lf 107214866874426) (lf 8707746001783609655338) (lf 4362346513)) (node (lf 11953940565910645915652) (lf 963870387090407478) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15772246187) (lf 122606686879780) (lf 15772246187) (lf 15772246187)) (node (lf 3522869) (lf 9002812823478508863496) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 155653) (lf 3506487) (lf 8117513223126915891208) (lf 155653)) (node (lf 303139) (lf 107215269249088) (lf 8707908131370195288106) (lf 303139)) (node (lf 12027736550504854511682) (lf 864793394311331898) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13429788193594314408036) (lf 105015306240036) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11342520453) (lf 3260771) (lf 9003074034455920082956) (lf 11342520453)) (node (lf 7315267597) (lf 102258473893904) (lf 1098997068280528946) (lf 7315267597)) (node (lf 47834460741651) (lf 100063075106870) (lf 47834460741651) (lf 47834460741651)) (node (lf 16712130743) (lf 1062942977796333610) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013756563) (lf 10939432976) (lf 8117459186528457113620) (lf 12013756563)) (node (lf 11363716799950966112276) (lf 138546787287056) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 9224371956933029675210) (lf 9298140915524447191126) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658419772) (lf 1044957721445335096) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 33537050976269) (lf 11275624526) (lf 1062952873400696868) (lf 33537050976269)) (node (lf 4094124061) (lf 7516979224) (lf 4094124061) (lf 4094124061)) (node (lf 7852597349) (lf 1004406080392364044) (lf 7852597349) (lf 7852597349)) (node (lf 17249018049) (lf 118761350226002) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1204363) (lf 3178821) (lf 846753699786424332) (lf 1204363)) (node (lf 127005338443943) (lf 10939531342) (lf 990893079265738800) (lf 127005338443943)) (node (lf 1908933) (lf 11275206740) (lf 1908933) (lf 1908933)) (node (lf 13577380161132323242088) (lf 122609640030244) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624270987) (lf 3539313) (lf 8707610881700160389140) (lf 13624270987)) (node (lf 1071961176664260774) (lf 85769423388688) (lf 8117450201319434911804) (lf 1071961176664260774)) (node (lf 981902380672499858) (lf 102262098362426) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13872528070710125199416) (lf 14497079344) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10470203538) (lf 95668450738200) (lf 9003074038853966594068) (lf 10470203538)) (node (lf 7010591510958326464662) (lf 981870486713761816) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12839492374438441861204) (lf 122609640030271) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139104664395965) (lf 1044957721713770556) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121508719763613) (lf 95668451000366) (lf 127557845188644) (lf 121508719763613)) (node (lf 139100906021021) (lf 783712102304301084) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892455) (lf 1044957718492545036) (lf 1892455) (lf 1892455)) (node (lf 3195149) (lf 129757339123820) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9463472261) (lf 3359055) (lf 8707628891700623392780) (lf 9463472261)) (node (lf 127554691580040) (lf 136347495596099) (lf 1062957271447273520) (lf 127554691580040)) (node (lf 12175328519691862294538) (lf 837765193840148526) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577880275) (lf 1004400584578973734) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301723147) (lf 3473789) (lf 990873288056373268) (lf 5301723147)) (node (lf 3959873587) (lf 864786790262095888) (lf 8560235113882099269700) (lf 3959873587)) (node (lf 12544308438262509879316) (lf 9298140903429819285568) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 136904835801273) (lf 1004406082942500914) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 31337759301641) (lf 10939662360) (lf 103358119936036) (lf 31337759301641)) (node (lf 106115288719529) (lf 864786790262095896) (lf 106115288719529) (lf 106115288719529)) (node (lf 1585337444088922204) (lf 909801897895477256) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 974943) (lf 1044942872669577284) (lf 974943) (lf 974943))) (node (node (lf 778267) (lf 837769597188259894) (lf 909818389160394790) (lf 778267)) (node (lf 96716463925156082222497824) (lf 9298023790048298139676) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 13282196226605860044900) (lf 1004400583371014164) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3375389) (lf 6936606350433440595976) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208302727) (lf 3391835) (lf 9002839847275296391180) (lf 11208302727)) (node (lf 8633913991695749628042) (lf 10939662432) (lf 1098999263142838320) (lf 8633913991695749628042)) (node (lf 1613965) (lf 9298276001523035996206) (lf 1613965) (lf 1613965)) (node (lf 139104933028069) (lf 105014769352746) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10035244966473436872712) (lf 89620666875920) (lf 8117396136133673811988) (lf 10035244966473436872712)) (node (lf 4094058517) (lf 102262098051088) (lf 9003074068540780544074) (lf 4094058517)) (node (lf 9076798002144061571222) (lf 136347495694414) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980598971) (lf 1098983324385181746) (lf 16980598971) (lf 16980598971))) (node (node (lf 6107389979) (lf 963877533110681628) (lf 1044932977064558628) (lf 6107389979)) (node (lf 103916399648923) (lf 117653516173336) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925349) (lf 105012755988492) (lf 1925349) (lf 1925349)) (node (lf 1958079) (lf 1044957722384859206) (lf 1958079) (lf 1958079))) (node (node (lf 1564815) (lf 1135014320695902262) (lf 1044928579018031146) (lf 1564815)) (node (lf 614467) (lf 1134992876326748188) (lf 614467) (lf 614467)) (node (lf 8255266891) (lf 122610043224084) (lf 8255266891) (lf 8255266891)) (node (lf 3359023) (lf 118756382900232) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 155655) (lf 3440955) (lf 9003001974662858768392) (lf 155655)) (node (lf 1368227) (lf 105564055797824) (lf 882803388063301680) (lf 1368227)) (node (lf 98531217821735768159698950) (lf 981890283158061120) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 105015977410596) (lf 1957999) (lf 1957999))) (node (node (lf 2885787659) (lf 3228009) (lf 828743699055018004) (lf 2885787659)) (node (lf 7315365901) (lf 117653515730960) (lf 972880885953560632) (lf 7315365901)) (node (lf 50033618214931) (lf 9298276005921082507318) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577781943) (lf 105015306240048) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 119859854393360) (lf 8117513229723985657876) (lf 1220629)) (node (lf 31339772796967) (lf 1117012562409111568) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956382669815962) (lf 1135026961187078234) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067245805) (lf 882810542942093372) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85835946946058649289785356) (lf 119859855032410) (lf 990899676335603748) (lf 85835946946058649289785356)) (node (lf 68723570860061) (lf 138546787516440) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693637) (lf 891789698409218060) (lf 7315693637) (lf 7315693637)) (node (lf 3195139) (lf 1004423677276291154) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597587) (lf 3293509) (lf 990868890009763852) (lf 1597587)) (node (lf 127005875364007) (lf 136352529055822) (lf 882808885621522480) (lf 127005875364007)) (node (lf 1908953) (lf 117659019378774) (lf 1908953) (lf 1908953)) (node (lf 13577380161132323209264) (lf 120959097602084) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 1155085) (lf 3252619) (lf 6789167512429386874900) (lf 1155085)) (node (lf 4362477615) (lf 102265856147472) (lf 8117513251714218213436) (lf 4362477615)) (node (lf 51132995625029) (lf 105558754050112) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905775456473) (lf 122610311200816) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1237015) (lf 102265520603160) (lf 990883183660941348) (lf 1237015)) (node (lf 9076653868811560468630) (lf 1134992876326060056) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353243) (lf 1004379691844468744) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513900345000124) (lf 1099000917242314812) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121508719730829) (lf 95663149309998) (lf 1062970465587003428) (lf 121508719730829)) (node (lf 1135012671898730652) (lf 9297942725255005323292) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7047274535) (lf 1098983321835044876) (lf 7047274535) (lf 7047274535)) (node (lf 3457297) (lf 1044957723861254236) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221666949) (lf 3539279) (lf 846753699786522636) (lf 13221666949)) (node (lf 1400875) (lf 981902379597906006) (lf 1098987168514752560) (lf 1400875)) (node (lf 1053962173196812426) (lf 9298023799943902789678) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16309182643) (lf 1004410480183771174) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745222791) (lf 3383707) (lf 6789203541226405904404) (lf 11745222791)) (node (lf 133603213631667) (lf 1116988373152940048) (lf 1098997069488488516) (lf 133603213631667)) (node (lf 12618104422856248672326) (lf 1116998268758130752) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9187586568371679461560) (lf 891810589130145842) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10330320810210796666888) (lf 138549404860440) (lf 115454224236580) (lf 10330320810210796666888)) (node (lf 105565532897448) (lf 864791188308672536) (lf 105565532897448) (lf 105565532897448)) (node (lf 1585337444088922144) (lf 122610043125768) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2105591) (lf 1062972120760156228) (lf 2105591) (lf 2105591))) (node (node (lf 86441664369572614215221262) (lf 107214598160438) (lf 1062940778772693030) (lf 86441664369572614215221262)) (node (lf 96718788228421268019740704) (lf 963856087936303132) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1621361844068098148) (lf 1004406080929234964) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3522845) (lf 6567707497755597504520) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208417415) (lf 3277149) (lf 8117414146134136815628) (lf 11208417415)) (node (lf 7315267627) (lf 138549404860512) (lf 6936804531906789441586) (lf 7315267627)) (node (lf 15906611397) (lf 864791191529979958) (lf 15906611397) (lf 15906611397)) (node (lf 136355885498596) (lf 860288695306485802) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 3422724115) (lf 95668450738192) (lf 7748479269057321205780) (lf 3422724115)) (node (lf 7852154901) (lf 963875879145439248) (lf 9003002015344788996178) (lf 7852154901)) (node (lf 16644776150) (lf 117655261069396) (lf 16644776150) (lf 16644776150)) (node (lf 16846250171) (lf 882810542673657912) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550643867) (lf 89620667564060) (lf 882806686598234148) (lf 12550643867)) (node (lf 102816351084699) (lf 117653516222488) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925351) (lf 747674510333100044) (lf 1925351) (lf 1925351)) (node (lf 8658067577) (lf 1099000917913403462) (lf 8658067577) (lf 8658067577))) (node (node (lf 2214830105) (lf 107214866595898) (lf 8707664936990316838954) (lf 2214830105)) (node (lf 1663171) (lf 981880387553411118) (lf 1663171) (lf 1663171)) (node (lf 16846266603) (lf 1044957719029415956) (lf 16846266603) (lf 16846266603)) (node (lf 3522863) (lf 8707628889501600137224) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 6789068428839538032652) (lf 1106053)) (node (lf 827429) (lf 1116998271643877440) (lf 990889780730806320) (lf 827429)) (node (lf 14564253893) (lf 1135012670488936512) (lf 14564253893) (lf 14564253893)) (node (lf 7449731119) (lf 122608700391460) (lf 7449731119) (lf 7449731119))) (node (node (lf 2885902347) (lf 3260781) (lf 945837291111481364) (lf 2885902347)) (node (lf 25841409253391) (lf 136347495104528) (lf 8117450199120411656248) (lf 25841409253391)) (node (lf 102158438002440724053245970) (lf 9298023806540972556346) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528440393833) (lf 107764957872176) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 46731190542357) (lf 13087146000) (lf 1044953870738718740) (lf 46731190542357)) (node (lf 101717107957927) (lf 138546787385360) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555816989) (lf 1135043453861691504) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067180221) (lf 1004411581171810364) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 85837127663780156267462668) (lf 136352529449080) (lf 118760543928356) (lf 85837127663780156267462668)) (node (lf 4362575901) (lf 864783497901375516) (lf 4362575901) (lf 4362575901)) (node (lf 6778560549) (lf 945832893937762316) (lf 6778560549) (lf 6778560549)) (node (lf 3293443) (lf 1099000918718709842) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483101701) (lf 3227975) (lf 747674507178983436) (lf 2483101701)) (node (lf 8486285992611741450374) (lf 119852807913507) (lf 1062952873400696880) (lf 8486285992611741450374)) (node (lf 1044953874094915720) (lf 11275206752) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 7852679219) (lf 127550328922148) (lf 7852679219) (lf 7852679219))) (node (node (lf 9887580933094851559428) (lf 3506553) (lf 801722100888240148) (lf 9887580933094851559428)) (node (lf 62126769446959) (lf 117659019165712) (lf 1098997068951617596) (lf 62126769446959)) (node (lf 46734814781461) (lf 981890277923520576) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303956283609) (lf 129749620613168) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 5838659591) (lf 13086867480) (lf 846770192460890148) (lf 5838659591)) (node (lf 8120639543) (lf 11274928152) (lf 8120639543) (lf 8120639543)) (node (lf 138553297944732) (lf 122604673597448) (lf 138553297944732) (lf 138553297944732)) (node (lf 1056891) (lf 1004413780731969604) (lf 1056891) (lf 1056891))) (node (node (lf 8117414155484147122316) (lf 95668451147822) (lf 1099008059235991588) (lf 8117414155484147122316)) (node (lf 516155) (lf 837755298235498524) (lf 516155) (lf 516155)) (node (lf 15638257831) (lf 860278798225293332) (lf 15638257831) (lf 15638257831)) (node (lf 3277077) (lf 1062977062656868447) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1543577607) (lf 3277139) (lf 990868890009862156) (lf 1543577607)) (node (lf 58827026554891) (lf 1135024766928781398) (lf 990907372917112880) (lf 58827026554891)) (node (lf 1663117) (lf 95663954755630) (lf 1663117) (lf 1663117)) (node (lf 68727597867093) (lf 118758396649510) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 26939175854089) (lf 3506559) (lf 972875385979420692) (lf 26939175854089)) (node (lf 1089971177395601554) (lf 100060793061392) (lf 9003074065242245660740) (lf 1089971177395601554)) (node (lf 135804250415315) (lf 119852807913550) (lf 135804250415315) (lf 135804250415315)) (node (lf 8389615707) (lf 118760075051058) (lf 8389615707) (lf 8389615707))) (node (node (lf 10330428900450345582600) (lf 819744752848519196) (lf 129749620228132) (lf 10330428900450345582600)) (node (lf 136352328261800) (lf 102260219002904) (lf 136352328261800) (lf 136352328261800)) (node (lf 876647) (lf 1044957718224109576) (lf 876647) (lf 876647)) (node (lf 2056439) (lf 1004413780866187334) (lf 2056439) (lf 2056439))) (node (node (lf 1564833) (lf 981891933365026870) (lf 1098997067475222566) (lf 1564833)) (node (lf 869299194305118368) (lf 1116978477548601372) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 136904835899561) (lf 891794096455729172) (lf 136904835899561) (lf 136904835899561)) (node (lf 3473695) (lf 8117233999950018412552) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1122313) (lf 3440993) (lf 8117450174931155845132) (lf 1122313)) (node (lf 4093992973) (lf 138549404860528) (lf 972880885550907442) (lf 4093992973)) (node (lf 1062970471896088716) (lf 100062001217590) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 8121147495) (lf 891817740988891178) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570256915) (lf 102265520603152) (lf 9002857866071852417044) (lf 5570256915)) (node (lf 3825508373) (lf 1116998268757737488) (lf 3825508373) (lf 3825508373)) (node (lf 67626206978123) (lf 1117012562409111636) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727732084829) (lf 1004411580903374904) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 12550627467) (lf 1134996726765027356) (lf 1062950674377408548) (lf 12550627467)) (node (lf 9224227824150620029082) (lf 136347495596056) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925315) (lf 105012756086796) (lf 1925315) (lf 1925315)) (node (lf 8658034801) (lf 118760812568650) (lf 8658034801) (lf 8658034801))) (node (node (lf 2214797329) (lf 102265520914490) (lf 8117414162626811232298) (lf 2214797329)) (node (lf 1459212463387459588) (lf 864791195288076342) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16040943787) (lf 1098983322371915796) (lf 16040943787) (lf 16040943787)) (node (lf 3391797) (lf 118756382998536) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597573) (lf 3473729) (lf 747674506507878412) (lf 1597573)) (node (lf 10847144912192639614982) (lf 5637783587) (lf 846777889042399280) (lf 10847144912192639614982)) (node (lf 1630345) (lf 136350717116494) (lf 1630345) (lf 1630345)) (node (lf 62129856946281) (lf 111063492804644) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10403029131) (lf 3441009) (lf 1062930883167944724) (lf 10403029131)) (node (lf 131403384971431) (lf 819740897712504848) (lf 1062968271664152632) (lf 131403384971431)) (node (lf 120410953375891) (lf 102261024522298) (lf 120410953375891) (lf 120410953375891)) (node (lf 13872528070710259515496) (lf 111057050353712) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5704425477) (lf 138551552344080) (lf 8707854076080038838292) (lf 5704425477)) (node (lf 135802102669479) (lf 92369445945368) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057749) (lf 122607492390962) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224653533) (lf 118759873044540) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 103914386186381) (lf 878301994572759086) (lf 118761349333028) (lf 103914386186381)) (node (lf 8389107741) (lf 92369446502428) (lf 8389107741) (lf 8389107741)) (node (lf 16443613413) (lf 990868890211549196) (lf 16443613413) (lf 16443613413)) (node (lf 3178761) (lf 127557845188703) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630618117) (lf 3195211) (lf 6789167508031340363788) (lf 4630618117)) (node (lf 128105521160359) (lf 13087014996) (lf 945863679390810160) (lf 128105521160359)) (node (lf 58829979607051) (lf 138549740404848) (lf 58829979607051) (lf 58829979607051)) (node (lf 16577896691) (lf 134153237332004) (lf 16577896691) (lf 16577896691))) (node (node (lf 1171471) (lf 3375485) (lf 891794094777827348) (lf 1171471)) (node (lf 7583703057) (lf 136350717116432) (lf 9003074060844199149628) (lf 7583703057)) (node (lf 64327672045589) (lf 1135012667535818816) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905641107641) (lf 134155384815664) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12282159239) (lf 117658683621400) (lf 1062942977795899428) (lf 12282159239)) (node (lf 4362543129) (lf 11275075608) (lf 4362543129) (lf 4362543129)) (node (lf 778327) (lf 882780300131205128) (lf 778327) (lf 778327)) (node (lf 1007735) (lf 122610043617348) (lf 1007735) (lf 1007735))) (node (node (lf 270351) (lf 1116988376039227438) (lf 801731996492890150) (lf 270351)) (node (lf 1564859) (lf 864776895999770652) (lf 1564859) (lf 1564859)) (node (lf 16577781927) (lf 81370236190740) (lf 16577781927) (lf 16577781927)) (node (lf 3424537) (lf 1099008066416705644) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764917767) (lf 3408215) (lf 8707664920497642422284) (lf 4764917767)) (node (lf 837765199679471754) (lf 1117012567442522202) (lf 129756868476976) (lf 837765199679471754)) (node (lf 14832722061) (lf 95665028595758) (lf 14832722061) (lf 14832722061)) (node (lf 8121131093) (lf 1062954526560845862) (lf 8121131093) (lf 8121131093))) (node (node (lf 82208726765350394861289480) (lf 13086916643) (lf 6936804515414115024916) (lf 82208726765350394861289480)) (node (lf 3825623077) (lf 1116992771199516688) (lf 9003074066341757288518) (lf 3825623077)) (node (lf 118211661586583) (lf 138546787287118) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255135803) (lf 1004423675128807474) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107144219) (lf 864780749122306076) (lf 882803388063301668) (lf 6107144219)) (node (lf 94905178124558541550665770) (lf 105559559241752) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 942187) (lf 1099000913752653832) (lf 942187) (lf 942187)) (node (lf 2023663) (lf 122610043633734) (lf 2023663) (lf 2023663))) (node (node (lf 1564827) (lf 107214598438966) (lf 882798990016774186) (lf 1564827)) (node (lf 1153027620231119008) (lf 85769423945756) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925227) (lf 945837291984273428) (lf 1925227) (lf 1925227)) (node (lf 3211559) (lf 74770012209160) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1188959098322862084) (lf 3539297) (lf 1062968268711362572) (lf 1188959098322862084)) (node (lf 3288637453) (lf 85763786211344) (lf 9002893911361545863218) (lf 3288637453)) (node (lf 12322920488879339913230) (lf 1116992771199762486) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7986667575) (lf 1004423674591936554) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013707411) (lf 105557613084688) (lf 8560172037099036901396) (lf 12013707411)) (node (lf 7852236837) (lf 119852807913488) (lf 7852236837) (lf 7852236837)) (node (lf 104575551798932480008470554) (lf 138546787385428) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68727329366077) (lf 118760075100216) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51129237069845) (lf 100066833752118) (lf 909830483788398628) (lf 51129237069845)) (node (lf 4362575931) (lf 117655261069336) (lf 4362575931) (lf 4362575931)) (node (lf 1597603) (lf 1004400582834143244) (lf 1597603) (lf 1597603)) (node (lf 8657969217) (lf 1044957722653294666) (lf 8657969217) (lf 8657969217))) (node (node (lf 6509830161) (lf 1116994973108994106) (lf 8707755008982864412714) (lf 6509830161)) (node (lf 1876165) (lf 100066833203254) (lf 1876165) (lf 1876165)) (node (lf 9224444023324234301610) (lf 105014769303588) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359031) (lf 8707709954294892953608) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 286725) (lf 3522871) (lf 9002956938666584981512) (lf 286725)) (node (lf 319523) (lf 107215269298240) (lf 9003074050948594499626) (lf 319523)) (node (lf 12027664488512300269574) (lf 102265856360506) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16980484331) (lf 122607492284452) (lf 16980484331) (lf 16980484331))) (node (node (lf 92368171745412) (lf 3309923) (lf 765693303332306964) (lf 92368171745412)) (node (lf 4093943821) (lf 105557411430416) (lf 9003001997752602951730) (lf 4093943821)) (node (lf 63228026200147) (lf 1116992771199860790) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577880279) (lf 1098983323848310826) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161240211) (lf 13086916624) (lf 9002902902068126203924) (lf 14161240211)) (node (lf 11363716797751540088852) (lf 117655261069328) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 8191345281055680184474) (lf 1135024762163822678) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658288700) (lf 1062972119954849848) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51129237020685) (lf 13087604814) (lf 1098981670956531748) (lf 51129237020685)) (node (lf 8389107771) (lf 136347495694360) (lf 8389107771) (lf 8389107771)) (node (lf 7047258181) (lf 882810539720867852) (lf 7047258181) (lf 7047258181)) (node (lf 141304157634752) (lf 118761349439570) (lf 141304157634752) (lf 141304157634752)))) (node (node (node (lf 1335435) (lf 3195205) (lf 882782497342259212) (lf 1335435)) (node (lf 100616656707719) (lf 13087014990) (lf 1044936275599491120) (lf 100616656707719)) (node (lf 1613961) (lf 136350717116500) (lf 1613961) (lf 1613961)) (node (lf 111225898279995991999184944) (lf 14497079332) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 11476885643) (lf 3195253) (lf 9002758786880050085908) (lf 11476885643)) (node (lf 1071961176664260750) (lf 1116978477548142608) (lf 8707746011679214305340) (lf 1071961176664260750)) (node (lf 1089988771729391762) (lf 1116994970223116346) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905775554793) (lf 14496292912) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10000416900) (lf 107214061027352) (lf 91262686642212) (lf 10000416900)) (node (lf 9076653869361651925158) (lf 85768349646872) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12839366271999406669852) (lf 127558314950719) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139104127525053) (lf 1062954528037240892) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 103914386137229) (lf 107214061289518) (lf 129756868476964) (lf 103914386137229)) (node (lf 139101174472861) (lf 783712102706954268) (lf 139101174472861) (lf 139101174472861)) (node (lf 7449944167) (lf 1062954524816015372) (lf 7449944167) (lf 7449944167)) (node (lf 3326221) (lf 134154915668084) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10000343173) (lf 3440975) (lf 9002776796880513089548) (lf 10000343173)) (node (lf 1044936279962468488) (lf 136352529055828) (lf 1098986069003108400) (lf 1044936279962468488)) (node (lf 99740291233317385788735498) (lf 837765195719196718) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577880243) (lf 1004403883113906214) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301723143) (lf 3506557) (lf 1044916484390125588) (lf 5301723143)) (node (lf 7717969971) (lf 95663149137936) (lf 8707809066472044118084) (lf 7717969971)) (node (lf 1761367) (lf 105560633245760) (lf 1761367) (lf 1761367)) (node (lf 9445854497302812360920) (lf 882810542271004722) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 18143619751945) (lf 13087146008) (lf 107756703318052) (lf 18143619751945)) (node (lf 136902151184567) (lf 95663149137944) (lf 136902151184567) (lf 136902151184567)) (node (lf 1585320401457348640) (lf 1004413776705437704) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 909407) (lf 1044957722250641476) (lf 909407) (lf 909407))) (node (node (lf 188431) (lf 878304194132918326) (lf 945847186716229670) (lf 188431)) (node (lf 96718788228421268288241712) (lf 85767544750108) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 13282196226605860044900) (lf 860288693830090772) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3391773) (lf 8707493781512778776584) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355786375) (lf 3490139) (lf 7231970430594467725324) (lf 13355786375)) (node (lf 3288686629) (lf 7516979267) (lf 1062977062656868400) (lf 3288686629)) (node (lf 1941725) (lf 837769591886659638) (lf 1941725) (lf 1941725)) (node (lf 1135043461982863588) (lf 93464864096298) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10035244966473436856328) (lf 107212852920336) (lf 8707691946493453205524) (lf 10035244966473436856328)) (node (lf 7852236851) (lf 1116994970222805008) (lf 990910679370924114) (lf 7852236851)) (node (lf 9076798002144061472918) (lf 138546787385422) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846315739) (lf 1099000916571226162) (lf 16846315739) (lf 16846315739))) (node (node (lf 85232590957988797898440714) (lf 981891931620196380) (lf 1062947375842476068) (lf 85232590957988797898440714)) (node (lf 138001394393267) (lf 119852807864344) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990885) (lf 76972189581324) (lf 1990885) (lf 1990885)) (node (lf 1827007) (lf 1062958370959122502) (lf 1827007) (lf 1827007))) (node (node (lf 1826959) (lf 864793393975787578) (lf 1062942977795948586) (lf 1826959)) (node (lf 680003) (lf 9298275991627431346204) (lf 680003) (lf 680003)) (node (lf 7181262891) (lf 990873288258060308) (lf 7181262891) (lf 7181262891)) (node (lf 3408175) (lf 1062924286098178056) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 155659) (lf 3473723) (lf 666609713080860684) (lf 155659)) (node (lf 1400995) (lf 107215269396544) (lf 909824986230177840) (lf 1400995)) (node (lf 15503909063) (lf 105564391342144) (lf 15503909063) (lf 15503909063)) (node (lf 7584211023) (lf 122608163455012) (lf 7584211023) (lf 7584211023))) (node (node (lf 5033271307) (lf 3309929) (lf 846758097832935444) (lf 5033271307)) (node (lf 11068532865974057385996) (lf 119852807421968) (lf 8707709980683172020280) (lf 11068532865974057385996)) (node (lf 63228026183699) (lf 864793388674187322) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577650871) (lf 105015708942384) (lf 16577650871) (lf 16577650871))) (node (node (lf 46730922074131) (lf 10939531280) (lf 8560235087493820203028) (lf 46730922074131)) (node (lf 30239992635415) (lf 1135026961187029008) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810525) (lf 136347495825504) (lf 1810525) (lf 1810525)) (node (lf 139105067245789) (lf 882808887433527356) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85837127537679366701088780) (lf 13087604832) (lf 1044942872669356068) (lf 85837127537679366701088780)) (node (lf 532541) (lf 783718704608559132) (lf 532541) (lf 532541)) (node (lf 7315693605) (lf 1004411577950584844) (lf 7315693605) (lf 7315693605)) (node (lf 3219847) (lf 1044957723190165586) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 1044912086343516172) (lf 7158066364012550996100)) (node (lf 127005875298439) (lf 138551552344142) (lf 909830483788398640) (lf 127005875298439)) (node (lf 1777801) (lf 1135024765116842070) (lf 1777801) (lf 1777801)) (node (lf 13577380161132188991536) (lf 120952655151140) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 1140957195) (lf 3375481) (lf 972870987932844052) (lf 1140957195)) (node (lf 3288719377) (lf 105564391079952) (lf 8707809062073997606972) (lf 3288719377)) (node (lf 64327672045651) (lf 105559559356480) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905775456441) (lf 127550328922160) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3691192343) (lf 107214866432024) (lf 1062940778772611108) (lf 3691192343)) (node (lf 1515577) (lf 100066832859160) (lf 1515577) (lf 1515577)) (node (lf 14832853149) (lf 1004384089891045384) (lf 14832853149) (lf 14832853149)) (node (lf 9445872513899808129212) (lf 891820484734795844) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8117288054694580748428) (lf 107214061338670) (lf 1098999263142838308) (lf 8117288054694580748428)) (node (lf 138551150198940) (lf 819740899725983772) (lf 138551150198940) (lf 138551150198940)) (node (lf 6912794663) (lf 1099000914021089292) (lf 6912794663) (lf 6912794663)) (node (lf 3490065) (lf 1062970465587028060) (lf 3490065) (lf 3490065)))) (node (node (node (lf 882786900221427845) (lf 3162451) (lf 882782497342357516) (lf 882786900221427845)) (node (lf 3959808043) (lf 117660831187030) (lf 118760812396592) (lf 3959808043)) (node (lf 1663173) (lf 95663149400110) (lf 1663173) (lf 1663173)) (node (lf 9224480056519836713138) (lf 1004411579695415334) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 95667109314694) (lf 3408255) (lf 6936777493816350752788) (lf 95667109314694)) (node (lf 133602945163411) (lf 1135002771930857488) (lf 9003002007648207601732) (lf 133602945163411)) (node (lf 12618104422856248672278) (lf 1135012667536048192) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9445854497302006923448) (lf 1004411580500721714) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10330428900450345598996) (lf 138551552344088) (lf 14495907876) (lf 10330428900450345598996)) (node (lf 1116998273120780456) (lf 100061195714584) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 843877) (lf 990866691188293640) (lf 843877) (lf 843877)) (node (lf 2105583) (lf 1098986074036666436) (lf 2105583) (lf 2105583))) (node (node (lf 1319067) (lf 107214598209590) (lf 1098969576328527910) (lf 1319067)) (node (lf 106115557171361) (lf 981870486714220572) (lf 106115557171361) (lf 106115557171361)) (node (lf 16712016103) (lf 882810540257738772) (lf 16712016103) (lf 16712016103)) (node (lf 3359007) (lf 7231790284410349322248) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355901063) (lf 3318163) (lf 8560136003903971360780) (lf 13355901063)) (node (lf 4093992997) (lf 138551552344160) (lf 972878686527619122) (lf 4093992997)) (node (lf 14832672909) (lf 9150449851752004452406) (lf 14832672909) (lf 14832672909)) (node (lf 138554908754148) (lf 1004403883382341674) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5570207763) (lf 107214061027344) (lf 972880883537641492) (lf 5570207763)) (node (lf 4094107685) (lf 981890277923356688) (lf 9003056058540317540434) (lf 4094107685)) (node (lf 1794139) (lf 1135024762163740756) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 882806688410271800) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698127515) (lf 107212853608476) (lf 118759604289572) (lf 14698127515)) (node (lf 138001260109979) (lf 119852807913496) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990887) (lf 1004393985764278284) (lf 1990887) (lf 1990887)) (node (lf 8658067569) (lf 945866978798223434) (lf 8658067569) (lf 8658067569))) (node (node (lf 2214830097) (lf 107214866645050) (lf 6936804527508742930474) (lf 2214830097)) (node (lf 1728707) (lf 95668786692142) (lf 1728707) (lf 1728707)) (node (lf 15906726091) (lf 1062954525352886292) (lf 15906726091) (lf 15906726091)) (node (lf 3178801) (lf 801715503818473480) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 7748299120674179547148) (lf 1138821)) (node (lf 1368103) (lf 1116999922857476160) (lf 1044932977064558640) (lf 1368103)) (node (lf 13356277897) (lf 11274977358) (lf 13356277897) (lf 13356277897)) (node (lf 16040943791) (lf 108864469516324) (lf 16040943791) (lf 16040943791))) (node (node (lf 5033385995) (lf 3285391) (lf 118757188206612) (lf 5033385995)) (node (lf 91277957943850287122169870) (lf 138546786795536) (lf 9002893914660080746552) (lf 91277957943850287122169870)) (node (lf 102158438020455122562727954) (lf 102260219166778) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528440295481) (lf 107758515421232) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1677893637) (lf 136350381572112) (lf 1062968269248233492) (lf 1677893637)) (node (lf 101717107957911) (lf 136347495825424) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605909) (lf 122604673818632) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224719085) (lf 1004413780195098684) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85837127663781805736230924) (lf 138549740724348) (lf 1062958370958917668) (lf 85837127663781805736230924)) (node (lf 8389140541) (lf 92369446354972) (lf 8389140541) (lf 8389140541)) (node (lf 15906709733) (lf 118760074739724) (lf 15906709733) (lf 15906709733)) (node (lf 3318163) (lf 120960776134748) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630585349) (lf 3293511) (lf 8707610877302113878028) (lf 4630585349)) (node (lf 8486322021408760414342) (lf 119859854393428) (lf 1098981670956531760) (lf 8486322021408760414342)) (node (lf 1663051) (lf 136350717116512) (lf 1663051) (lf 1663051)) (node (lf 7986896979) (lf 127558314950692) (lf 7986896979) (lf 7986896979))) (node (node (lf 10537246859) (lf 3539321) (lf 828743699055116308) (lf 10537246859)) (node (lf 62125695688721) (lf 119858042454032) (lf 8707854098070271393852) (lf 62125695688721)) (node (lf 64327135158293) (lf 105559559405632) (lf 64327135158293) (lf 64327135158293)) (node (lf 141303956283577) (lf 129757338239024) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5838921751) (lf 5637431320) (lf 882798990016725028) (lf 5838921751)) (node (lf 35737953558553) (lf 11274977304) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826911) (lf 1004393985495842824) (lf 1826911) (lf 1826911)) (node (lf 1056887) (lf 945863680263340100) (lf 1056887) (lf 1056887))) (node (node (lf 8117414157133615890572) (lf 107214061436974) (lf 765703199339659302) (lf 8117414157133615890572)) (node (lf 516151) (lf 837755299040804892) (lf 516151) (lf 516151)) (node (lf 16040911047) (lf 860280997248581652) (lf 16040911047) (lf 16040911047)) (node (lf 3326229) (lf 1062977070374420584) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2617319431) (lf 3342675) (lf 1044912086343614476) (lf 2617319431)) (node (lf 102816082649227) (lf 119859854442586) (lf 1098993765584617520) (lf 102816082649227)) (node (lf 15906463941) (lf 95665028497454) (lf 15906463941) (lf 15906463941)) (node (lf 8389599349) (lf 122610043371558) (lf 8389599349) (lf 8389599349))) (node (node (lf 18143082815497) (lf 3539327) (lf 8560090972305744085012) (lf 18143082815497)) (node (lf 1089973376418857106) (lf 100061195714576) (lf 9002956972751445442630) (lf 1089973376418857106)) (node (lf 119311441748119) (lf 6443139150) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389615675) (lf 118759201955890) (lf 8389615675) (lf 8389615675))) (node (node (lf 1269787) (lf 878301993364799516) (lf 134148203610148) (lf 1269787)) (node (lf 1531963) (lf 1116994970222805016) (lf 1531963) (lf 1531963)) (node (lf 942183) (lf 1062954524547579912) (lf 942183) (lf 942183)) (node (lf 2056431) (lf 945864779774967878) (lf 2056431) (lf 2056431))) (node (node (lf 1826977) (lf 100066497658934) (lf 801734195516145706) (lf 1826977)) (node (lf 1153027620231151800) (lf 1134992876326518812) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638241449) (lf 1004411578487455764) (lf 15638241449) (lf 15638241449)) (node (lf 3490079) (lf 8707529810309797806088) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13745036271623) (lf 3473761) (lf 8707745985290935238668) (lf 13745036271623)) (node (lf 7315365931) (lf 138551552344176) (lf 8117414167024857743410) (lf 7315365931)) (node (lf 61028197556295) (lf 963870381587464246) (lf 61028197556295) (lf 61028197556295)) (node (lf 8121147479) (lf 1004413778987139114) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570453523) (lf 107214866432016) (lf 7748515297854340235284) (lf 5570453523)) (node (lf 7852204069) (lf 1135012667535654928) (lf 7852204069) (lf 7852204069)) (node (lf 51133398212635) (lf 1135026961187029076) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727732019261) (lf 909828286174543928) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14698111115) (lf 1135014318951071772) (lf 1098979471933243428) (lf 14698111115)) (node (lf 9224227824150619963546) (lf 138546787287064) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925283) (lf 76972189679628) (lf 1925283) (lf 1925283)) (node (lf 8658034785) (lf 122610043666506) (lf 8658034785) (lf 8658034785))) (node (node (lf 4362346521) (lf 107214866743354) (lf 8707709972986590625834) (lf 4362346521)) (node (lf 1459221259480481796) (lf 100066833055798) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846250187) (lf 1099000914557960212) (lf 16846250187) (lf 16846250187)) (node (lf 3424565) (lf 1062924286098276360) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138823) (lf 3506497) (lf 765688905285795852) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 13086916686) (lf 882806686598234160) (lf 88859811120685952352403462)) (node (lf 15638143175) (lf 117659019165780) (lf 15638143175) (lf 15638143175)) (node (lf 70926084186217) (lf 111057050353700) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 11476770955) (lf 3457393) (lf 1098959680723779604) (lf 11476770955)) (node (lf 131403384971407) (lf 85767141687312) (lf 1098997068683182136) (lf 131403384971407)) (node (lf 133605092909203) (lf 102262098264122) (lf 133605092909203) (lf 133605092909203)) (node (lf 13872528070710259515448) (lf 115455096930352) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 83418980732527781374738436) (lf 89620666875928) (lf 9003001981259928535060) (lf 83418980732527781374738436)) (node (lf 100617327796375) (lf 783712100156669976) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555767837) (lf 122608700391487) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224653501) (lf 122610043551804) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 88521223348365) (lf 837765199141748782) (lf 990907372917112868) (lf 88521223348365)) (node (lf 8389107741) (lf 92369446633500) (lf 8389107741) (lf 8389107741)) (node (lf 15906676933) (lf 1004423672578670604) (lf 15906676933) (lf 15906676933)) (node (lf 3211529) (lf 127558315868264) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483200005) (lf 3244363) (lf 6936741460621285212172) (lf 2483200005)) (node (lf 128105521160329) (lf 10939662420) (lf 118760409694256) (lf 128105521160329)) (node (lf 12175328519692063694914) (lf 1135043456814514296) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846332147) (lf 134155384815652) (lf 16846332147) (lf 16846332147))) (node (node (lf 1140973579) (lf 3391869) (lf 909808493555744788) (lf 1140973579)) (node (lf 62126769446929) (lf 138549740404752) (lf 8117477227315245695044) (lf 62126769446929)) (node (lf 64327135043605) (lf 963875880890449984) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303956185305) (lf 860288695843356722) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14429642887) (lf 117660831105048) (lf 1098971775351734308) (lf 14429642887)) (node (lf 8120705081) (lf 11275206680) (lf 8120705081) (lf 8120705081)) (node (lf 778319) (lf 1004410478170505224) (lf 778319) (lf 778319)) (node (lf 1007727) (lf 990899676537126980) (lf 1007727) (lf 1007727))) (node (node (lf 778273) (lf 1116999921649516590) (lf 828753594659766310) (lf 778273)) (node (lf 1564855) (lf 8043645193033766928412) (lf 1564855) (lf 1564855)) (node (lf 15503777959) (lf 122605479002132) (lf 15503777959) (lf 15503777959)) (node (lf 3473689) (lf 5460866824533992112136) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4765048839) (lf 3424599) (lf 6936804511016068513804) (lf 4765048839)) (node (lf 1053944579064422562) (lf 1135026963804553306) (lf 134154915053616) (lf 1053944579064422562)) (node (lf 15906463885) (lf 1116988373153349678) (lf 15906463885) (lf 15906463885)) (node (lf 8389566549) (lf 1062972118746890278) (lf 8389566549) (lf 8389566549))) (node (node (lf 10035172900632860393480) (lf 13087014947) (lf 7231952420594004721684) (lf 10035172900632860393480)) (node (lf 3825623061) (lf 1135007169977434128) (lf 8117513259410799607882) (lf 3825623061)) (node (lf 135804116066455) (lf 117654187327566) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599027) (lf 1044957721042681906) (lf 16980599027) (lf 16980599027))) (node (node (lf 3959644179) (lf 878307490923020316) (lf 891810587452260388) (lf 3959644179)) (node (lf 94905178124558541550665754) (lf 105560632983576) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876579) (lf 860268902083624972) (lf 876579) (lf 876579)) (node (lf 2023647) (lf 990900776048754758) (lf 2023647) (lf 2023647))) (node (node (lf 1826971) (lf 1116992774085738550) (lf 891806189405732906) (lf 1826971)) (node (lf 1597507) (lf 1116978477548699676) (lf 1597507) (lf 1597507)) (node (lf 7315742795) (lf 1004418175557320724) (lf 7315742795) (lf 7315742795)) (node (lf 3309863) (lf 801715503818375176) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1188963496369373188) (lf 3162467) (lf 1098997065730392076) (lf 1188963496369373188)) (node (lf 7315267621) (lf 11274485776) (lf 9002902918560800620594) (lf 7315267621)) (node (lf 1728595) (lf 1135007169977679926) (lf 1728595) (lf 1728595)) (node (lf 16712130803) (lf 1044940128319766570) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161191059) (lf 107215269134352) (lf 8707745989688981749780) (lf 14161191059)) (node (lf 7852236821) (lf 6443139088) (lf 7852236821) (lf 7852236821)) (node (lf 104576584825608357357961242) (lf 136347495825492) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329235005) (lf 118759604609080) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51129237069837) (lf 107214598897718) (lf 118759872757796) (lf 51129237069837)) (node (lf 4362575931) (lf 119853210615832) (lf 4362575931) (lf 4362575931)) (node (lf 8929278100447367282850) (lf 860288693293219852) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8657838145) (lf 1062960569982378058) (lf 8657838145) (lf 8657838145))) (node (node (lf 6510092321) (lf 1116999922454822970) (lf 1062968270724628522) (lf 6510092321)) (node (lf 1630279) (lf 100066833334326) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 122606955348004) (lf 1941613) (lf 1941613)) (node (lf 3408183) (lf 7748515291257270468616) (lf 3408183) (lf 3408183)))))))
set_option maxRecDepth 524288 in
private def p34999 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf661dd83d887ab0eec1ea450d8a821432284c5410a11141e2a085068a17150428553cf87d6500a9dec3ef27794eb610793ac8afb15f49e7538d84024e3299dc54326754d561089354a67f0efc99f532f841a4cbaa0ac0690469504e0a7941190ea1ef645987bc854f08c411b85b9054d503e15180cd010d1f463e881cca81b01041fc486190f62182400c8b31001502e03481e8a81320b4455540784020f6a368c0650da150163b482a103d1500e03885bf0821500606680cb005d0fe61f083f8a7ff15c40118234a7fb14e43bf8548830b4314919818520a94fee9fd84b7096643e29fdd10b097e4b029fcc6e30a621cb2253c3ef094d4fde1ca851f27d54fd625b92c2a7e71ddc29e93e70902218c43288cd118221c442e85490376133a9f8c7770a3e4f7c9f7c1f327db21f40c887cd90461f329f5c1ff27a54fa615c82bb15754f9e0b286dd090213fa9f2c6e506e5425684a9189212212c48c6454d8a7215329f1c169005d4f8643a88b1916622c29efc53903e6147c2a453dd80ca4bb60238086a59f447c96784b525d94f6e3a687550e51129e32684a6a7b3150c345840f09cd4f5e6fb8f95096a3d42958d0f5256212d495453d5a48e432c25a9256894f042425353d38a721dfc2a4935f07954f460ae848109f94f3e2b88023046d0dd61de8374a79b019404353cb81fe12a29e4c01d0046021a9e3d3bb277d4f160108086a7874674256918aa783150c27653bf80ca08da9dec5410a86128a9ddc5bd0b721da29dcc283051a40829dbc3ef01fe129a84cc6e506e942569db9095095a42629dbc4bb096a467a9dac78307b14ece1f784a68f43223c43787a0a65308342da82328fcb4ca43f2429981820a621bbc3bd06ed4ec61de86e506ed4ebe0b681b2a75b17ec0548262a7571db432b870685530f0415453a9877608041ea53a78b0e172a9d2c6190c2e15fa1fac3e107e94e8e2088434a7432c4c0598bdea73f161c1fc539d8eaa1d2c367539b807a0fee2c683fa905b21bc41653998b3a1c8c33453978e4a19aa802c82f0f6f20543db5001a00a40342599000a72b15942b386f0a727046c0c853918f061cba9c7c61107720adc0608296913722fc460889aa71b0e9c3c183daa7171844301862a8a9714e43bd854aa7130f842c683f6a70f165c8c85385a6d61e043b4538387d6150c20853818d5e1b043b452d5a702164c2c792d4a70346442c59192a6ff04242554311876e0c4203dc03707ee01ec9bec79f104d4d761d9935ca6f700dc1fb537987d601ac20842cf805e04e41678328a6ef150c09f802f02d207a29bac81726e723343f253718a72152c0c7936f90e61f1e46087c6a6db4ca4422536b8dc21b7c2bf53698be6186a11ac20d04690f761dd8785068e0f729b3c3bb07b94d962cc86bb0bb54d8e0e180e2a6c31b8c298872ea6bf207c43cc87b10f14d760ff83cca6b7012407d802ea6b31b740b2835ea6af15041de86ef0ed14d56326810905a906de31e857f0d0219b20dac1b5039e06da45dc5af00be102a3cfc8bb0f3d4d4e07e93518092069c09046d180e210d2366c6d10e9a1b329a7c78b10494d3631085c8a69702ec0cc819f03d14d260318061002a4d149a3c36903d1224e4568892a68b068c05d5343833a07a29a0d16f05d64a7a99fc68f02820ca241dc83b1172209299ec591008212fc1fd533b8d1e0504272533983e607342a487cf119a21c23dac8970f69140628081cd10ca23043e853378d4e1acc3b453358f8221ec45a533383a60744154875d06554cc62f8857f0052098a095c6e30a110496095801902493f1e998827f04fa3f1a998cfc1050a3f9a35fc09f01751ab635686bf0ed14cbe2da823d063601b411b532d824203ee07d80f903d14c9e26f8690a61b16b499388558b961f6e42a87da8e670f0415347318e621d2c39947e184224c323cdc79b0fc120de4378836a6571d2431688cb2653233444c4831917220ea3c5c78b10614c9e00380010b5a086a992c83110ab22e444447938f262152991c5ab0811222e2e5878f8f1e222a419c78f1065210e41f88ad10a51f7645d87dc85470f0415147978f2e210a990c8b90fb54c7e2d685caa63b03fc094531b90ee1eb645087ac827f04ec09f802e827304f409c802e87b70eec1ed4c6f8dc605bc2844b61874208041ed4b539012233445e43cb87660f2a338c0fd05a919ae33885670cd52d365a98b6106820cd45a64b6196a631bc1998b6096a70cfc198833d16a54c6682290390516479a822c27f04fa099c8225317a042455413c9130a62b083414d825ca627469c8a7828520554c468da9157050a40ca649c28b04fe416a648c38f261e0e0c649851119214c3e1c18c8ea61b03f432182d4a61707440ec81b2a60f074c0ed81b2a6030c541a85159a2b24c04983918705ba49ea8acd15905e60b6c1779168a6074c0c17982ef22ad4c263a9874b02da0dd2983c2e105ee456a97ed2fd142623fc15b89a2a5fb4bf44dd82b312294c168a282eb24154c069809159a60a0b9c17e9158a60b45dc1719272a607450c17e922aa60345ac93682eb25214bfe19e833f12954bf615a82bf11dd4bee034806d03d14be602481289f7f4be47df8031006a403a7dfd2f91f9200ec7df52f9806600e401f8fc084ef0a34141827720714bde13b8283051244c297ac1ff0791) (ReplayFast.packedGroup 6 0x4d8aa56c5cb29571e3c413415982b21e22a54c075042e529e2e18248a94b4f1c04354a3a832500aa50c5990cd91fb60f981150fda4f7aa4fc5650ae619b2a4ec26104ba17ec464549b8c061dbca0f88c0a933217c43a549790ca21caa4ac0c301c5524e307949181864e2aa47c1d307b5216e42d88710a9951ce0ad947282d305a40b5802ea8e70e34a39548d82de06ca3e9c7ad0fa54ec60b693b0a91706c40f481390fc151f62a687eda82205523d8c6110182213442287b10fda2264a3e54898c220304438887726e61eb444f947da71e51f40715487849e476aa42c6870ed1520e30a847a8c8f191c3b454818c2a0a5aa3fc201275d51f613c862aa8f7207ca3cc8790a9951de31e866ca8eb1dc4a0154738dae0d82a38c5f104bd51be1278360a8db220ca35c85f09a119eea17862a82bf17fc23a40b1825e0ed415e81fd0ef614e430780c3271618ac05880af114622643d7884b039a2204072847d02be19f433d8077002620e420554698a9a50440a9541b8ef6506c2a5546181665182a22c2bb0efa5112a33c2170489519615182a90c2e098aa24c5432891518e98d854ca8c30af4060824f01c64e3ca2fd3730f5151761e4942d02a5516e09c832aa8b31484a1d54578dde1432a1dc1f3057a02cc2a5943b10ee070c3d680e2a7a70afc9e954378c1e50daa2ac3cb287e038aa29c611056a5112a28c25705455116a22944f914a18aa464c1790a151f463e387d08f9b1f34464544da0860a2c8ff544b84e646da9b1d363032551263478768a88f05bc285543b83e650eaa15c6d711821844127889926e62024a1582968e7305e4377850a8c5f093439946298c5e1ce4314544583e2510e3be83caa8831c2439f862aa87f1ebc40f543d8efe0f2aa1dc54b28734dbc0c95437818611eaa1ad42f0c5950ce44f862c914b208445254318f8e1eeaa17d4250a9950b63e0881ea857070c1b0542982ba1b5424084fea84f500ca12c8791145508e3c9882aa8431b5427f541f91361c22a0ed40328371c24a0cc8a910e5505e2a5931b01c950161fb93f3905a1f529f3c79910e14f461009366a78f018403181e88f2b1e543ea53b98b2e176a9cfc1cd11094e2e071862b0f6222929bdc01f010d4dc606180e4a697451c2c89156a6931dc42909402a68b12cc85d5339913e18aa409c81310f94cce08493318c9a0b5a991c3c128094bd6024934a91af0fb49d142cf877e0b3a46ac5392671234e00f9348854f083415348d18cee4fca467c20d278d23360f9937080f70f8403d48cb8a764f422a4c7770a9123063b7938a917f083c99848b98a764f9a459c037273d22b614493b885330ee414c43fb87c20fea450c3e126f521ee0ea933290df0f8c9914867808a4d121e6c3b307990a5e1dc8296888f0f94223440587c61012205c3e308150c4e1db8312843b081c10e421b840e086a10cc2070431087e103821e88870f94221435d876a0d72164c20b0591208e1d992f487930ecc1e443c787660f1a1e2c3b307890fde1f083f687e70f841f9449587ce1252203c3e3080d10261f18408881b0f8c206449187ce124224cc3e70931124e1f3849289fb14ec27e447b8a7e11ea3e7c8230f9d208641188209027208c40948079046201a3fdc8230ff51fb641187ec8f63208c3d841cd90f607323e5c87b0f95212e43d884a902b21ec43347af90f61eba3e0c87b0f81004e40a80128f4f20543d347a3902a1e8a3f9c8150fe51e564378794913f228444f4849914221223f4c8a10fd11f8e45087e290b322cc42c47f791661fda42fc8b310bd22a646088be90cb2304432480b9182202a3fac8c10fe9220646688808f3323343cc4863919a218a42dc8cd10b5211646688449013233440447fd919a1ff244bc897115121b644b886c82cf22b40b3486b915a21aa41fc8ad107d1f5e45c87d68f1322e43c4484f9172213a3a4c8d30e91224646b8748910f233c3a4488591aa1d22441c8d10e91220646587488bd322442f44561910a158243fc8830ac11f6644085608faf21fc2b047d5910e15820e6c7d703991f4e3ea81cc8f9f1f640e647c38fa607323ccc7cf0399059e3e1816680271e6400947958f2a004a3c8c79100251e363c680128f131e24009435b876a0d6a1afc3b506bd0d861da836089ff14ec27f44cd8a7a1332267c53d099d134629e84d088fb14fc23e444187ca1102222c3e5088910fe1f2843e892f0f9c24b54038a7215222a2c5390a89151e29c8546a7fb07fc9fe53e5877a4f92095c54102554ed61dd93b4a77f08349df5099877a42629e5c3ef27954e1e2cd93868a9707f42a5535d8efe4d729bfc64d26fd4cf61f0933ca6b30ed49ac48bb87c622ea637c53118dd0a961e082a485570f04155425d841e0972130c20f04c1097e107825e8a0b1504282444d87da1132338c2110ce10c9e1df832686570efc195432d877e0cb2251c3ef09450de61de837886e70ef41b94371877a0dc211bc20d046d08ce10682328473083411c4263841e098a98ac0a326290b4610882d085ab084416a44ab87de12aa252c3ef094908c6106823089d3150c27444e78a86139a272c54309c90c961df832486530efc1944b61877a2d8216cc21105b10b4e10882d285af084416b4265841e0992208c3eb082112a61f784a889c3150c27044e38a86138a1ebc3bb07ad)) (q (ReplayFast.packedGroup 6 0x1c411c557b8ada007c11c55798b561012abbc0990bce1112abac8052ae71f040a755718c82199a730c3bd077e042432682d89cbb333419d8c6c9c930ef41e095669bf30ef41e094709ad735ac6fc4e43834e0ea26dac64305a535ae72e8e4305d639841718e4905d236d41de83bb07520eac0d387231ad555be1df83bb2adb1af41a8556b905a0fdaab4c1a925f1559e04f825caacb1a4c1a855638b56016420555618b564e9aaafc4d3276d5576023955b81fe049a72ec3bd077e0b4ca6e86431b6a0c047304d6b9cba0a2c6b55555aaaa0d3aaacc7230755555e32093caaaab1d4c1df876107760d343644231877e0f040328230994f18446535553876a1b5c44055518ffa205aaa7c77d03f60afca2a554d841e0834152449f893e13a2323c64b0c8d552e36b8708a98b170c31094c50869520e0649482aa93144c36a877103e64d241ce94d6961b07f40618b0d0a990fd602b803700fe4df41fa554782621ddcaa2c1f9282350440a7554382f21bbc28454d98ee25362a1fd43f07995506346832caa7f1dc42899402a92b07f4a4a553d8cfa04dc189553b869654aaa9cc2a928ca1d3c5b055378a42064aa9ac1310cee133a406c801101954ce5a18603167d54c62908c28aa5f16541fc552da8321c2aa95c78526cd201e403887caa53183c315535b813e083c9ad55278a36146467e543983e6057428a9439280552fe0f994be820f0cec0835525867604bc33c8312aa47548c145828522a5548e82b827f205d5486a90904b04fe408aa90c28b050a450a831d06304fa45d2841d1b124ce09f48415313a6265484145827f20a5548692e827d20f9547e301870aaa3b05042745411a8221532596c5131659546e36a941caa3307e40a955178cee1a7a083c12f2a25040e083810303d1545614291acaa271ddca34c1f928d154460fb83930ee60cf41e4550f877a05b40f4550d82da0ddaa85c16f0892142aa35c1370cfa51ac40d54098b220fdca048660aa1309c47005507a28a413413891daa74304dc9d05505834203eaa81c36110320f2aa1ec24f06fe1b740b2943d06c220664058818aa03027ca7f54ada95a0fdaa7fc5f104c14dd69ba8296a7630e949d854fd83fe50f2a7dc16d213153e61988adca9ef190c33654f582ba14649c954f3a99a05e4a4e8376a9e31b74a5c54bf82b61b7428a8361297e064aa77c0c303de53b69a494eba636038aa49c77b03fa524aa74c1370cfa07344028310a8c7033411582a88fa71f4c07153e783fa518c07247c3808a02ea06ac53902624f9c2a640d382b60ed40f780d5031a034c06c87c30f7a052a06ac7c90f8a1ef43cc80d50295328e651817305a1539e2ce8668a9cb015c10e54e3854607841964ca3a6aa328c16954e18bf2098aa4dc65f24d54d8e0c881c102953fe608981ed0321332636a8708994f0adc3154c5f85d63fe2058d36301622bd46668cbb18be3322651c64b0a11321e151825702712e1e1659400961b11ec424c84910ed290e162920881631bcc33580b1162e2c0c3b7865f14860e84589851d257214bc58686d50ff62a52521cae714862a525a5c2c526b12916162835e94871b5c32f876f16261fee28e81f929b102c605883a107aa0cbc5b0930905861dac379866b0ff6290c32f82bd246d290e67d82bd0c06506c91a850f08d64eba3fdcd0f171633fc0fe851d0232197ca0183050ff621f2058cb4b0de619aca4d82bd170e53840588cfb194e321c32f8119058a486ca6e90ca8163180ca0d8ca30a3a1b4c5228a43194202c463e54e1868a30dca0d94df8a3a309aa6ec0fd05a1536e0a084e6a937343c3b894da99470af4301941b1946143c28e8513194231f467a82c502de4864229850a9947506c287851d0a2633d40b785090212129c24d82d696974d9c3b583d50de619aca6d8b4b29ba0af45c38ca319f6321c32f83332455328e301941b0a3a29145218ca118fa1b5c058c0b119b52e1e5c38b7518bf1474a0d4b4b8e960af43018b4b18be328c32f811924d6499486584530a3a145c0cd850b1a15328e650942b18b1317e287852f2836328ca4d8c5ea9bb1bcc33594c3057a180c613865f24d6119c932851d186d536e6878cab19fe07f436b851d0cbe5366a0194d7a8321c1a5abc80711212d2e5ab942b169550763b8941ca9ab0aa4111822b06a5534ea0082a8a9a30b1490c54cf87de0fb428354bd858a482aa5cc24f271e52f41b053a18cfa0c429b1d36317be4d8c5899363274252e2a66c44b02ee142a9d0c6f30cd64e82a65c65f0236447a9d0ccfb0a464e82a18d431031953263b781ef0c06531e059938a909b1f3c42654c580ea0392651c6d70daa328aa61c34526ce53063a6874f295d4e8615e8cfb0cbe49949d0905b0c0611cc93554bf8f962042a5ec80b0fcd52ee3088217053152e69b18d0ea837180c15e87710a96506c43b873f267152de02486bea96b012405d54b382ba13fa9b1d36329662f8c15e8aa6a9671dc40f98521269221cc45494b3162e180c385865f160552ce0f9934910e61f1c29094590166065c08d8cfea883088415282a30eba5102a58c4510a1952be11082a9288307841955363a6c62f8c55394410a3a2f52a20c1fd0ee2500c43988771152227ca2053638ee207cc290934910e621dc3e388a90f5a227c9b18b172883180ca2053638166) (ReplayFast.packedGroup 6 0x53923eec5ab0b951e363ee878c9bdf0c5416a4dcf8d1e54726dbd42307f136c61de83bb035636c26bcc0432a5d22de3bc83c9116e1a7a6b2c3bd077655626afcd651086120c6db8d7905d2357a6e5c799102d371e35e93969b83166432086b90cd936de7248dc11b6e39241748e6a9b83371c6e58dc106023b926e5cdc705d60ba46fa4dc7877a0eec6e3827307561c8c6f74dc784e60ba41de83bb2ab23b826d6c0f71b5936c639283ac9b5b18ec24b4d659086120c6b28ec305d2372a6d3d583110936862ce866e9acb210c2418d649aff0adc10d4d6b8b2a010c1fb4d6585c60bec6e04d5b8d7a19aa64dc7790d3e0f3445bc821116d210e2418c9b108638347048e0505ce356a6abd3a7111e20b41f94d398ef20f32421c4831c0a384464d8e091a72388c07b863b1aca355c1de83bb1c920eac1d48dfd035a35ac4218e389ad71d6c3a985ff1ad61ca26b8c1a7024934e66b28d391aca35ac1768e3c9ad70ef41dd8e49075637f43918e3904da38026abcd6b1c460ef41dd8d571c5a06b41d687251c7a12fc6d880ff25f135ae2598d5b9c4e55bc71e4d57897634e66d880491a7134ee2b28ec69a73069c98e4d3189e2125a64dce051aca326c6d883bd07760b6c7218e0c8f371e6c4174c9b85be3812241c483193635923d9c7890f65210e239845f1c5a387404c85e709e2125c4218444993739841de83bf07820eec16894dd05a600942b9864304ca37f469883ab1c4638446d884b50eb60ef43b3875307820eec1d481ad18de38b4394845f1c3a13c464d824f18a534c671e8db105fe3832241cc4b090634c46948dac9a63312c24183011abd120e24183011a523ae41338e491d0d120e1de83bf05a636ec2b9848304ce36da694c3bd077e36d2625c3bd077e5372241c3bd0782564a038c3011b9d001e6b5959500e2001c6b58d7908d655f2004c08f09e21112003c00907e2001c6b58071189634a2004c0071ad60024abd80711ae2099c6ba40719ad655ec003827d04e23992004c0071ad60efc1e0807100ca3dac11c856d2b1e002416e8e6c8013001c00485891b8e35ac6ad8eb280e3120c6988d6b2af6001c004858907ee01c469c827308d6355a038cd6b2af6001c00485891b8e01c4ac68e751ab609cc6d34d319ad6001cad58e949a5335acabd80071ae209cc7414c4b88e21164ac88e828907001c01a803b008635ac16e82eb0906312c2328d3a9897371c6b58753077e1d841e080651ed608e47768f090ac615bc21586cf0cd9120e6948f6b1afd00266e38483001211ac7d947d9855a50f2004c0071b8e35ac13980088907371c6d080071b8e35ac1388009aaf639fa003c0091d7e001c6b2803d084e3842004c0071d7e34c40188d64800f001c75f95af1895001e6258d6b1c023d0c6e38e330c42160c1df83c100ca08e42d2856f00e2385c75f80090002001c0208db10b922224447878f0f1620b420583f3098e4edc7118483095a1f6471685df08ba38727a1ce3908d63afc71c8d65007a3d0a75fd3291d7e312e2328e108f4b0abc15c8c4a8f3f1e943cf807caacb16ac2e45329a652359471c956504f237f2ab2d57b1ad54ca675f8f4388c6384275fd56507e2371c6b580711e8638cc70b8e011a6216ac02c88a1105e209c3d1878f00fa1724ad1862108d638e26e3cd6b077e0f04994823d2b12371c70495a71b61371eac48d6b077e0f04994823d1b8d3a0e6b5957b1d063a547598e6508e209c46ba4e839ad655ec13e82672b5635c42388e829b8f5654ad48dc705d23afaad4c2f52b5156c632093b2ab130efc6b583c10b6a5622ad7c043006e34c2ad6c6410afd56ae133957b1ce156a616e95951b81569e16f95951c0956969be83f8ab47380406c8d64ab4300dc1fc937d00f939b61338e6d2af70ef41df83c104be55ec12e4f439e8616242c38e109e873d0c2ca8e32ab3f04c4a8b959ba66a053aaccc2bf056e3122ab2c42f1c4d3ba602c807e9d8f15cc3344d5bab2a356c7088ec72b320b8c1748f4f1e1a373c2ce87232b3d356eaca83bf0776356c7028ee91c123dac69880372b3638f431a82e71c1a567437987271c5a12e41fc882b112e5594330559d877a0eec1d5559b9ab656547028ee91c1255bc7134fb98c824eda774c3bd07760b8416d8e3d2ab238326adc3bd0776566cace82e305ba356c7dc83ab1dd1567e1df83c10cde15bcac4c2392aab005401081269f731c8c774cee92ade3c6a7b5c23b0461356e02180711ed63ee478485ab2aaa08ec6ad80592b120fdaaced5951dca0ef41dd8df91cd609bcaac8ec2ab3756541758e8d04ce37e47355555877e0eecaaa55999c22565e1758ec6aaff01640a4807eaafb0ef41e095951c0a3b84abf856d04e655f2abfc3bd077e0f0411c801f04e655faacac3bd077e0f0416982d10ade008411c5593813e0992ac8c75b077a1d941df83c12b1e15b42fe8239003e0972ac7c3bd078209fc139825f1cc9563601a85ab00b20efc1dd882f104e1e8c3c7807d0b92172c16e82bd0d260d447474f27857a4e2a6d3c3bd077609c417482e31b4e37bc7218f26ab1717ec0548264ab130efc1dd882f104e1e8c3c7807f0b960d0434983511e11561e4308884a8f351e44025585877e0eec1a655838a7e03240e6558195060ce4543557f84ba39aaabec25f1cd501c61df83c10b7e))) (q (q (ReplayFast.packedGroup 6 0x31c2a18f091f1e0f9c2a0805b19aa28d467480c508061e2402e8095012e396a02ec5410a8633a445581f91a4e03543bd8cf280b73e7c1fc882508323d940638f091f1e016c04988ab1e8e07e4063854309da1af47828f091f1e349c29b805d09e211e42a3842f10e235540a2879880bb22ac0fc884f0f16031c7848f8f07ce349c29b8f7d2b223a0410480c5012212542ab86310c76102c76f80bf0c72017428040bf8a86144c28a8cef179a4ec416b80fd16f102461f3848b0995016e7cf88ab018e150c27686bd1e0a016c6f68149085e355202dc0c71e123e3c2a18cd3115604c47cf83f9104a3d1c20c8f6503f2349c29b810d0122016c02c814d0f721e64049c4f308b63eb2048c10d1156150c6698131143a3e7c1fc88251e8e07e406384ed0d7a3c247c783e71a4e14dc3c48163017e05343dc87990126024472dce5b1ef902fe2a18cd3115607e4693875103ae568405f80d50efe4d9c6564f47818e150c45584ed0d7a3c147848f8f07ce078c3af854119e233ac66b8a39091a122c2658f65279e0cac1998c788997150420184010f121f5c044843b0bba11347be40c7818e087e7a384231f3d031e7dd80c7043e11760218e36843f3eec265821e88b713ec7be959108b611747408fb704f2369272dd5911d0119d69f086a2843f50cc6f68fbb2b1a18cca8e859107f220ac4368825109e4c843c588ab0682195cada8fad09e213cc7be95911d02087cad4852a843f22acaa3854311561ddc0fc8d270a6e125400680f1029e1ee43e08799116a1a8c33a867908163d949e78e5b052a087aadacfbb024a06ac79282fd1c6d50ce6f68fbb2b1a18cca8e859107f220ac44b866128663eb4ada8fb70dfa3c94addc1ab024956d62338facab5305ec092543389e21bec7be8fb72b22117c74094331b4956367dd85430a825632a8ecfbb0a861504a8e958d9f1e0fbc9bf8edf1e8656a2a8ecfbb0b220fe44158897104a213c3198491092e03bcada951d2b765634330551d8ea21d7c19786c92a3956ee455854119e256e609881f90ee256dea099402ab6b3eec2c883f9104a213c319849701de37b407a80e9001e22ac24881311056225c41787a71a4e1d4429b875f0a8233c466a8f9f03f24f0434986c90cc20cbc290814f024a049c3dc80b90f32369406180b4ab6720ec1fd55af8bbe214c3c9883f1056111400183faab57019c9c155a985da37b2ad3c82507e5031e25f84b3018e37b2ad1c6fb19ed565605681d703be15040868187035e13c42588bceab2715045eb8cf70a2a33f2ac8c5412b1f02a42fd844cab1303f4ac1c64305ad50ce1388e3696cb1c9429a44cb860238da264c4cb099211e423b939e926f007c05d48ab9f3e22ac7be893708323d92455c451115524de5b295831f1e56247a394331b4a22ac49b84671f6d24de047803d07ce16342ef83f7104a20b44188e05088a1004240848b126e1f52ac4c4611155560e9de85431e8637b43208fbb094e0bb476f543388d222aa063cf431f1d031606280c70f1122ae4558fad0a8250cc289851d16dd50ce7d6854116fe145c5b84f6b857e3daa5b6c363075522ae7d6854111562e0c5c4851116ed22ae71b958d1f5a22ac6f6958905d23b7cabe8f8f096250ccac183a50c860b4c5b68b3706922dd2ac6c6932a3956264558ded06023eeaac1c8ab1bda3eb41748edf2afa3e3c25894818a825202abec5430a823bb2455c8ab02494cc61b183a8915738dc4558edf28660bac7dd81a71b4a1c8c1458fb6915750cc0d38da5074a1bcc7d680fd05ae4cc431886431f1e3eec2578e370b2600eca8e86930cc222ac41683f91e8e55ae0268126aa3b150c2768f9ea867075c0ef8f25286654740d980491c6e0b8c76f952f81fa049aa8ec125286552461ed8350a8673c946f682fb1c6d2db6a198fbb16da3c12592cb2529222dfc2908b82a923145428d8b88a9032dbc5b88515164550ce78294331c6e0bbc17a82dd1e4a37b476f81a70c8603f46d282d706c609c4740543d8c8619baa19ce371e0a0bd40928dec96f32de46f64b7b819252025bcc2f51c6d2db617b8e3696cb2db45b28fad0a8615045bc851116f52d962878f9f08d236942a18b7b16ca2df4307842f151a355406c8fcca6eb165471b4b6d8a862db2994cfc928054c7e2a185410a2614746744d058a86150467785111a094016802811ea63b032430a93749fbf12fc25a8fbb1e123e3a7b5c77d0c1e07ec7b583cc9f9b1dec2a58fc9a84a18b27d9c77d078d3daea19881c9d0f3a1c6cd4ec3905e1e8c7618ee89d0f3a1c6d2488faad6223a7a1c5430a821292784c6412779129607f84a49ddb0fbc9bf4ee58e4e3afe0d585349aff17246bf807c9d0f3afc2c383f7104e1e3c7438ee18a861a4c2764ec3904e1e3c41787a3104a1e2c2d5840900b2172403e860f057a07d4a484d8f9b1e4f3c6b74ebf808635a2743c5870a8655846c793cf263e35ba385c7710e153a0e5eb8e7f8a262f3a73ac20d048539b629c851d0caa1524596d3e10d3d2c965928b2d164d39aea5585c89cc3017c10d4e3d9c7a0bac1768fc89c7b3f341808fde9c670c541544e2d86c64eb2711c363062a0b4270ec495001a102a70bc6e30a09022e04587889c1b05bc2864e0986c60b5a702c08f1c0910262d58059081138162ef84429bfb0c5411b4df58b5a) (ReplayFast.packedGroup 6 0x209c3c5932110621e8c3d3878f088a110c0c184f501ea3d649e78e530b5a015c6fa821b07ea172c2e486790c2204bc34c847881eb16ac02c847701ea102a0bfc03d095a002441d83f8816b3d0c0bf4013817e01440af801100b63d0c2aa80131ee23e5404785e30bca02d40bfc42f1a9102d67a180b501b23a8207ac5cb00fe1a5434c95872a6902d625c80f1007a161c1fc882f0f4e060c413878f1a4a14dc05a817f274e568434a869900aa4e7a078c58700a6132a009c55d017e01440af8011007a016c2c38537095a0fe4412882f0f16213c3d3848f1a463e0c2d48d470026125c007800d01e203d4104861303061234265c0d12b411236426847a830700f40c180d70169082620484ca8027348c01e8587095a0fe4413878f104a4c843c585550a8614dc36d84f3002610247aa93cf1ca2015c6fa821b07ea172cad085c90cf21844097869901a2035c9cf40138db600f42c384ad07f22094427878b105e157c1f085a7091a004c062808d0411169e2d384cb88323d52009c543091a132c0098f5500ae4f3c7284209815a08222d4c42f02bd082630984750bfe08222d3c55d0aaa3872265c48d08061e22247c0bf00a2057c008803d00b6161c25683f9104a213c2ae8555011e13c42488497001a123c265842f1ab9132e413878f105e1e8c01e8587274e1724265807f0eea0d04acf448f8aba014405f815f002212b401e805b0b0e0fe4412884f09e2125c07a849102660034418808f0882209c3c78555085e4e9c2c383f9105621b441787a30d321a6c24786570a49123e29b85412a8e2a3c06181fd0a9a01fc4388d170f3100eeab987f880233d0c02d8f351ea23ce42c28633095e123c2178501002200ec70a401189e20f9400488410f2e1e4c3ea8011092d14062a185ad0b5639349e78f30807714dc68f85e300b61a5434c85e50e92227c2ef8555007612bc31985851a7e1404428878f0b9209f431545018bc614dc2f2888510c221e4278808f0a82124424b800d026603d426884cb0a9a132467044cb8306035c3cf80b4891f3d447a18f39095e18cc02d85851a3e14dc2478ecb01fa385410284cb0aaa17742f38e730a02222c45345018ec6079c33086ff05ee3c44778836305a238cc12f44cb895e13c4319858507ca00244208797112e1e4c3ea86610922125c2d385a90b561bd437c813328d9123e1758e1482bf057c79e44878a8233d223cc4f709ea4e7a10fd3cf0869057e3af80510ea21b1c05f805b0b0e00f423c83f9104a20bc41393210f461e3c7d4821f0d361a6478084870b5a123c6a680571bea086c6a6803d00b6161c05685c900fe568409781f5029e036423a861102bd123e0238e2b05d654bc76c44878a86395c9e7848689173aa413e8e2a8913150c72b93cf1eb9121e21a823b27b911e625c8fa888bb150c73193cf1ed9087e10f8fa8887313c467a421f807a161c3ac87510a8212e41fc882b112e087c67a8cfb0a2614543308d0317aa18c431a86330e5a0e940498ed2843f12e42c385430a820fbc9bf80ff095618c42b985670cc21bcc37d821f05d6182c771421f8c1638ea0afc7bf0bfe4ce205fce31012309f47564051815a016c784809102be0f9404780511f1a3d042c3803d08ea087c05f83f7104a20c421c8445090e12243eb87890b5611747b044398b3a177471882870c161c8c79140bf815a016c05f809102be01447a08475007a161c7848f8d011e075c0ef854107f22094418884f087211146d685e71dba39f4ac4836303663c8c1cc8bce8873087c2ce805b0b0e3c247c683e50a8611e45198cd3146210e424580f7091e3b743eb86430b4a19bc303857e8917213c7848f8d0ea21d7c3c4849508ba18ec7b08edd00b2017c3f094f71aa2396421783150d9d11e6246878908ba3d8402c8f9b085e354222ec543279e396420e80571aa1087e1028e3080a3014410f84ad1c2a09f474c421f9e12087a028c15f1e120144278821e88b717c430540519e12014410fce2504fa3a82028c0ad08ea057c0eb81df0a82087c02881b31e22062c5e740518a82150c6748a3519aa167404783e50e463854337803b0ade190c765809501ee215c009805108064e0c798421f8a82335467880ad08ea16742ff815f011e19440eb81df0a6e161c01e83f9104a20bc4158831109e1e9c4368009012a15742f2849701e203d410f8bcf0a5202d40d986f30ee2030c0fe837b0e0a19bc46386431a3a073210fc15f0bc6150467880ad08ea17fc0bd818b03061484ac987231c1e33cc13e81638ef619ea0afc15f02c63e02104c47b109617a20b1c59d02c63884337866b0c863b4416e8ef90d7a3dda0b1c7231e2e0a1c710415f815a057a048c05b08c6108c2098f771e123e6c7d28f5d0b0616ac048888d269a3aa2048c83f012102fe78480ad03ae077c2a08de91bb606bc6ef84f1017e2f3c06ac4ad1ba6031e2118de4817f376c6f48f091bbe13c42a080b315fa150428f8b08812b13c46d6409381fa0b5a048c5df00120a2c712405d8c86382202dc21f018e3c247c7854100b63f7c2568ded1f5a017479287251d7d017671b80c71f3e150c27686bd05de3c1202dd37508ba031c7848f8f0a863e7c27686bd1e0a016c07480ef01ee37b476f864305ae049c0248da51c6e09c41778e8106c63c9202dcf9f07f220947a384191eca)) (q (ReplayFast.packedGroup 6 0x11941f1445d81de34c21f1c48702fe0f8c06385c319d2161c22e80110d321fe47a188ab1b3638ac7d28f891db20814021863b280a17742ef80a11eed34860d394b69157170c22e8699090e05fc1ff80fd086a1d9e023812688bb121c22e855b9db20ba4715445d8ece117467488ab090e05fc2c3804107f2209c3c78e2b05ea3c042ad86932ac11176243817f07fe117268fc6431bdd33a679e84878b86121c2118ce91e9a1fe4211848719d23d342ce8e1505f63c4439182f505d23bc476586bd1a3b190c3344ce9890e108c70a827f1d3120e67418bd0890f33a441c84870b8634740088d6905de361268ec2f51a2f0bc47074ce99072121c68b842f19d1345e2e18d1700221a643fc8d691b560b741398d7d1ae60d8cac44d17806e05fc2c388ab2b4a55fa674c5c31a5a34d417a801096f30d8c1944839890e20e43ea8d8104fa3a4241cc7d51c15121e2438839008222ac7848b790b0e0fe4413878f018e4d342358f9296f33c2475048398b861a647a188391c49121e3ea848696cb1ddca1c4a319462381c17d8ec494630ba41728e0e890f05fc2438587018e28c470583f3105e209c3d1878f0b960d042178d35006e3ba2518c587018e010c1fc88270f1e3b842e544878b8622ac2568699009228c42438f0305ba0bbc76e8b791e45121e024815f0352121c3cb4a318092382c718815f0352383c09482db01fa381a3b3c5c30ab3395c3b380110d3235bc6fd80490ab2398c17582fd1c8a2de4725455983c61d7c3ea8e4706560b742ac47679cae1d9c7318dfb05ea1f547234767860237ea2adc75103ae019411d83151bfa0d3c2b782d307b60c543b381e70ab522ae4558b6514620bec17a8ce91de21f5479e4ce99e1212ec25a8f891f1a3c646e38efa94632d944558a3106023d42518cb65115604342a18541097e4f5c1f7937f14612d964558b651c2a12fc71f4b6596ca334e7848e2496cb22ac25a8e149157118421188aa946b38fc518c2e91dcd22ae4558f091f36287625e8fa891573e6c244c4b11f1105fe0bf80be88bb170c21a40bf8a8602fa0bfc5c31156122422e827f02fe0c043fc417f8a8605fa244c4891157150c74d93cf1c8112262e18489146a1a645b28011115628743fc854314624f3c23284349463170c1228e5f0c42309250ec7d514622872244c2f5143a1f542444a3180920bbc16e8a3096f3069c2434b658b86004445586990a863d0c5b28b79279e334c79884ad08d23d82669c5c3002211944554b798b861a647a18b65002222ac5bc8e4d095a11a472c4b799c9e10542444a35885e12222adc363054d14060d394b4818f170c2d285ad0b56140451a95ab16f2004434c88ab018e334c2ad82e31ae23c52669c5a50b5a16ac2808a352b562de46698d211439334ead58ce896f316b42d58501146a169472780c705d20bd42ad8cd314391ede07e884c8a0316ac2d685c30a0211743db80110d3222ac063804905d60bf4518c55b01fa04840d38a311e291ede2d585ad0a02347422e455b8a862de2280c5ab0b5a12243ea85ab0b5a078c2a1875f0b86287468f845d0a021a6406382dd1a424f3c19585598fc23912280c5ab0b5a28740a485ab0b5a347c22e84890846140401b8d170a9e15642ad85411e124f045b28693096a03bc1fc8b7116c62dbc412882f104e03143db87a30f1e047c03f85cd02ba145402a877b11a934862d585ad0b86004434c88ab018e0b741778ecf26a63c5268fc2f7018d347618080c69a371af42764d178a8634849e78d1a99d3393c669c23b00ca37f25bccecf279e39125b2c5431ca64f3c7ac4a358a86350c9e78d369463150c9e793511c9528762a18ef5279e391a455c5431b1d229e11d93be91174c843ce484d8092049a063c543018d210604f826090733d0c3ea8efb05ba0bbc76993531e311fe6008846308d61bd23eac6bd27811e7e1a8869329591e5e3cb82dd05de3b123cbceeb05c63b0237cc7a310711bd67438d8a8d3300446b1869908d637ca36dc31505a502862a080a108991a666d9827f1b7d1a5616a83788c730cf40a7942d079113ce58c82b9199d10e67c084f11f250046008845309e610e400895910c2709e46ff45e98a36178e2908cf08b5352ac9d345a78df619822afc65d1a0113ce21c8e3a89970094094448f804a005c093443984fa0044ac882711cd1004621c827d002210e4233828b1d6d12362a08ee4890f03f40904479a9560fe221cc0110872119c71d4439850a380a1fac047278a049a104c5ad00ae086a0bfcf69279e397a0afc1ab0a822d9207acbd501662c0a078c5f104c5031e2d685ab017f37ec9e78e1a80a307fc3bf83cd26be4ff2008c0510022376c0638df71bd202fc6fb8de91ba612e405681d703be06bc2a08bcf01662bf205fc5430a8213c46ef83ef26fe02d66e282eb1b65004e2438cfb0a2a2f52008c051017e004400980b508463d0c3a8875f0d8e15047d48f89095e10e205ac0bf00a200440098f431dc23ea43ac87510a823e2425784f108c61ca4ad18fa48027004c3a8875f08461b1a009c54309da3dda008c0bf00a2016c0af8f4300220f842c3803d002602d47b88f83095a18cc1fc882501e21f5c1028e2081e3150c2d685ab1ca24f3c7aa40b5807a016c2c383e11e86150c29b808f02fe34947ca80b5097222cc0788825105e) (q (ReplayFast.packedGroup 6 0x188489dc26d227552b658b937f95262b6c580952526fe1fd43ff4fad81963eb23edc5ad04121f6c2e4548b9fce3f6e1368fdaa9130a14136901e9fd338f47f443c98ef207dc1e4547d99723da467c547b8cba046488c4c83826204bc641546d8c1a059aa2cc65728ab2cb42a6403b83ea515467c8c8526fe0464097803aa8ab1ddc9e9854d18f621d43fb937ea8a733346638cb903fa1ddc2a688750fee4dfc5af54338eee07e42a688750fee4dfc5804fdf986a30ec0fe87770a9a21d43fb8c2526fe2cfa424c1f90f21157e32b855e8f2319e473641678572331c6588ccd03fa030c3bb847d10921532075c1db1fbe0a8a058c0b11a29025e32b876d018614fc0fa869f116a22bc3e0884b039a554c440814f02a611ec07580970daa044c08b807702ce1e42a16c17902de0ebaa15cabb055e2fc2643ca93055e2d221b2c36505ad2e1e5c381e1190d2e1e3b287630eba07a45c3832ca853503c15c8b011616145c58c540f9972330c28b8ccea81b07e42a388750f7a053c0898be327a62ec29f4cadb27a707e49e953dd855e31846218b4927ba31723d2c7a515e60ab456553dd83fa4f4e33c812f0eee153443a939b8f7a2004458939aa73f1dec2a688750f7a053c08c8b02a73738740a782ed0d3d448e5438ad315e22bac097877b03f23e3a87ec2c51c39369687e8da522454e0e3ba837b03f2153443a87f715664dfe08c865d06114dd62eb824aa69b1db432b869e91a71d943b18045010e234ca07534988561af42d1533980ca018c196531f8eee07e42a64937802a24da93fd27f234d4a261b18d3ea4ff18848d250d7833a02ea869c5650ac6186a41bc7df106e22ea841c31b046d3da60ff8f6887935494aa883c89fbf0da405394649f770da41314fb78eca1d8c16a82d306ca04040f44fad813e0a8a7cfc1d303461afc1514f9b822650427c9c119029d3e3e2a6811928253e361d182d69efb4ff49af88229ed31dfca3d88228f431e8403e4f658b5a3b825f2c29d0eae1d8c3a7875d07560ec40b681a317ca4c8a7acc02501752f967918378919323247ac8be48ceb19d42a64f599eb2166414191829eb30a0c7ac4f618cf21a8a7aec67916ad3d663ab874f0e56460c8c38f150bae3d627aac0371ea93d667ac8c3d0df611a48c04f59857a180c55f4f5580fa3c169be88a09dcb4f842a64be591922f942cc91b097cb23245f285d723612f963ab874f0e5646145f2874f1dca3c127a6c8770c4b227c3124f47a7d230427a0c33f067a2e2a79ac82d1c953c9614e861a9e47040416a488b806e015c104888b00f923262e185690aca1d943ab876311923c94141826d1e2a44d42348465013e34fc2d1917904c20a7414f8245225601143e18f2302da01041ba908f033e522a792c8c90b8615943ab874f1e2a4614234846504d21cbc2d19191227a027c130829d1e492f961cd8399071e2f94a038cce9cd739ac1fb4ef98b5a3be2792d12f048a3c944448f35083a465a79ad5611e631a4c3354f258aca4c84134913d013e09841488d8f083a017c8cb4f238b5a15942c085630c361074148917b00be086c3cd83f69193232478acf1505060a048184f15a04a0a148c24ef58aca158c77a48c98aca1d5c3a7846908aa1cbc4648ee51e0a30f41cf8b9e9e0b0af455f839f153123263ab874f0e5e46048c2862104da44d469f8ee5187a2e7c28d88c918653c0e02293cc9df300dc7258d7f80ae2094417882726421e8c3c78d7e9deb0a7411a801f04c13ba614e825e9dcb4fa4a038c111dc70af45574ee18b0e52b276fc53d29d13b760fc947c9da70334a6a47b1857a1ec2767c2bd29113afe0fd9454859f15e41674d258a2234922d3c58b0b4d3ade28795949d4300f41fb4e6d8eda39b274dc58326993a66289951a9d23548c8414e878ede547a741c1f32a6d1fee3b887fa9d031bbca794e7d8efa514a739c38b2855233e29194ca846308c44674e69855e23a26dfc5b11b7d24fe0f9893e9a9307f46a4445d89621172731c5872819341698f8d049cbf1454a934e5b873e516272cc1fd27a5395e28c94289197146446545498a721522460c2b11181089e09e8226893f1a1c24f4e538a5e542a728c1f32691393e1f0939a91670f8445948238efe208a637c54118dd39361d8816d06f1392e2c388a09c8f16441fc48d3813e018403288d31c8b519412e4e41835604a271bc51127f938ce34794da8b6716c42d987689c3b19e41884e09813e026c3994e03a806212423e4dfb82de14226f6c1d903a206ba6f4c5f3089936fe2f585970afd01ae03581e8844f089c1954dab9b56435417190969b570bec17291609b4b12e425f911a9b1f16b410d4d8b9b160bac17491069b17434c180927e9afb35f4944830121ad35f617582e9224535ce32382d68b7f08341f585bf26d524fe28a9402927b24f449f857e9adf14a4435885296572cac08c8bd49ac7147c8894d559aaa046c0898b589aab2c8408c8bbc9aa30b141824d49856e0304a75854a9a8f180c3b7862a9a87030c307847c9a7f027c1314d378e9e1d5c3944d318f021b1a696c20107b1349e3078fcc9a4b22e4a4b85469a4707f4a9f4ce983e6064a455c7772a2d216e43e882126b91fe63bb81f910b654d2243c30105da381a1f1c48707c63c243fc8d9b1f1211842e180111f3656542278f768ff3) (ReplayFast.packedGroup 6 0x47f271ec3fd1ad647ea469c045013a4f8c3e148c98b5e39821b2c10506c90d7671e8fd905d23fea0cbd42d0a1506560ca81b9032d055601d835d119105460aa81bb02a1232646988c904fe09f45cf8b3f0226049480c48c9919216842cc8aa9052209fc822827d057a3a4483b8ef5206e222c7e390d9885e4c4a852c11b27e141760f785211ca22de443a887301b21ef43e393629faf07040c84ef985860c12469c8c90b423b8c2b385650e9e501c5b0827f208a09f413193ad004a0b5c82e82e9203206ac23a48c9919209fc822827d11a60d8c84282eb20b9234e2b3856504fe411413e8263210a009417582d720b9232613d827f04fa41c21aec03b11923b8c6b890d90b3216841ae827f04ce44bc5cf8aa90b02234c59f8113224243fc7eb90b11df23bd4852512f8aca0e8469f927f21612d4e45e870486bb436432888c91dc635c42b2827f04ce0af41ae84ab16a619ac1d18d3f1fc2046c8584e878a423944a0c8e8696a712ac15e866514fe3f8455f81130a4611a488e435d86f60e9c1d08abf1a7e2ab43b790b10dae0ba43828b5306b943664648d711192159413f826721b20c04174920725124a2a86cd12521620bac69f836321b12de62908e5126de065a464cee30e9e0f6ca0381d103a62324771874f280e2de45cf8b3f04f609fc08990f296f312ac13d827f057a43cc0898a7e91931d943b192f50092132a255c2bd153100ee3a788c9007612ac897934926ce0744986903126fe15942b1875d00ca0a747748b7904714c362b2804529e64c329e6c00107ed4e1e80e82bd0b354dfe2eb8242a69300ec255912f0bae4d229bac2bb057a2baa9a4c7a504860a74986c42f235946aea75919985760af457a517384da44ca897d12f09552fd61998bf4958b4c846c745c78ef23f7a255c03b119215942b1874f0eba12ac562936703a2171c1209031053a3ba41308363003e0ca411c4c6198c20abc58b513b857a0ac480e8221159a0d04540501da03a0d0419a8a82a03b2b741998a948b8f171c21693128b8f2b1455482910b023f1c8188e9122763bd480e82090b5a4c8444485c71e8e1a6c98885a10b920af4310937e9e8f2af415e8c3a8b8f1d3c9b382010b021a4c2e381251e8d457e59f8341187544eea909174895700ec464915f26ea12aa894ca9b02262a022cdc59b0f3f0d0419a8b508b3732241998b8a89571d3c9b3820103a2073c2b387570eba1e7c2cc859b08d2115420d842d0a16139c8d6809f0d7e52d400c84ab212a4e1c7f0c2bd15651e7e3a7936704022aa40e780ad06f616043ab846908aa1194285879f1dea027c43d94b51e8e3f845ff8333167d3f868b68fe122e63be4894479fa91644ec3cf803707ee209c3c79199186a2e7c6198b650b99466615e862315722a64a1c8ab6a2bf00ec562d3751dc51e963d282bb057a0ac4562512d96be0d04666509380da08da818d4892061036e1e787650ec64f3404380eb278d00ee01d843101b53f7e0fb945c9f3f466484982ed22bd036e01d842f01b64c4a5c3c2bd1515036e464803b269210bc042856501b653cc8d6479fa97e464206dc8c91ae21e7c06d87a48f3f232401d9349085e021411d85690aca03ac7cf879f06a22e1c69f91ac8f3f08ec21385a31ae20a4406d80eb0b021d5c34983491fbe19940d684550a1650a489691ab231a16b4986879e81b70aec15e80db150e0464575550b98c60abc58c50d7813a435aa79cd3f07421afaa75cb1705723332a74c16b02ea0ebaa6ac06309d150ae0fc8e98a69300ec897c8c9085e4d2280ed12f050a40729a4caa911a64c4a7a3c2bd01b629fc0898a98955350ac15e82b115513b8e7a382bb1dc53f7e3a7875d26923f7c36348d3808a4f3446954cb87421f0aa5fc26d226d52b62968728a86750cc15d82b117d151b63328350a8ab05e41bc513ba27646c2a19cc11055a2fc29bec6bd06a902069be8080a10701b4841537f911646427efc665076100ee464937f0bae16647ef803b270f4c4c8d391a908d234dc8d186fb18794dfe4648fdf065e0dec9bf9387048a085ca198345069652b2a19c8c900764dfc9c382451fbe50cc3d253879fbe2aea9bfc8c91fbe00ec197937f270e0d141a5824527ba50ce14e91aca70f23249bf8fdf007609143d282210ace0ff42d1843507fe51b43328be526254dfe7ef803b0c1a306c061832f06f60ff42d184350ca20ffc23e88470fee0c2493fcb3f023230927efc2bd1fbe175c15d8aaf007616641bd87570e9e2ae493f9387050a09b43018abf074e0e8c394852d15322ab4a5f8ab6a4ff3bd48d6d1a704da44e27efc03b24fd036e84d8621213900ee197837b235a108c21685a30d7a3f7c122821700762c5ca19834526fd00ee2b285630c3646b421684230b461af47ef824528660ae414e948b01b60d141e786bd0ca20cbc1bd94cb00762e145a887770cf25152a65c37b1a1e2e2c64480b1025e0e9ca068be30a3e33faa19c7a5270708841a84fdf885a108c2d186bd235a0cbc1bd8fdf162e2c44a198a929fbf0dec7ef51ad8aca158c15e8423085a10642d193830c3609142d186bd272e160414e948b29aa02b46b894cb236246448cb91ad213a188c01b84bb1d86398a9c1c6bd065e2af453f938315714e1e2c093871fce44bca6dc0571ea953567488621206344f41359030a997))))) (q (q (q (ReplayFast.packedGroup 6 0x4f8e0978f9a9fd3036c2e3803b0b2e16743a7875d1fd24d9c19783530d8e13ac9f493e302323f827f4c0db0b8e00ec2cb859d0e9e1d740f582011fd212ac36486c709d6044c19793e3a8a21dec2a688750f7a053c5fdc12f02622fea06dc5650ac6186c01d859d0b2e171c8b680db03d6073c100930d1fd24dbe3ab860d157630d461d8c1b173e0e640598777022650e42a68b0d186621cc21b850b0f8e143c0ca530d868a4aa611082429fd3171c01d859f0b3a17fc2c08f4728a2514c3048fe8a2db1d3c3ae913f868e1b227f4c77b040212ac08981eb0c1a0d042a68aef1dba21d443888730f7a21143e39547029e071c0e0847d2ac61e2c41288a11fd20af41cc8abf0cae4aa27f4c1eb06f60f3c0c6827d22d92c2e89f826b2065036e3a785c707b60deca61803b0bfe1d5c22984670c12065c06d8b0b03ea30d49868c3c96172c4458c942b1615036e06d87570076119c304874f0b8e0f6c229819706f64d9c19794c307ba167c2cb859d0bfe18347a387751fd210d41ff936f021a4fa4a28854d27c621c40e3884508fa514e15e8ab0a8a30af455c4fe98ace10647f453e983f207d455c53e3829e1ef43dd887521fe30e27f4c7650ec61d7427681411b9e12a4081810905420cb206dc03b0c121d3c2e383db06f64d9c19794c307ba0f0c2ce807501b610bc20e80471c664f8c7f480b0a7c73d1c9b7d47b1fc145969b794029fd351ec7f4813119d93fa6a3d951319f13e7e5e893d3175d35f66be8f9f22ca46ca674d36f19d11be602c95630df201f21aec35d1fd143f69f182af188643f462353e395b62b9487ec12f21f91eee32b876d0f761f0445488b527bb1c1439e869ea6ff4d8c9ee93e8a07b4dfc811826720794dfe13e826b22654d8e58882af18b94d0e55282af175543660ad90d8a40b1deca34516585da0c048b251fd8ef64cd27a0c74f0eba0d2c3644acd85620af45664e3d85620af45604ccd857a0ac45644837906e2322658c65d259d2cae0898b2a8b8f3b8c9a185c70b9b2a4c15c8b5e8b8f33349a180750076165c2ce874f0eba171c36483490d8e13ac1978c8319620ae41c785cd162132c6663937f1c79171e666934300761d74a758cb11e8207dc15c87a5010a020c03a856b0ad2171c096812f02622b6c5838221065a47f4272810926c5171e15c92050b8d47f62108b11010a020c2ce8b0127c62b6c33c8e6d23f94f8e3d2856b0ad208840a0832d1b9e042499981190cba00bc3b38257206d32c69a18ccd00ea00ec2cb8af303ea1e9465880c329d64f8c66387770a9a21dc3d680df050209f4a29543186860cdc644542984f60a0481553e3865e0cec121822118d94dfe3b88609199d4d0e9a18ee295df07e45775363a6665004a28802ea69304ec2545343999a01d401d85970b3a1d3c3ae82bb057a2bc43bd934323321b241a4832f15a64cd45435343857a0aec5788075150e1dec3d282bd0576041c569822104860cbc76e811926e94cd60979468999b3334771530d9d3230ca93fc1d9065946ee0978e1ca243142c2828173276533363d2803b0b2e16743a7875d049609141978217044244848f68ccd0d8e13ac8dd82b9071e481e7b48b10999b1e948908ccd057253ac01d8597048a08848f6821704960cbc54982b9079248161cb91fd8c122c62666d1210f4a00ec5798597048a08848f6824b065e331c0fe8609199947b656d82b918d946ee5af8cc7197232fc09781f9023255d4a9e513b871e3da2666cccd198e32e43c88ccea25f33345af8cc7225b1ddc88e50d982264362891c65d256144863d2803b0b2e0914110824b065e0aec15e9122a23b07e47e350ff8ef6153284dc77b0a893e7e6be909a9b17362c7cf50d983da50c40a75037a166099c84f4ffb848a08841a8824a9fbf13ac9e74fc7a8f2549201dc56b00753ede07581e89e9b1e84ab24e3d9dba51a4097811918d52f9633c833b0d452bbe3bd8f4d0a9917363bf8fde87fb16bc206415582f205c4254403b82aa00ec1fe85cc958b1ddc0a993350d3d234e99088c88b9b15942b190451e4a17323cfc1ed02262de22e6c5d721b209121fec155007615942b183fd15de234c13f82670c36175c2c08ac50476088414e91f1240a38f4413878f0f3e1732562c2910e9e10745624aef82aa00ec1fe85650ac6234c30d827f04ce175c217841d05621d3c3ae8ac504760a74367913b23e12b1602285651f5a2b143e194f3280d234e2eb85670ac6092c122834515de08e414e82a104f609fc13391f7079e35c47db88d321612bbe3b287630e9e005400f806900da02eca0382012685234e17491ec87fb15a41fe81550106234c57787a5052200ec133827f04f6175c2b2875717ca3eb43e1841d08d211542858ac51a7e3bd466182b916222c2c58c81ff1d31330e5798cc716be330c66781f51d313bd63ab874f1cc30e943974ac5a376481471e91fd00be2b144124be58bae160411d829d23e2481471e88270f1e173419f869322590ff63d2803b04fe099c0aa85d7048a0a7413d91f70442092c2b383fd0b4651b45f24aef8076055473085690106234c15e82bb150e09fc13d87570e9e11a422a8af10a1607e45778e9915ee1cbc9ba8d710232144488e4e9186662b4a730c7a504ce09fc2eb8245053a48147f68623006a0a7490280ad0b0238f476191ff0832) (ReplayFast.packedGroup 6 0x23cc19d88e2ab9729cc15e8918ab8f571c4ee93d3128d571e15e88f327a6238aae0c20f041a0a8c0e995c72b924d9c19795c0ab93572448982b91421572615d82bd11f5571e53882bd122d5706ae089db27a62512ae0c2bd11e24f4c47054e38eba51ec3c893a529c6284c15c8914a9c70aec15e88fe92fb0d4c9b348bf91d60af44c94791841e083410894e28b6322fc01d85b10e9e1d74771936703a21e444be9573065657049d293cf09da0fa49e484348f233d1c3c8833b2b8b298c59f48bf80760d4cae084ed0c2e18647718fe11e8e19b432e91a904f609fc13392b525e6480430583a3117d1e4601d8fe11e8e1e445318945128e4e923c8c7771dc607e4097879128261c2c9c695c389562e7a4bec97d12fe4e92ae0c75d028257046e783eb274a0834108832cab83185c30c875d07de52249d2820d06591c2e61e82bd157d0c260fc87710a3a500c43988a910ea1fdc1cd81190cbe1c2c13f83089fc33f8461255bf9096207aadec0fd2ad156de0fe854cab6b05743cc4c83825e19e464153ed8efe0cf49f655ab86520c9c09e8234ab5305d413055a58ee2561a9f0c771022614847eb4f6183f22d5c9f08f60a7db0e449f6559b8cfa20da7b0c7771ec156560e783daa6df148c9b7558d883213a29c9c15b070a4e4aac3c1f902321474adb557f8bd6182aab9c20d04220c9aaa8c5f5108133a61ce8ce8aa8f106499d4fd783da500c43a88730f7a1f1c7eb814e99d3148432b8ce9280554fe0fc81130322070456245b18b62176a9f6c1f90226504c28f93df03824fb2a9bc42f049554b62b785730c35549e33e8874aa3f20dc23e551d8eda195434f4313916a22bc42587fd08fa20dc18954c38282530c6e7467d916219f43289516aa37046432e8c82a987193419654bf869209027cdc12f03f20ccc7cd54a984420d2412454a387de0fac270548b883e0912a44c21107de19342bf547b868a530c110887a9ec3447408394a91ec12cb632e8b2ca8a70ce47b0467d8cfa04dc3ab875d10be2004a29547985da4582a09c1f9022a504c9ef546d82621fe4a8b84b7282151a60fc8b5710ea217c3de867702621344a89814f080600cc03e545d827e139aa29c4cf274211fc161864e8e6f190433646a5a71a0492350c6a50e6e1a82a1cc0cf03d14eae32b8777275550ae296850aa7df046c26253dd8cba195c61453ab8a8a33a643a8873116222a434f873d2755151e6748546a6ff0e94395534989ce4d2427051ad8146098280dd01b23594dbe38387cd8f9a0642986d4a32a95411632b93dca063044c5cc501b84ce09fc8ff4fed84ce3fb27f4d045206139b60fc8e6d0caa1cf43fd4f4195020ab45434195822a065276ec16f0a5e142a298c531288d320eacd869e98d30d8c12f4b8d865e0d1434f86791505171e08985c696a70d043bb8b5296f31ebc4084b578eee1532562d4130a8d299e0a0832c8b8f0e745bc459ba9461c2a04bc7770cae2b1201dc09714ce171c01d85970b3a321c59f8f41261a2e2c2cd8b510cf22a4c5c281fd0c122e347368b7295a304dc2674a67857a0ac401d859d0b2e171c5338f41012e2a54540930d150619e4544853f0bfe1d3c5488c6906f62d5c3ba874f0c1a195c4168a7d16c22b445424c699522501c53e882d16af182454b482d873220b2562c5211ca20e74a964a9d9f5a5192533c09714c70af453f482d8cae3a1a3f8c65d0232036a3f7c11302322f4a06dd09f04fa406a04bc5c70076165c2ce80db012e2aa47a087ef0b364dfc63047ef9c7a2b3466682c186664f4a104c679076e1d3c3068b61271a329468882c50dae1db45ab8e1c812f036c54e8209190a00ec2ce85970b8e30d47a08d0f0cf20ccc09783b71622338c5338a630c1a182404b8d1084132a7406d85c70076165c2ce874f0eba082436486c709d63d041978c8303f2309408c94110ee2182461e42098076171c06d8a9d05220f0c3a7859b04120b04058d407271a08041bd80b085832c5c5f18113073241743048d14841307e41e1859f0b2e16742c0877718d20b0456d87ef0fe204bc33c9321105a182458c86571cda1a7c56283f3115e4b4c3fe82092a4931a62ff8bb1280e2d849c6837b0eee07e49e9854d18d2322ca1c887297631ddc9e98bb116a70e6476e4ae7839e08049b74a9d807616742cb85c71fd23d0406d85ff0e9e4fbc1ed837b153a0af457d8b1315b214fc3ba867915ce2b8e3a7860d16c24e345718b150dae554c32b8b5295cf2a7401d859d0b2e171c7f48f41057a2c4c06d8ad90e9e4fbc9b3832f154607b4a154ad18dae554c5a94a9d8e9e00ec2ff85c701b616742cb8fe91e824fbc15e81f907b60dec9b3832f153a2b445b0938d15ce2c6c36b941d0a3a2c0a568c0db007616742cb85c71fd23d043a785ff27de0af49b3832f03f24f8a54ec1f90ef61d3c30693d3153a15345b0938d10e62b4456f94399152195c36b87049dbb07e42a688730f8e044ca088edd038203640c653ef807616742cb85c71fd23d0406d81eb04024fbc15e938716262b64a15c12f15460e6408985ff029e1eec3048b14a7df171c10081eb007616742cb8fe91e82036c2ff82bd270e4f8e3bd860d153a2a9c9f18adc95ab4fbca014a9d8ef64f4c54e8ad50a9a2bbc089839910e221cca088edd108a1f1c0e381c1026211f40c680310df1)) (q (ReplayFast.packedGroup 6 0x2a0e2fa826094c70b149d048fd814e07a247cd3bb0471235697982f7234d21ee08d8b268ff708e412147b983b60de2062c6d707161fea058c0c501620abc1588a92816302c40628a81057a2d22350cf41055e0ae45a24307ab6a1ee2062c0b1018a1e9206dc5871ea9031606280b118c21a8406d82af018a02c49b1938d154a0d041838b008d431a8406280b126c51a8635080db018a02c43bb8539055e0ee43a7860d154a2c64554834104022d849b38ae5068a1b5c87e8f5d15b51a8635080da909314540ae88d48d430d0415783070eee07e46748b0481b703140588c5d01b64e3405886a1018a2eaa350c0b1018a1a82423d08704da4272350cb531595036e1a080da8cb714848b28e8281b7031405880db18ba318c62b88491885036e058874f01b6196c350834526ce0f5c100837b175a39b45d446a1971e501c1bd86a117dd196e5d3820117d60d149b340db816205ec42381150cd60494058865d0cb640dca8080da908f07b462a8c5b0eee33a2183c777060d031605880c48ff317d412f46a197d639b45f940c5959a33341a082bd05621e94062938d15361dd4563830783f2147c0b3811527be504c140887303821f1c0c740c585620af456787a50e9e1834062832f060e4d9c1008a9a818b0ac415e8acf03f21dd406290fe895704c433b82098682546a058c4ab041202c433eccc705722c42255c2bd057608240588af0841308240588b85041202c415e8a90841302c41048d0f057a08240588b12841302c4255867d19c614fc1048c8528f630d2104c74f04024d9c197812f041119f625580b10cfa51ec3fc86a0905b09fc13e90188ff30d0430b861900761d5c3a78a6917ba29946718b11190a4e9408983990a7e04bc0698ca507460f6c0e790992912190c396872b19f2049423691228d4312ac01d957f0fde157c32d467d895602c461a465b824a19ac312d09f0b6309fc892450d822604645d744ab895651ec15e80b10a1a1d3ca03837b271a1dd457d8ad9162a14fc33c860315c51436255947b270e02c43ba82bd15b22a8c0f6812f0cf2546c57f44ab8162514223ec29d10f510f6a909062861309fc13390b0860f180c3bd839f1ca23a1c43b869b0c49059ea0981c102cd031643988a910ea22c41cd80c48377147459b4167822a4fc2062c603208902c63a780b1018a059ca758c3b26ce0f5ca3d820117c62c5c0598b8b191204bc1bd81fd29d614e49c381130b8e034c68a83a31955059e06280b10b621d5c3a7860d0eee0c1c0b38a9316a22dac15c867916be4d9c1eb81cf04020dec59480b32b6e2c345b28875086e2e0442f850d08fe126c5688b7c82cf0c1c06285b1037647b419d816715e60cec0fc877706260e3c40d882283770c1c3bb80c5016216c43a79367040206ec56d8aa5067604bca098b0083774e1c1848f6103750c267eb8c1a860f031405885b1060e2a4c15c8b3f28f62d7a183c1f9060e3b8c110834108790c1e3a7936728f62b9a062c0b10e9e0af406291991e8e4d9ca3d8201154e2a5456e812f0ef64074a098b02818b0af415d80b10e9e0314543936707ae080453e837b105a2a5c1d18a8502b6429454540c5818a0af415d80b1060e3b8c569833b1ec10c1e06293870d42031615e82bb018a298ca3d8a86818b16c4306875d018a3b8c1108341060d0316a3d8341095502c62d885390eae1d3c19787f9018a0c24a758b1719122e2c09780b117c60e6408980d320ba32ac68a83a307b6073c84c86430e5a143ca0640b1878602c2184c7f906120d420b3c7770522183415c81fd225e2d5c43a959b02cd0c263bb80c50ff20cbc1848a9315b607e433c812f197d0c4e097867927350c2606287f9065e0c245a886790eee56dc43a88b10d3e19745b94309865e4f4c0ddcbb1271a322c1848c7a818b1fe419782bd018a2a5456e812f03f24e7a062c77b057a0aec3fc832f0b620a4430681bb150e2b4c47c8ae911fa07e4097810716ae3f1ca08805710ea21c401988010cfa211403e8e1d106e11f43ce80ed018906ee3bd82bd0ff2196c19785b10d422a0c33c83b715120cbc29c87570e9e18340dd8a8d0cfa211c43a88830a9a15140de81eb03e6143c23d83db14fa10dc27a938d032e2a3a0ddca830cf22a2419782910c1a131c0dd8b8d0cba2a2a0ddc8b510f215340de81bb06251a860fc82bd16ae4f4c43a8ad71162197418486a115be18849c693e28ff3196ca3d91ab0eba196c2d8947b04420cbc30683070b9a10f63bb875d03f210f4579838f1046206c3fb87f9160e19dc0988cbfaa362c023fcc14116020cb432e81191df110f60fc87770c1a1d7415c816707fe2d5c43a88b1298632fca368cb8860f1ddc31882bb057a2a1c47c8ae911fa07e45ab887510e2217c3fb88b1108a0c1c576867702621fe4a34946d08790c1e0a08aeb065a197408c82c3060a09ec1834fd78eee0a4430695b71fae549c5ff4fd78eee56dc0618bff10e24474422951e8cb70cbc2558b3f065e12ac7f08f470eee3b8c18481190e164e345cf83990a3e3f5a255ca6309563f8221ec4d12a2e544ca0880ef0f3a1004201865b0066213c06287d70f12125c21e847a89573d1c0fc8b5710e61f1c77183090e164e3425583990a3e54faa71c9330676272a2d8c5b100761d3ca7195c1274a572cae395cd057a277419d8946ab9b) (q (ReplayFast.packedGroup 6 0x15faabcc03d29d620ec1fb553f9b1a34ac2108d98aa4f14fc29d80990bce111aa70d4fb29c2540a001c8350f1620fc412844100060fdaa75c53f0a7653aaa8fc4b92a0714ec29c86fb0a4953ee29f853b0bbe10faa7cc53f0a7a55e2a75c08f0881508ea1194e38a7614f40778492a9c320c443454d781fe00baa6ac78b2ac5531e02c8406a9331e0c1eb44458bbe111294dc60f0a3e4a6a268d0ff2932134297dc3bf0d0a1da21e5c2b907952c2e585827d04ce411a868d2fb04714246848830105d64342a61c68b09cd45761b594e0a1234244176915ca913191c16954738ace1a42a36d46d1496197453d546d8cbe195c5235469854a1ccc06682368c8b19243228768a8bb1a1c3b4864909d146262579188a33f12cc8cf5459a64a5592a28c63f0c7a1da2a27c6bb272d51360f7839f0166064aa21c6e506f150fe36a85170e050f2e0fd8397079550d60f794c6a86307ec15c942786fe0f2a780d4d70a893bf67808efd03d1509640f88792b6d5036340867f0afd502e0fd943f01c9358e15f8d62a7c3173c9f053f18dc61b7c3aa84eb1a6219949a4840f26d54f8e3bd95b6a7c3174c9b553dd8f021ca23a1c7752b6e21d443b88b1113e1a743a1862ca6bb0d0c9ae53d58cc634c29a0d34124dd2eb634184e696d72eb45b553a38b761da258cc5650ae62c629cdd3dd27354bbe25684b925dd2c663708b18a73f5534017940100ca0aa29cdcc270cbe30fa9bac20d05554d8e0fd88a4a6970fb41f48474a68f0ba4874534583f60f2a763c59d1d8e182a994c64109454c6699482b926314ca69948aeaa61f0e3c987532985762c0298cd3751971407680e923ea0fb41f49209265097e431298bc4bb24794c362b1856d0c154bfe9209255096a431297bc5ed0c150a5e156837f049e1df430892f7052e06f40e19502a5ef1f9c9b9880b102e0d840dc944287c70f8c02d43c78efa513c1e352d18b2e15b42f693810bb53d3602c86210b063d3294dc77b03e64ca20c5c187031642e25dfc51f0a222efa618cc311872146c5ce4b9b8a3e2e6a8f2d05704e24792750c58d1d411f660ff87d89ce70ac473948d18a22234289bcfe9226d3c962fa8f24a16316548584f5d8bfe3d72589c775162546ee19d91baa5271a3ca614ee98bea3ba2298c6e30a61127e09d849e9ca71bac72951ff874a53ea264c53f099147b659393a2954f2c9c553406780ce53525a9c27716a544de98b912f263209c482c5041a0820a2c13c9136a08341041399026a24b294452d8481148109de13b9125204a09cc81f5125851644928f3ccb7177a145465a4feda29e497c18090c290d70fe4292882990d620a2674cfed19d24f5283ed07d219612e485d507d897a12ec9234fb79f6e41f2640c12f026232028d9c77b284e18aa8cccdcf09d93c962dc8f24a2cb07fca1a512fa62e09cc98c512584f20a3489a4fb79f6e44e413c902aa0fb47fc83e8271234d2b160fc8ac4914b510c4528d0ea00f12e42569006a2474084844818722a12e6e2888b9aa23b16448d950e1a1be43a425990e0a1fb11bc39450b18b1a161c8d8458f8b12163c2ca92d0a14b16e411a509ba696164c2ca92469fb33f6425f84b525353f6694b84b725253f3e84d8fcf1fa212cc7ec509ba13612fc25a9006a137400c25b8ffea0c756bc6d6505d84e642a2822d1e104e6497280ed25f097e430a80cc825106211127f6d3d5096e12fc91e4feb9076110a7ebcff71fba09cc7f54fb784e65132541c29d15053e6e84b814922dd0206450803701011e36077878c9ec3016402b91c2971f19345c74f5d8b1a4b52743cacb1d0d3d068a991e504e6499a77cd1dd04e6451a772d14904e6477a565d2f723ce09bc8aa47cd8f9a2b2a743d1db246a09cc8a2454783e6151a641c33b19053a0e3bd81f90cf52b2e5748aca96a741c48fb82712309252e5a9894a9cbb443425990fa81b7016406d4d638efa0f325a9cb530686538a687c77d0c5533a69a290c0999b426ca128628997f488c92d869b24bd32ae08a8d62995307fc652c77f0a9a4d7ca7e4b45a7ca56a484c4b2787d60fa421a47cd95d207dc0f88b268e131b5c0ad87cd0e11204e728881328e5252e5a2894a9917167468e4c898eee5162642c7771dca22aa631ce1d03820d7a60dc6550a3a53625f9d3331b9d087602f821c97df0d049f04803870a0e1c5e247e98fd2200a5f1c39d19512ee6125831b04892ec615b8c54975b566465c82b318ad2eae0ff854c91f311a439747658eca1d8c47c940b047119d63bb86749753068c1014b8f821212a21fec05f07f92bd657a958106860cec5694af5a9f22bd25c6c6570cba2c125c2c77b1f352e06092911896fb17ac30d46758cee19d25b5cac715d60ad45804b57a6ce0744195454782b6151a5a9d4e3067224aa5a2ca17066e2782590c52126192c663368728962f190c16a4b138eee1de46634b0796a20ce45af4af3a862397247cc06d11f12ba60ff81f303f22c82573c5f504c92b8e28c8cc0859f4c041224227844e0b3a56fd4a328b92b7697f8a17068224ca56cc37d07220e4c5dc4acb96ba07b45e04aa7a74616dc21a4aa581fa4be254dc58d1ea923e63b287570ec61d3c47c409d813a026c0f44a97809602ea54ac991057a23a2546c7650ec60a7414f8fb695131d943b187f9235a4d1a542cfed1fcd) (ReplayFast.packedGroup 6 0x15a4876866d0e6211acaf050eda99e28dc2bc802d003a43b44e782d523fe27bc162893b024e0ccc0d88201140e28f41be88232a1b20649ac50ed8af200b4a8682d70dca00b400e812721d95786016801d024e06d2a86c02d003a049c0d881d11b0e0d244c450ed8d0a1e040da802d0e5a1cbc4c4834921da06c40e8832b1b0e0884ac195012a1943b60ec816d2b06361a875d0eb21e213c487655dfab064ccc082812aabbb0d1c342832903a20f72a8bc15b03e61ddc49f887510e221cc45888090f8e4d640c882df05da545aaedc64909454af632b8b0aa2d30e0460d4c31a1e6461418092bc97372e6c17e8bf297372e6c84f82e721152e6e17282ff22d11c765cd8c308e271c743898768abb31674acb55d783f207fc5af55d583e6145456a55d38a4207cca0e509194ce0d32713d0911c4d2fd619e8bf4ab5b0fac20795ad1f4157462f585ed0ed15466097833b2a3150e604e943897df0e745f7459b8cbe166aae7c1191fc1390e2ce8e42ab8f446484b82eb21a9567617b82ef2569565e9d2857f0be21cca2cdc51d0b352ca63f7811b1651562e3c086cea0d745fc13e906aaab345741e88768a9af1a4c1a9549394ce5216084933aa743462c8ce84b5212d4a2e09d8fa0a4f7190425450b18eba1d3c367458f8b1e42c48c88583231d433e33186650afd418e70487c29f4f1e147ec4b5196a20ccc1988b5e992b0e7464a4b5196a20cf463645bb8b761a0c2084fa18d0613927cbc03b2afd3c6e2f88f1a9f0b01041fb4f738b0e16b47354b598c4e2d6278dc0f104be028c1544ed5a6664cfa756c5f11a7d22b61bd88ad04f63c52456c8ad22aa0a1c82c4a678d1e299a738d21b05d2432a2d8ce7105d216c48654e71a43609fc94545a98b52392a713ce7123253786935905b04f247a2406c387058a2d2c40693a09b6300c47564d9785d60bf418090ce97e72fcc17482fb24f52fce87a82e321b51d6e5f9933e83ab15942b9866e80e31d6c6cb81d508ca01c23adc75b1f420a2c713475b9c4e1d6c78d83bd07765564a428fa68eb71d6c6d88de105ca34a476a4e7995b2200c5d9475b9b621d6c6f04db19c4e0ef41df94dd05c63b523adc2ff1f4d07561f8875b03aa365c6d88d5e83ab07547d08df91cf209c4713475b9c4e1d6c76a82e31e35390e320866e9b630ef41dd8e428eb70ef41df8d291f4e0c04a6e8de083ab0ef41df94931f4e07546da8ed483ab389c0ea82731cf107560ea8f1b05c6389a0eac3c1077a562ca498fa70bfe0fc472481d51b621c9423a41d5a9263e9c1e083bd2b1639243ad81d503ba06bc392959c9b630ef41dd83ac8eb73dcca498fa70eb607746d8850b1f2e555c7c284f1095a418aa49ce27290b0ef41df830105d63784a6e8ed4a8c30f8ca2853918a8652129bac12520f93d3615f88a49d030504347933f065a08841aa4b8b81f6049a0decaf31715039e02394d681c303840de80e696330edc09787ce9273030caa7488786aa0caa313c62716e51cf639e835e8c4f2a2c3138b230166221c5a38b711cb635245bb8f4d1d01221e54586271646221c5bb8e5b16e1221e5b88b1916ea1e143138b23077624e449d93750a1e14545b785410dc6221c39486650cc64e943b48683281a112489048878c4e2c8c54582bd016617fc44353759516189c591934d873250ea58cd34d16322cda9a6ca8b16e6189c5918b711cb62ddc0598b471e9a3524740cb550a1e14541d18e8116dd2c669a685ff15162dcc3138b2316e2396c5bb8783057a1a4ca3d8b4f073250ec287851516322dbc371872f299a0e8c5aa826319460b148eb827322814d365458b730c4e2c8c5b882bd0166221a8fdc2af0182038a88ec6e5272143861769156a0ef4c349dc506d9b66121c71f46278402189c5ba953b166d2e1e2b1856f0cdd23161cd941a910f524c5b146278d264e345bb866b0cae0e6c3138b4f20822d541d08b73170e48da313d06d271a2ddc1cd86570d2619ac3b6820107aa0e845b88b5516e614e41da86d70c061c1446288a9113e2cdca3d8b470c220ac444386270d2e48aa836c345166d41061c387fc9fd71e14ae348fd84ba028c47e4fd9868e1a143674fb1856e18443bd8fc927c53d3e3bd8ecf27c53d360f794609e933f648704f0d971e373a74ac4812a6939c6848927d05d24402718c5872239176e2b685650bb5384610793749b0f1a141944d65a08247ec8c8827120ed01c674a80711e92359472482851b0d35960388f491d2a09b473840719d2a01c46fc82691ce101c67868e111aca3d3c03883bd077e5374acb476781f61d9a0c5c1f703f62a420c4c18b202606248264091812238c2756c0d91e990246048846b1d59367e7f58d6a812302446cf4ead9f6209fc7564c638e421c8c836459b8ee2166a457c633092d1ff636b82c5066a1ff433c88af26991ff63fe880918c5573629081f329b138de9f1935f1ac522e62888e37292e22e29d7c51711711ede8ff816d275e1edc0d854b38a3252caae5c1d126cd219634184e090bb219442e4307860e053aadac3c10c321da20bbc1772b69571e1a38d2c9bf718fc3208dfaab8305e4a2b84a70dde0dd2ac0c3ed0b3a5602adac173005d515e0bc9456ab5314b428246e78dce1bac2bf559b89d63392265c01709953a6e74d8e96800714fc29d8002ab3312e47cc55818bde)))) (q (q (ReplayFast.packedGroup 6 0x15f4255892292830c7411b4923925651ec491489b83fa46ca255c4ab113651ec9c6895091374e344ab44ab91ce15e42b4889b0d2619a44a08657095651ec4ab839b132a48dc15e89dc932b00a42ba81ad0742552a255c97f0eda07d41f583ef1b9e262c25589889137265444d8998932b51ec4ab89e1117f0804a9d489b8a1e26544c3895112fe3fac1cd83a1117e264c4c0876f0c1e226ca954193821e15f46a3819292832794a3d89988fa304bc1db87d11ff1204e4a09457125d064e47380b302f600a400e80bb03de143c2b485750c165654a3d8193057a41643018a2f0186038c3d688770a9629ba0c9c0b307da0fbc5158a7713ba0e7c0c98a5b28ae27ec53486d729de574c136881283270edc061853f03de05740c987c50f3204bc4a3559591ce05ec014801d017615a42ba860b0166264c15e90590c0626626a3c17b021e15f4014801d017656544c788e702f600a400e80bb2b2a143c1cc8d46ab2b15e401680290aea51ec16a8fc72a97098c23391369a8f50ec4c9496187d60fbc097813111ef27646e78a4e9137226c6a348e7922224544b088e703e6143c3bd940310e61f1caca88f707320fbc1f69457121a05740f9850f2a9556560f9850f02b60e24aa5c191120e0454471552b8c06552aa67c8f31b9e24224b0c9030a7e0fb41f7896111e60edca6789190eee19e448a860f196221c444086d31c1a243436a85331239533e3c285330ad200a42ba8b61280e182c13181ad226d2586a3d88ea8afb043c2be88eb12c21e1448a953b069607ac0e7820107ae238c48894cf11ce0dec3bd890d02ba14540898ad499634c7c471496192c2241c48c8579005a15a41f4801d07de19b40938cb092c3241c488851f0a22239caf1890c8afb043c2be8960a76b4ed4535877b14e54ed63ba877714d14c6e49a9529128d425682089d89bfb4c6ca4a4d23840254aa2d8c201074e4ed22bec57d271a348caf182010af200b401185690aea0fa42b8801d07da182caca823707ba199c23a85b107aa37f484a45b18ad215d49c6860b2bc615e401683a1034e0b5c2d85595805254e42b48575271a182c2be95e30af200b41f483ed0cde56541d082d70b62069c23a559583b60804016801d2bc115f6aca832f0ca24e3469195e3005a00a42ba83e9003a0fac1f7946d0f0a0d1c5b081270afa098ca9c82a503c21d7427488bf20fa27bc51b89cf149620345195595a71a08049b3878528d9348e100938d2a76348c235946d0af215a49c682012a76199ca3d95e3005a007416a9095824e16c6aca83e907de57ac2d89094abd70af4520559587d20fb41f7907d24a2499492b84f1146d348e9c68d2292c3043c014801d017625828b8c9571b9e25924b0c9611a474d2c2b485750c15318e8d7916305c245c24b0cd23269615e401689610e463e346318950a8cb485493282eb22a1318e05988bf164f416c82482eb204125869a587830bfe348c1ed93c903d62c9c4b0896f12d6570c8064b2781661e0c1ed81d328ca1cb4593905518c609ec8165465805215d43ab86e504c61cca593c78307b6074ca4c802d00460fa42b8801d07d64d9421a86bd164e3f1c6fe82a9024202c40c44b278f060f6c0e99499005a008c01485750ae2007413194650e6637f40588121164d53161f683ef1c2d403630781629a470fa41f68475201a51ec2bc802d0ad215d400e89dd145625bc305853f05aa3f1c1cc8121128e27ec691812f02260ccc069500da8f615e40168569005215d400e934b0c160b540908fc704c60af4691895b12ae0b148eb904904e245027e3c7830746565484c4d238af200b416a80b3164f412481082e92025281650285230a4228f2502c9630a3a25aa4e5d081201a0364932479d8f121e7403f498389d624ce34194a291b70fac1f786790cee272c6e78a0889870a341419494890b046c32f936e821f23fc08782bd1425043e5098a0511fe0a446918a0f0ef607f403a89830c1e236c1ef83e907da3f1c34985d9164e13ac2a6867b161a28244998a0710ea21c443b85ff00ee01e442c88450f5a227c6a194950c5a1004056808f0b06172c2d484751112143c3c4810f090a130a7e3ca17141e1dec0fe860f01860fa41f583ef12664c7c43888770cf621143d6889f1a8618b4a6284ed098e373c41b8fc71395348e5028a1311fe57ac6918a1aabd723fc5098a05141e56a450580c32bd5348e6918a0eabd707f407287ad10ee152caf4c511140d56a61f683ef0dc656a2978c52f2bc54b9e4f486d528ae282a691c0c303fa03943d688770a96348c728850f1416578c4af52cba5ce4b2c25992f0a8bf093ca2f55e382de533a875c96321d628f2a18c2bf1a1d43aeaf590eb02de28dc0b689ef120e07f4a188a07271a292c1c395e2a86343ac48395e702de28dc0b681570efe07f429d89ef076a50c440f95e9039957ae875816d13de28f4af58a07120e1dfc05695e705720dfc75f545fa92a517c5bd55eba1d6241caf38a3d02da27bc1da816f146e055c52081fd015a14ec15e87d32bca189aaf4d5e51275579e0618a1eabcb0fac1f7812f026243b2984d309280d578e1f483ed08ea17fc74c50ed939e373c51950eba1da292c1cd90eb1479578609381b0a1d715e42b490ed0cde292ca678a370a264ae4289802d003a0fb41f791810602049c87550ed8af2) (ReplayFast.packedGroup 6 0x144453985e7137e043c5168919057e50c4a4a828d1cb126fe4df8a7314d63d3c48c49ff94d6291c4b98a5d0a224ed42a2462b857a18aa4b9c9ff25e225ca4ffca6b2b5229ec1f783ed28ae27fc53993b503e60e343018b2099931dc41cb93fd2832332242dc85b1755442e2d88192a2130e1428a9516927f1ddc49f50b3865e526256ec32f0b622b720c7c777127e21cc3e381f30a2a05745b282f1031d3a8e1f583ef0cee3a8a855d08721560bac85951038742286a80cd03d203143e68ec914304e648a27a7c1fd1e9d438e1c9833f104541161f683ef1102554c36a8a12a0872454459492b8af215a42ba857107d60fbc33b8679127a373c4955019a3b2450c138904a9feb1dc4a1283ca91ef0fac1f786770cf223da7e4c53d0a7629327d8c0c3144d204e1f683ef102527361f583ef139a373c5104f0587d60fbca67470387d60fbc098812f0e0522ae3bb83eb07de1a7c4558ea38cf21c0a4d8c3eb07de26746e789b09caf0fac1f786770cf245c26d3c6151b4d39065268dcf13a937f6ae694d9124307e44904db7a71a064a6a4c60f1e99351e1d983b9021e26da509ca5728ae27da507c60f144d282e15f82b71413043c49349e9857e0adc4f449fb8f0a501a4f4c10f136127863088a2a90af0dec483943b14811fce3f9914e90a7406c822914e8fe71fcc821827d23c11fce133827120a511e60ef87688593010c2ca8852842b0b242bc856907d20fac3f9821305c6085417482eb10ae27844fd89e90e4a43e48719103141619a435d911508f255824fdc02d003a390488c49e18fe60ba44f083e907da0fbc87c91092216284c88949e1803a00b40934857805a007450448539b6e02523f9c2c3005a00743f9917f024e36aa3f9c3ef233a18ec164916f041600b400e87f310a646a41768e41212d214e4fd83eb232a0fb48cd83e9231615e42b4857507be27a439290970cd21aec8d285870b56398c41287d70bbe182c8d347f393f6468c4f08a0e859300a42ba83e907da0fbc16d82df05ba45fc84b918b233646744fd80f70c7627a48d189e1012a215c42995af0fe620fc8d39577227253fc131810f06ae0cc4164497f865e0b0c10b830d12fe2f96342832694ab043c4d74a1b82da0dc250bcdfd27c5284e27884ad141d126629e853b0931283e51b94c52bc628145254a0b8af215a433789229413049c8774a07805a007409449fb805a0fa400e83ef27864e8409481ab234527a6016801d1c8127861f683ef233613c48ce465b8ee2196a4d1c78507ad261e2d585a8922b535441248db8a2656e244cc58d11411d0e175925e8bcf183c51644f9930e13e41f583e9086a24542ec93b514d256dc43a88b103fa29cc2e183ef128e2f944ee8dcf14a20d0433a44f987d60fa421a89870bb24ed42e188db09f21d0c08788ef134e179c4db474387d6261c46d92491fea01641f4923f086a17649da85c311321d0c48189111536183c0ff8162913328b4535860f22c91d0e1f5898711b649247fa805907d248fc21a85c3113207ec01b8e370e860d0c2c888f39e0a01fa44cca271ed60d0c4a144f987d6261c46d92491fea01641f4923f086a17649da85c30c2218b444e88b109f224647aa88f30b221a7227cc5c30c2218b444c937307da493c1f792531d4e3a8c7d8938f14d6093c4fb945714ae13e499586730cee528c52748db87d60fa421a85d9276a170c46d82bd056223ba479c6730cee528c48448db87d60fbc08782bf123224440ff90ff10ea22c4a2988f31b9e242446d88e2930f0fac1f484350b86263c4758993130e1dec0fe90ff1f62183c43b897b113e043c15f862c92bf1d543a586ca8bcf4f8c3078fc8843b16bc10e40998132179c80c492387d20fbc47fd3fb259a446425a92ea91cf1d5439548db868619d2381c9e51b9e29522bec0ad0a9717fc8974193941e064c50d857d298a282c2a580ad021e4bf450989a311fe0304014857503fa352407185150f52257c9b9938f04c2093c381457d8a9602b450988ff021e268c2878d49141d152e507854b0af91c0e9d889e88afb284c0c98a1b298a4d2c50585ff2bd215f22a5c8ff03fa284c3bd810f1346143c767854a8327064c3018a128327064c50344ab913622120c9ca0f0326257c46d95e31416144c3b884ab0a8a21cc454870291b7283c3b884ab0a1e281c46d87038cbe1c0a46dc50f141e1dc4463889b90f215122bec10f1346184447f92fd1135064e0c98a0e89570fb41f786d725cd064e2558193142e1db446d810f13460ee41f683ef0a7207cc290940310e221e4442955325cd12ae08789a30c22284a0c9ca0f03e61dc41f683ef140e064ca2b89e902b60e3436b84848327281c5078a0b0326260c50441938a4207cc3b88e57292e500a087c10f0afa064c25588e7124526561d0930891cf14cc2b4820111ce15e42ba860b0a5e27ec33782bd0a1e0fa41f7899513c2292c0d48ce893f729dc4c98a6914b629041cd953b03fa1b5460d8a7293c3080428783e907de0af44ca8999149654ec4568ce928da06ac91b4995857a180c1cd941b293628f24b7cd9717e5248e4a888e712de248c197834b12e6248433c877503ea04bca8d8962924725bc2bc830b005a0b540148575003a25ac3bd892312ee3f1ca4c872704c602ec89b492392d6248409783332b0e258a255c193021e)) (q (ReplayFast.packedGroup 6 0x196443a885f0cee133c09a84cd116200b41f4801d07de1a8c2d5807b02464fea03dc3df07de10bc503910d1fa211a403d8e4b202e20943eb80b311b1110e01b88f28803131c1f483ef09da4b020c7c87110c621d442f85e70cee133c0e084ff0db213f42f284cd10ee1eb445883e907de241c4b1818f2586215c2338a1f2546130c963418f91ba179c3bb867707be16441f9882510621f5c2d584010d46110c047818e876b21c4431887510be179c33b84cf038213fc36c84fd0bca1ddc26688b107be1a742d583b511ba11dc2c3854488ef15e42b483e907de19b496443b58bce19dc43a88b10eee217c266869d0b5621c443184cf038213fc36c84fd0bca21641ef84c5098201042c383f7104a1f5c08d88d8860f04541834381870229bc30a86970bce19543b683810c3a14fc2bc85690cce09341f583ed07de27dc6a388f728ae295c28b943f102a22f48228477076a119c972461587021a5c12683ed07de185428b8a128c2b1bdc34b85e70caa1db41c0861d0a7e09341f683ef13ee351c47b945714ae1b5438388c3117a22c4822951d0c2a26dc19f810e8def1a5c2f386550702187429f85790ad2199c37b87cf10ba351c4ec881114d121761f583ef2331205696d846725b90e062f38697102a14741c0887d104221d4458946d049a15e401683ed07de438c0c9885d05aa21844e3945713aa55244ca895690c319e419a951c90bb0fac1f78dcf0d2e15e42b48667005a0074276812712452056a368697049a179c1f683ef1406515c5308511070221d445888ab0682253a30ec6970bce187432a8a2e8f9f0a248d4461d8d2e09342f383ed07de28bc4f68a270eda515c29c851d0702288c43a887110e621e436a885f1162218c454943f0c3a273433b8481099e0704a10461d8eda0edc33c869d110a18745154697943e12ac52583ef07da09344f79457146e1b5429d85e70eda218451e8513070221c443e8821110218544d790e3021d15163eb95a689570ecc1dc8a54876b0fa41f683ef257e4b7c25992e287031ddc2a2435984c24ec219cc3eb07de27c46e789c685b34a9425992ac84cb1d54396424d93761b5c44885e7049a25ac4b18a050caa0e1c6fe424d93760ce4af1824d147a295c28b8814849b0ce4af189bb0bce099451b8513049a41044e74265abc6179c4dd876d0dae15e42b486970cce0d5c01680290aea195428e885d049a043c16c8265250e480c1ac8f008673143c2f389bb0eda1b5c1da852f049a0e044308a3d139e14e419c43818a1e14bc1c0824d0bce26ec3b683b507d60fbc40a853910ba043c25586730cf227fc274899d02ca04b449581f9280621c43cc89dd01821f3a255c50f110614e43b686d70955220e42e810f145a27844d3485d8dae07fc8b448159376179c1269094902323dc3b68a0f110622c4a8e833b12850e0612689bb0bce0e044088a4f11ee295c4ec89e910ba4eba408c9bb0bce09341c088d12082274a1c0cfc90bce26ec3b686d7076a218451e89cf0673287c44d881f110a18544d7810f07020ce2126c5e713761db436b83b507d60fbc6e78fc9102a218451e8a3702ca287c44d8811103e221430a89af021e0e044118361065e26241269440902b0fac1f78dcf1f92179c4dd876d0dae15e42b486970cce0ed41f686551442293c47b8a57275e120440a92e125ae221423b8a26944326ec2f3865507d60fbc6e7830b0eda1b5c4688a4d02ca0e2c60d870703fe22f4087880928de26c2468c9bb0bce0e1c46886d7183607f448649bb8d2e29bc34b889112ee26ec2f38ea314960ed429c8777146629842888a2110e22204517860f14ed28ce34b889125e225da19cc339104528862a481f9129d26ee1f683ef0da61b747068a6091231a5c2f389bb14962884537877703e62242510c51f14dd26ee0bd8a05137624ec4dd8861071a179c3b686d702b60ed40f695e5144226bc50f853f1b4d28862f3810f06863df451e49bb87d20e342f386550af215a434b866707de00b40bd801d02464ac41ab83ae8d2f56a434b490389b21a42430c5e707d60fbc48146978bce0fac1f793b50d2e29045348a5b11a214445288dcf13ba2184510810f137618545154a2186720dfc7be486187d60fbc4688a511b9e277433c86dd0a721444255c3b509551a5e9da8697146e295c430896703e6147c448d3df10e61f1c9c948619b6e218415f890c90c32eac43e882103fe509a34bd3b5076a179c1f583ef0a761b740b2869711ee28f4507888510c222444ec8dcf149e1204a9a8942912314ec9da8a0f0bce23dc44889111f62250c0fa8b1893d312045684697a76a1a5c3e749038cee19e487647cf8dba14ec1da85e7120e234478286790f9e22044388cb08f9f183c481469782ca1b7429d83b50bce07f49f188710d2e19dc69287ce8d2f4f8c438853b0bce0fac1f786971466373c4e786790f9f22043078a1e8d2f4f8c438853b0a221f3c4f486970cf222043078a208d2f4f8c43881fd14ba22047e686971c6e3d3c08789b08f9f4f8c43e887103fa0fac1f78a4714ba220433984e9025a1f3c06189cc94bb183c4e64a47a7c621c40fe86791102183c30889a7021e0ce471b4a2d8c1e18544dd49ff87d60fbc33b86791c8126fe83a9079096642024b9c2b92929246699287dc8bcf27fc43b889f0f5a29ac523897314ba) (q (ReplayFast.packedGroup 6 0x147c4da43118f8a20243e488010252267c0ad817b0056006c492812106b20cbc1a3899b025e0b1439e8310876b0d2c4bc4359842208345f2899b06660b1408990cc82530844107910312a615ec2b5812927ca0dc44e081cf03b6077c1ce8359076a19bc1efc21117e6461a1dac3bb00364cb21acc953073a0844015801b124a04840898d97211d04a61d189c10422083c88189530af600ac2b5801b135619bc094811b0cbe40dc738909e804705e4011428f82ca1b741b0828f0fc6203a126c37506e217e442042158d521ad43b441938b5a16242e541898b2a161c8a941858eba1d3c36341538d021702091c04101de40141fc410fa60a48da03dc5190a46147c686405183120612014c1f303e207bc57840238422083c3778378803b0d64011807b021e00743bd8029025e04c44d88f4f1e0900a601181f921fe00a4a0881190046241c76789ae803b01ec0878051004626dc158801c80f7008c014877d22760e3c0fb89610c72046451e4051804600a403d805111c6250c89d8f4f141101ee01182b1057a0aec08788ee80a313e403a80511266008c03d81c702622584484877b27cd01ee011802900f64814488407b804600a40fa81530f7e1ef43d6887501ca43fc7d8402d885e092200ec01d005a049c014805107d20fbc4a18a3d19d2046435e90b6804701444c985d900f6008c2b88a4114d2251c091810f032608e41a58242824701ec4ee824d14a204dc014812280f701ec02883eb068e064c1f78dcf0052251c5288a69148204c4091c1190efe5512064c77f10b501ee4a383eb07de373c528813100f607dc0148a690efe3e3c520407b80a2064c3c2810f00f64ffcae5812280f701ec2ec805080f7092c02881930f0a08543428579005a10cc36480c90af215a403d866e842b00a40288693042a49bc2bc802d05ae0fac1f78dcf00524a641f6945722490e0628f9392805300a41acc94311c607f44a3877b27c6282c43b87ad113e3d3c493810f126a4c6c652828d29290c1e15d837f194909364c180508493176412440c985ae5772014c029067a043a014c05100524f242ec832f067a064c21780510f0a008c2b88fd90ff500a6197805109f200a42ec824a8053014427580c9005215d413183ef130223ac4c58989131e093408782b927ee22e47fa8951131a31bc4cc424d930201442bc802d27fe25ec12782af236e25fc16b91d6831f1d5c39640c9867a0cbc02881930f0a03241eb41238d0a0caa064c32f032601443c281230192258c1f783ed28ae0fac0878193065e01ec0288785024603240c78dcf1f920074014802d02420dec0f6811301760c1c0ae824d0e06270c48e83b9018202cc19cc7990f8a0632183c9b3121a0abc0599012849b07b40ae851b1ff21f14af284ab120e579c3cc418f8666273a091c3a11a590326016801d02460cbc03d805103261e141f783ed28ae15e42b483eb0cde03246e786850d9204640c7897712ce259432f84812221063e016801d024615e42b4866f00a2059c2ec899882cf14d446740c9866615e401682d5065e01ec2b4866f003a048c4f289570cbe045486d82dd213d01ee0e0819280a3179c028816700f60d0c183407b87de0fb40b394570192014403d81f90bce1ddc12689631cae063c5968548849b059c0648381074a093429990ea849b059c1c091ff0af200b42b4801d07d60fbc336812705aa466449141678192014403d81f90bce0e0412689ef12b6059cad489f30a22152443a87bd1f2601441c085e7065e0d0c88540c98bce01ec3bb80510702093406489ef27be56a443a89f310be059ca09833b1d2a0ce20b3c051049a04bc098833881930fbc1f694570bce01ec3bb805101920d0c1ac839502cd0d662f38051076601ec3bb8a372bca2124af3890681930e0437283ef07da515c2f3807b0eee014408781930f060e8c1838359095628dcaf289af1092032450f43598bce01ec3bb805107020fac1f793df10ea22c4a0987ed025a01d427c84ed09d219cc34f86510e5a119c39543078702064c1d190b280f701441c085e7147a351c4b095a914ae24440fa8fb1060e0d0403d4307860e043c12689f7070200a42ba835912d50c1e488805103ea25842f388f7147a1de41a1951a80f714ec1834051849a24bc4a1838100f600a42ba93b104c2043c1da88e305722b7402843b5870201ec29983b5049a144440943b582f60e0412689ef074a43aa03dc3812b5201ec0c78a3712c6145451e418f831e144428f8966831f25ac28c8a5680f70e04ad485e700f6063c4a187770a924f7c490418f8bce28dc4b1893f147901ee49d818f00f612041268812831f0ed443a88b10bce250c3bb83810af215a42ba857107d60fbc0c743b5849a24ba03dc24d125e21d445883810bce15e42b485750ae20fac1f7807b12861ddc0c7c93d1256373c0c7869f065e252c0e0c3a32931063e0c7893a80f721c443188751162216442f83812b52179c1ef8677099a01ec51e88df12d6295c46594b30bca1cd436c81c10d3a131426085ab0b0e0104a0241c1947a063e32e85e680f7179c1c095a900f628dc4b3865d070256a451b887510b24fba03dc5e70eee21d442f8677099e07044388863005a00741f784fd09fe179436c83b5031e100425f807b0d3611dc2168129221d11de1f784f908624ba203dc4bf0bce) (ReplayFast.packedGroup 6 0x83c743846b07d507c60f8826904ce0a4a0f8c1f10422083c09493e5020e009c00d80bb11ea11dc157903883e3083c0838027003602ec13b81f112d223944b686110ef64e3c3f2862a83e30e241f54129820e04a4127820f03e20c1cae491da825315ac2bb860b020e0c1c09489e7055a083c74341298422083c1b8816d03e2009c00d812883e307c41838211041e0e5c1cf84cd143625720f8c3070422083c50c81f106fe0e545008a1b12e907c64cb81070af608442b5820f03e2280412791eb226a0b1417589e323f20d5c33441f1820e0c1c50c82ad041e476c186832f060e286408382ad0422083c1b8816d12ea07c41e2881f0046297c29d832513c6055c1838a1912ea07c408383b90056083400d894d024204bc08981cd052a428a186c107060e28641568211041e0c341278a0100460dc4192816d14be055c4f189750a7607c4198830f103e0f12186c30714320844106820f237247ac8f7830d13c60d5c53c834312990c3e08383b904220834107833124da47448f7830f052a0732149c107041a083c8a29135052644aa1abc211041a0d245f2432584220834107837306e21d5493f4307820e08442b58577041e130c19283d9060e276c1ab9103138a182c301838b049e47da1abc3d9060e130c19289550ad6009c2bb820f0036182c05d839f16a50c1e183857b042215ac8ac89a30cd10c1e261834b0ad615ec33482110056083c00d8307173604848818356860f130c1ec834b0ad615ec3348549020e0c1c15b8211041e0f7c88185690cae48da2b4c211297a27f21efc2110056006c09083df0cae365c4b889490226423a183c2110056083c00d8307122e1ff432b88f507be440c09045499226041c0608211041e251453881f5208227e4011910306e229644b681570a76146c1ce87d087b3130c192854913c50c96108820d068a0c9c192874d03a20f622a4c94d0a8a29e419d93d314d915161a589a289ff0804a4644c3820e15ac2bb820f1cd2182c743447792b202cc47a43078422083c1c3839d11ea440c472412981760faa083c107025211dc5068a650422009c106820f0036553415183070eba1d5c0ed879106f2275c4fa84ff098611ac05d83a714da180ca6844ff820e243c15e8a648987041c108820f041a04a415181db2a9a1d5c1bc89f50eba1e444eb84c3058a4122261c1070252243c23b8a0d060e15ac2bb820f226e02cc30584c1874e25a223bc4770252041c512820f2a9a243c3068a6503f60ae449c857d1e9911de083812906f611dc4fa84ff06fe2832083c107130a23a44c88a950c1e07f49f1877b0cf621dc2ff87ad0982130a27fc12906f60c1a262c383073225621abc39b07062802183c20d041e5534151874f291d041e083820d060e3da41978241086239d2183c3570252041c26281ff06f611dc18388f4898b07fc87f88770ef604a415f8e37194a0cbc262889f0f5a083430793710c5a01d4a5344fd90520fca262c37b08ee1312260c0ad2929041e1ab877b025255343ae8791098227240838931025255343ae879113920cbc10683510bb2091403a9334898304a4aa6875d0f22083c10682a303a61d3c9b3953b065e13042a288f08983083c10681290546074caa6953b04221d5c0ed83790eba1e441ab8027003607f4260892d125225241629041129a4e3405d891f057a02cc82444c1841e083409482a303a655343a79367065e54ec26082110eae076c1bc875d0f2207843bd84fd048a01d420e84e709fe4f4ca89813113a113fe99a89de89fb170c20d84e709fa277c4fe8a5321fe201c53144fda7a619d44e844c1841a10bc216824486af04a4106820f2a9a0a8c3ae874f03a61e444ed835714224d9ca9d832f128a4f4c5384357825213f41ab83c3098213fa2a2c8e127a6245a28cc51d1209041e10682411cea01d449881070bb2285227fd54d0eba1e444ed8f69066e251227ec211041a083caa682a30eae1ee44fc44f9a8860ea21e5c7730795133e061940a899b28641c589e6898b0dfc4f544c194220dfc4fc44778422083c1b8837303b61d5c70843e983f63522188c5ff226d04a64dc831107d204a44d08477098a0f1440e889f098217fc4d2860f1a1d131609489a1057223b2260c4c10987083c89b44c1936a04a44d088ed05720fa423b8311078a207c3d780ad292a2692255d0c922aa0ba490c4477825226840fb892488030ba40c643eb841e0fac1f683efa04a09ac89a43ed84ce09f481f43eb841e541a1f4c129071e26821acd2b923020bac93b43118252268419e892482530fb41f4899b124a0fac4de833b06b20c44094899f058a41048dd89c10ffe0e9c3fa8953022635421f6c3e913360d64094899f0422083c162915b23d6099c90543eb87d2266c492833312f223b44dc82bd06960fa44cd8129133e084452143e987d608441068327064a1d34ae543b58ede180c382431186220d66094899f070a0e1c1ac89c086230c444e08657137a0ed418889c10cae26f4094899f042215ac2bb820d17ca266c16289b90c16180c93882f722cd0c461888359a71a254a188c925062226f40bd8129133e0844015801b0682044c090835907d2422c162899b07d70d144bc43e9841e084432890ab05d6099c85a435984224334175908c86230c440898924862326ac094899f02b6249418881ed0322)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc0417a80c303fa321461088110e1254ec65a48498186183c3018f2681ab143c0ef81d70dea06bc05684810a821a6406a88491bbe21646d9885f1bb613c4678885d0de63084430c5d90cd5217eac8845f1b7209cc6f9485d86f6150466a8afd19ee030c1d38cb510b71dfc38448598dea21246ef80d50a1e077c0eb81af0eb21d442a08df710ae376c278846b1be61ca4ad148578dea143c0ef81d708aa06ba424c6f50a861504abe93290169035637a85430a8203546ef93291027204c6f248118a82204240ec6b92781205628781df03ae1bd40d78813097a12ec2328f5090271a646fb84b90852374a408ccfb19ea144c68146f58902069c086881100221bd42118d9a8deb143c37a48118902069c216848b8916366a1e5c3b301860f2c0fd8dca900f1ae477e48038d8a13b2240c1df0a1e075c0d981b1100e120440188110a3a14443a881d70a820e3c1ed8cc49023077c28781d7036606c4403848110061d444088513071e0f6c65e48118a820e6c67b48039e86150478c846508aa11ac7888f171e5612b42788cf70c0633ca240c1df0a1e075c0d985411022120423284551e22200c78b4481900e20441cd84809023201c28781d703be06c47a181b31e32204422a846b08720a2471248118a820e6c68644818a8615046838d0d090233f2407cafd0a3a2c3a403c50f03ae077c0d987590ea211ac397480389e212b467847fd9e2e3b440d382e91bb51fb671084f11c491f9e6e486990d8a37923f2c5430a823d0cabe932920d91bd60eb81df035e1bd408680108fc704c4aa247d183f20d0464244879f2a0c0471240b5890e02d46fb47cf83fe1cd2243c487146905fe02b805902fd1f267548e7b04ce38aa3e2cc390cae30da3dcc5850b1238fa3d8c4a90c821b7c39647ab8c0e182431647a9802e4dea3bcc04529491dce0d186be8ecb2464ab146878d0e04ec271454ba6aa515a2a4c0b329d9146637194ac8803299c1a84381a456450c175920881c707f407142b59fba317c7f7424f83fa1dec3d84023849e15240118f4f020d093e2008549004604a4083890112360ad447d83a70746239447a82b1049e2dec3f587cb0702241215ac4011236240401181070a9204a41bd82b529fa207c40b884b26e6520c5bd84370ef223942a5824f11e910062a48023020e04a41bd876508020ad428c93ea8803041c47d840111ca394443b889f11811d9601181fd0a92041c30182b70c22058a260c37b1951008e08385490c2204a41bd890f056e13040118a0d14da180c9b140238982008c2a48129020e29b44b483a10ec9130601181290982243c2a4810701820adc308812906f6083c50693632a9e17fc0569136880304a408383a10ee5008e4878549004607bc08380c1056e02cc07187a926e64e3c083824f13e9009e86590b505d64222011c5490f72152c0f78107056e008c094837b016647ec3d587c7004e297ca7a8a48804f009c0bd801b017604a41bd8211041e10022a5c17b02520dec0838027041e006c48d83a30176572447d854b1cf91ee62a48023020e18443dc82b7018253223dcc76f02520dec083890b0daa146c301941f11811e463e3944c8ef304a408383a50a6223d43ec890a8a93041c489877912da0abc0838a2914ca04a41bd879114ea1dc43dc8a11074227e436b824f16f61f9c4548549147d1ee65328a290f2229d4094837b27d6147451f479182520dec08383a7074a28444fc94fd049e4c723bcc91314ca28a4094837b0ef21e4453a87b914224fac28f8a3e8f7304a408383a313f202cca2f4791816653ba3bcc913055e041a200d44302ae408420090488ee739cc47a47659ce627d2037c5990cdd01ae037806a8e7b174c2e7857a86eb05e43779543094e0dd239ac2bb11491c2615c8ebe8e0b05a40d745fb815217ec13047038c2e19ea37bd18705da456a373c37903d20a6ca0a46d983fa505a343c4e11c661a1c16a449781de125a351c75d0e9e1b2234ec04d2ab51a5e2db93a2803b0074acb467f803a576233dc01d219d19d600e94d281cf00740734667803a1b9a0bbc01d02ed196e00e939e82d300740b44659803a4f8232ac01d27e118b600e940c8c3b0074a2d4615803a36fa2f3c01d26b5179600e93a48b8f00749c2457f803a4dda0dbc01d036d15f600e936a8273007409c413f803a04fa017c01d005d15ee00e857e8af32b3463045718ae24c422bbd0110602411a2bac29d1fd115c613e827f210915ae87091408ad30ba490b45498cbe1474383447983ba11e2266c1f30cb50e060f98380859312b416444c586f62e6a261c00728c111de0ff8e36861f2a3418742278af6089a1f5c6e328550f7e2ca8e30831707fc0c543d983f6358a1e4c67f27a90dfe04f915c86e30074148810728010d5e1a08f9e866f0e34384432583e62b52189c33506250c3e2fa8a88844f1a24113430d83da171a183c60f15dd0a561db8ede85270df440142778b721d92128c337079107c62c68604825307c4094938d04a1094e0b294f084a3094413b8107041e5724a43425184ee0844107812927ca041c47a82af13f20a544f382931d0e0fac8ed81fb0bfe11c422f825304a235249168d9f245d0ab681c826f204109de0f88129271a09da14ac129271a07c213bc38f0422083c09493e50706279a0f8c1f10422083c09493e5098a) (ReplayFast.packedGroup 6 0x4c048843b0e4a15049cb86b90a6a1a640d682f505be35a470386431b420b4c71d83630c2510ee21d8e3f05f236ca21dc2f505ee37da16dc32f0ebe078c10b832b002602440af836105b60bdc1778ee71e5a537424683631f7a09cc74442db82be0d8400980911c7e381c17980fd29ba383cab48363091a35a46ff82791c75057e197801301221f840af87971c0e0b6c7074439887210ec6e482ef1b9910ee17a82fb1dd510e67058d171b650f1617b8e0686c30b8416e8e3e852b011c090416582ca3cb41718ee6844f17c40f8c7230c15059617582fd1d8904ce2a08543016a3bb42438dde81bb111400788ae813318cc31a80991c4903562ef85e11c4256446ff4099aafa381a009c0dd01aa1f5409980d500260f8c10b875f03c60cac04c8295024a0ccc28686988267004c06e805b018e059409985431de2161c27686931aad037606a801307c6085c3b181e705523aa471587c904fe122ca808fa48027035440e8541026602643a881d7044e4d9c8f380130bb207c2009c01329420352009c22701aa03740f381e303ae077c3318013067e3bf2009c1330132004a113c42d01aa166435d94f7013204942ad8de482cb05941b0805a82cb078c0b281d7044e109c14a80d50b42079c0ef8d4d1bca052477e86bb29ee156a1b0c165044e170c34c844f08ca03547848f891eee3adc6cd429582660264a40428f82262f420f8c133013215040f84227813204920f8cb99184614546104165a7820354215842907c6085c09980990d7a049434c824720622cda099c099026612c40b281f1085204946f241f1826612c404c81250d31059609984ad096203540f1875f1ba63cf43ea8ef1085a0f8c10b8e1506561f8416e8eca82670354784809902663ce425d8164826703547848099026605960928dde826703547848423091103563a887590a1e0374394845301a9037604c813301ba564a099c54100f604cc288851717c104ce2a0807b17b614745ec40d581aa07c40998f4302ca12f440941659bee12ec0b241f1895e12b40b2c4631ea104ce7ca84b908c63ce206ac5ff0132143c3ac875103ae150406e95930e5a0dec06a813317a22f1c5e9860f0f9e479c9b38b992a760d145ac813586ae2f52099c5ff0a8204cc28a81f319e61deca17854119aa183c3bd862b15f904ce3ac87510a1e026406e95930e5a0dec2ff854119ae33c467c84f509ee183c0999445196d04ce57f809901ba564c3ac87510a1e1cb41d18c9d19f21504678837b0bfe1d8c0f382bd016652e4147862f18a9037604c854101ba39fc5e840dd8a8217a206ac0991f0603746c980d502232f440598afe81bb388418082eb1bb62a9476840d58bfe150406a851519aa33cc0508afc81ab17fc04c8bd3178e2a84050c60f0ef650dc9b6862a8133026405088571f0603541808e208143026406a850f03be075c37a81af1e12028425884bb1ee2116479c40a18a1e077c0eb86f5035e120404c837b0142117c3918da11c42190c3fe40a18a1e077c0eb86f5035e1204784809901aa02e405680dd0222217409982270142115421c40a1815a2174139827f026a075465e80a129e639da09ac37b074a0e9c6478aeb195a1b740b2836116f25252099c50f03be075c37a81af0132115471041118132035428781df03ae1bd40d780ad09020dec0bd854115fe335c6788cfd0a560e941d3886d193a32dc44a86dd02ca24e409a8e211c76028422c85dd03e2385206ec50f03be075c37a81af090202641bd86f303aa02847108f8104e639dc94487fc8133035428781df03ae1bd40d780b9015a12041bd854101ba04cc14a83c50222335457e885d01861bcc3b881d50e1211942358cb51c2a38eca7980410b1a0fe404c8dfe878b03743f2829501ba04cc21b850f03be075c37a81af015a120471f87ed10ba1bec2358e3a852b037409980d50a8233c427881110fca121a099c0d50962334c06a88151439044606e84371e121fb206ec0d50a8204cc06e851d0a2e04645bf40dd81aa04cc28781df03ae1bd40d780ad09020a5406e811102322e22088c3a702322d7206ec37b0a821ecc0fd82b901ba338467383a505ea0ba464c950d078903762a089391a12030c1f2853709ee10ec15c81fb076600fc10282f5022204641e2881f0f5e073406e80550f391ece08c8a90852b035409985410a220a5408c8a8e852b144406a8541052a04645b342958a1e077c0eb86f5035e02b4240837b0186216c28880d50a8204645ad84810a820e9c5c141338a1e077c0eb86f5035e02b4240854102660a5442e8cf0852b04cc06a850f03be075c37a81af015a12042a184f109ea13dc09a8227052a0e9c5828cef06020bd40fe8c85185254ec40842958a8632cc6568aeb06020bd417481fd01860a546058c8518d632ec1a48f0b1e123bea113c37b05ea0ba4411881f102e1ebc4049359044e25cc58283a515c1089e66e83a5192d04d61bd8aff19fa0bd417483a5074e327465b835f057207ec40c83c48267035401f820507ca143c0ef81d70dea06bc05c80b7090205ec2a185370a82216457f8cd719e233ac17a84f1087613dc6118227196e0f2c098813502661ecc08f42278a8633ac2a08cf1074232744068c79068a089c9de8efa90b31bcc06a850f03be075c37a81af015a12041bd85410a261dc46828cd515fa)) (q (ReplayFast.packedGroup 6 0x52643c2860b0af2165c2ce902f0d3640ca0ccc199155105c6094802f047205c4165824c833322b404f884104ba1f243af81290faa06643e1804502da0934041825b169906663ea88ad013e0974420856d050609ec71c875f025209047f387cf0d42052484e94b500920664126806904b60b6a3e7c8ad013e0a0c13d8e3903a2074c09987ce8fab22b404f828304f61d7c9d494b50f9f0bc484e47c993461e923afc75f04f609a41418281226645d4a8090228f7350a4835475fa2d6099c13f827d23de4a3ca80905e8e031bec38092368ad71d7c2b547b38f66046408d8a7c8f672a2c0898aa08f3b15f4394479785ea0be48ab425b8596096c0174793a2ae324c9354779a05a54548a847698e2a08123b3c2f505f246a23b1c101028506f65798b0703791d7e1808e708eb33b949254751a2a2478c13992628e2710f4384d52124511bd689b86f527591bde133901081bb49248e485af01b91bd6aa1958e8dcf07a416a46dd85fa0b8c94045f78bee1132333c6670a1518ce8a790c305d2484a2b0c63308b9037692e9253249e472492c925f040e162c2ef83e509e218cc43f8561107e1e4c06e46ad85f60bf48654699ab8e0c0417492848d2f112c283466185f642da323c2ef05ba482a1b9ce4d06e5191698f935f26b918be4b786f7211d18ae1b1933280d301b403480908c2704243268dee8bd312ec73145e7885e4aca2f0c06300c204ca273c4e7175a51da2e3c047016917162e285c7222212e487b45c7895a12bc88045c59cba447a2d9c6e507461cb22adc3bb063a0c6c2458559814e02422a1c685227d150634184eb0d9d14de20e842f09cd14ae7cd8fe480230044373406b802201aa27dc0110ef113d60088696842b004410a44c98022522224bc0112871125600895d0891b0044389448b80225562244c0111715121e00886ac8903004447e447f802256d222cc0110ecd10ee008945c887300446b9409d802202721f1c0110c890f16008945085b70044868425580224b42118c01125f5081600885b283d3004432341df802254120ebc0112a1d05fe00885e682070044081416580224f1a0afc011264504ce00892f481f700449dd40ef802208c206ac0112701031e00885c6817f004499b40b580224cb2057c01101f502660088768812300440f440898022083438687170c0e4eec2bd407d8d7219aa02dc15d2ba9004e18594d68023004400980912b7602d416d81d70266022403e8e3f1b6602bc362805b0f721a4c04c84231c29026606380ef096e346404c80130122150473188251056209c3c5884f112e1e3c24b84950cc2171437986d50ede14d40bd8123085e114469a8e210812051c27d84c8815f4f0405a407d80fa02d4180815f0fce4f0203ec165016a075c2a1880305b60f1402d8df703be4f5c7318825105e1e8c03e8d5d085e02d203ec08905b637dc01f813301de08141f380130122016403e8789015e11a46d74089816a077c16d8543011210e49e7841f0842156402d869907c6031c3dc8301007e10541e293d7116635fc75e408985b604cc1f380b51c7e026470d80bf1b66107c21084b701de016c69a87b902fe00cc04488251166105470a4089840e1e2404480c7040e4c843eb87891b1e035412a82911c7653fc6ff443985b6375c1808f6c87c70b6c6ae83011a5d0f1616d8f510602374a05ac011016a004c0488ed91c560f146f280fd091a55a47d2828b1b350f1616d8fa9060238aa16dc2db0022004c04881d71b8e122a1b0c59d044d0b6e008801301221c942a081ad0a6905960098461012100461b082db03ae02d4009809102ca0f1400886990faa3b64ade8d9a878b0b6c0eb854305f6346c78f416585b605940eb436185b616640eb86bb016a53dc3ea8ed885b70b6c71f8f2d05f63ea405a8ee71bee03f40eb8013012255a49e08daf0d8a004216dc1d70a860b6c1b088031e3d0d8605a8ec51c1e0c046e680fd0026024400895691b090b6e05a801301220bf417f8e071b6603f416d80112ad235a216dc2fd03ae150c4018e2a83cf03f4ab541df88fe3c247a1813283af057c0ef8f0b03ae3bac17e8e0a83af057c0f38f0703ae39bc16d82791b010b6e0af8e0b016a3b040ef8f0b0602372407e80132ad202420f3c15f002602440ef8f0b1c160c042468dc883af057c0ef8f0b1c160c046e480b51d820d8c009809103561d440eb93670751078e012826283bf057c05a8ec1002602440f1875f0c86077c1f1821706561f8416984391c161c941b18e6f287a16741398f0683bf16640af80b51d82079c0f181d703be201ca7b40b582be02d417382e31c7e382c0b2c7d51c5502d6161816514620594174815f1c16059408682c30026024405a8dc70ab50596161815f002602440b282db1b921a64a2780b485b7004cadd809082cb0b6c0b28e0e85b7057c77587d51e3d057e009809102be10ec16d8e3f05e656ec70742db82be10ec16d80fd05ee0bbc796801301221234ab48fbd051636ba16dc361078a3b9a0afc2db07c62074715832f0ebe078c0af83290c860bbc240801301221c9478f415f82be379417a8e2a85b70cbc009809105b610e421d872508b20bd416e86991b8a1664a1e445985b636cc21d801301220cbc21c87250ebe078c10b832b08b20b7c703864309031d443af866b00de1b3a22cc32f0872) (q (ReplayFast.packedGroup 6 0x2623e4c291020e0f04131813f0f911f6e1e794e904ae06bc1d747b9879e049424483a1002e03c23b5cb8d057a157a324c3a3091651cc22d437388d609141118221044a092c148810706a21f6c1b9803b0bca0f24abf437381b6119c21a876b03c20a6c9bc8fa126aa074c0ed84530f720ec41d581af06e61ce432493ca8ed70a0c14881070e6617c4126876b0fcf036c98c811911fe18acae3476b88a6119c2ff91ed021a0a0c1e080db06f61a0c69886c707621dac3a5944703360684048812d263218dc6618639831618e23edc2830d260cbc1e080db0d6213ac36186bd2632119c20c87db01320a842ee87e5823217146d293551b16389c4c3835c8bbb04940efc1df0342066c2ee47db81b6119c98c82830bfe0dec3698715075618dc22987390fb60ae490347db998e503c66795d728391f5630386090af51f3e1b480a701e11f261b480908f730a4408383c10e3e181c30483e30af51e863d982bd0fde2ca4313475f8e2a1c7c04c46a18d621b0c04c46538c5a1b2231bc2bb057a2bc457b81f90c06166a311c283068246aa12dc61904b518162de89408bcf0fbc30545cd96a20a0c15d82bd1d210a0e14182bb0b9911760a4911685072a1c15e8b5e837b06f415e8af485031e043954269846e05a409c80908333008432d41718eaa1d2c3644133806e161c72585ab1d8616a43ba87c882471e0c38540db81b6119409980db024611ac0b882831fce09a48c891b10b1e392c413878f05020af4ab2819885033d5402c8199a34e10648cb417181b611ac09981231fc646148bc858d1132209c3c7819902e2460a0ccc6212aca0662099c1330506036c091842f08d6469a13dd08d05fe45da12dc75d0e9e00ec05885eb2afe19ec36440db8246036c140825b085a40aa12dc1231e2a036c140902f0d423f04140875f0b0e0a0472588270f1e096c81480592aca0af47aa425b883240aa126c3c10b3a19fc12d860a81b7048c06d8171885a45fa06dc123204a3c5409981711fc603648c180db033345ec20c917e82e3118c8bc4133824604ca0a3c2bd0f9104ce217917e8247048c13f827b033210b49594123833209fc13d812323a605c495d827d20e20a4423292a70bce3ff412682bd1115048e13f827b033209f4838826723ee1194953817105360f042f38ffd2576162404f845508d2392c95592b7104a20ac427886d0c0a05ec09990f309760bd4174928f24f2184c957812308ba13c40a385570c6e149c2948c890b5104ce04f8133033e01b40bf4605817652d400c90f318620bd4174928f1a3e49e22f3c27f04f606642f345dd82860242128c25115b516fe948830121b90fbe31680c687db182c2df857b0f064e4212dc717078906662358199085a1ee20ccc27d04f606646b588270f1e010c13d827d20de162413f86a11f8a096c83495650c463b0a12dc4190f7105c612d83ed07de05c41418269885a469a0b8c3ef04b62aa40b8823d04d20fb47f1912b230a015c212841b22f245ec44c8a9b104a0abc46943ef84b62aa40b887a50bae0fb43d0846b07dd09a612d8171047e2aa212dc3ed04b63c540b885dd0ca609a414186052279194e2ee83ed04b63c540b8918504da44d4302c7a5108215cc2b6809f04ba2aa412283450472005401086bf1bde26522eec3ed04b63c540b880450f4a10bc554823b0696177414191a68bbb096c2bc83ed2306461431083ed04b63c548c191852256160c13682070b5a44d42e485fb10821afc444888d22fa17742b28573271a224c1f286690c0a1f5c32991868f93161c73543ef87de09a4140901e8ebf118c813425b87da05c43e4826905021e94235901f29fe17c400f802504be1f3c5548345048a096c3af424d80ae16b401b858704991f3e23583ed085e40aa3e4c46b07da409413591350be2097ca7f8025002e05c43d28aa9068a1e842b3859d05aa461c8ad899502420bb484747a18be2097ca7f80250f9d0fb613f827b02e21e943d083ed085a1f221f6c27d04fe09ec1f6907129fe17c42cb802504be1f3e22d8aa904b70d2c1a280b104b51e863d2827f04ce09ec0b88aa9068a1e843e7824508d647dc420809f0ada15cc12e8239002a008416a89950d7d1f3e13f827b085e1f2623592b28f4305c43d28aa9069602c41a2827d04fe09ec1f6907129fe17c400f802504be096c35082450ebf4c3411c46a1885e1ee212dc3bb0f061b9c7e3424d8fb6172415787a08333118c8334171849a06643af8aa904b605c412585d70bb21e949d4949908b63c54420809f0ae652d4847866908e70be48c3417184b62aa4126808502e2175c3d293a929321afc22d8f1482e32aa4041808504b609340cc875f2306090c0b88f150f4a0f5ca4c878508b615e42ce869b230d096e554824d03321d7c13f827d04b6092c2eb87a52752526422d9071013e52d417a90f284b709f413f8aa9049a0664042825b0bae1e949d494990d7e116c838425b9552020c042827d04fe09340cc875f048605c483790710f4a17c41eb94990f0a182c2bc859d0d3641ca0b8c841013e15b40b8825c849b09340cc913504d64094136846b230909360cc83ed04fe099c8fb875f08be1e949d483d507ae52640e7874b0f0a11cc2bc91f50a160d045924199850209a413d8199203e0a0c235913c833306642f89501050209ec3af87a507ae) (ReplayFast.packedGroup 6 0x6f48bb92731ae24d1a346c04b1dc51a2e07d82368d132ae415e8c348d0f4d54343467f80b216ac3ca467d8dee403a33ac4bb0b89196e2e284bf259d066600a81988c934e44345857a8bbb144c66445cdab8e1a64a3c91a88b4715cc131459b83f2166a2bfc36b07551376350843489b7203c28885131609130e0fc8a8684db09b4856448b8522041c05886170cf61a8a237c69b0ec9105e376857a86bb4eb423a430988ba402a12cc5c51f9e05247a4410382064eca128c2832356094426186748447088c25d84bd252d088e94a84bf254105de25c90e482a333ec681852117a9042e5f3851d17bd037e34686890af5012e06f81510216012c45f811c8097012c0a8810b087a037ca3d93868217012c125808501be51ec0a880db021654ec45f8773022f0494111410b8162418c9c69387021619ac26e410b8162036c831938d29e634ec217876b253d012e0a880df28f6036c1e8834b0162012c11d83c1054a0aa4065848b02160ae40a880df28f6036c1e8834b0162012c11d83c1054a0aa4065848b023a042e05882a903c20a9406d80eb07820a440228d7120c60dc4a7983a1271a15b42b984c91a761a44217810b098e136c3b591d5106e4b62025c0df0696054402582b902a205dc025c0df0696045c122822528f60544025846501b602c4704843520360e840ce83cf07820a6c2458d3f012215cc993411781be0d2c0a8811704b20ae69c6866b0ed615c212cc151022e05de08e80de828f05dc285411d8f4204941424117848a089406f834b0162036c1e8947b02a235c4704804b033a0e849c6825908460f0405884c90b1e02ec20c866b09da131c08b8627023a0d746be8d8b1c4e02042d58146822f19ac08b835d1afa362c71385ab028e1be212cc3cf07820a6c2458d3f012215cc481404b81be0d2c0588e0901b635c41228ed302a2012c111c7a101770c24423404b8176012c00c8225079e0d2c1e8947b07820dfc14d848b04b211a41114259878a0ae2111c5a327b609641d740df81be090c110846f02a2173421e40df81be088c1a4846f02a2020c20b931289e71e0414881070d5611fc33d44179fd20f0406d841701960a7c8ae86a088df036c1118151050635c42178369a632046415dd11704fe425a06fc15101be4c4c217822281bf088c06f8243042e08848d580750506094433a9525100a1f04a8c82ba81bf46ac11180b11c12011432d823b055202f419780ad00ea0a0c1a8842f2926036c1bd82bb03f24c7c7b4951310ee04c43d680df15d9088e0a882450442088c1b48fe905363fec1e09313082f0a0c06d84eb2632177408c828486d30544122824b044a08841118ffb082e119406d8369035a35c4141846f086a0a4408383c1016e02e4208857f0536406a237c6930d7a4c6420c87e486d3036c1d883a90dca13cc1d483b10dca1e04025846f06d2435c05d87292886009433182d489e71e041488107078213cc8f686831a621c0c04c44f387821af435084691a6d130e89682ba882f2ea406d42bb8cfa0aec32443efa53a09fc8b7436986fe0ec43c083c1053a095c87e42b98cd619b41d185651a7d09661488107078209641b4857b01224e440a14285905a403c142909c84af1aac35b8098849b182415c4151849a095c1488107085605441f7834b2a761e14121825b0d9a074c10b8225098619fa1f7c15104ae093421584170b3e11c406d87d509e60fbc391875d1a611f561128221114e0ae42e6901887df0a4408383c1054a13cc0a985f107dd1f2678d82a48d3f17c42bd4577a9565582126c2570522041c23581510aee090c12d822504421a7c2e6953b03a61ccc2f8824c8d3f0a44083825b203217c414d824d849a10bc3664637804a050a2bbc0db069613cc391823b069615dc152842f030915de14180db09e610bc0c287e71e360e9409244f38506036c2ff837b263218dc33e95d70b3613ca0a8c46b04ae01d41488107016215dc1218225044205449c390190be20a6c1268697837a1dac9c687a1024a423413e9014837b419413e917682a3085c8d58283037a094433a9525100a1f0498c811902a119d656982bd18d915de0588257010a0a4408383c101b608ec07582a9054a19d478d81e101960d8c2bb947b0742122c1d1930d08b6159c2ce8691098e049408584db0f421dac8838837214d15de058825704760a9406d8f1b06c60aa40f0832f08d646ac1418351065a19cc34493990aee1fc498c457780ea15da324c2bd15e115de0868283263219740a887c1116a2c4c34f44df8cd64e1c26ec76b087745dc13391f284af118c12b43ed84ce09f42bb42b98522041c1e085f1053a179a128c0db06f60ae415d825086e7130c9cc425788d60914111822504960a4408383c101b60dcc1a580b1087610d412b829b26f21374304860707d91376763876b1615095e21a83cf07821ccc3e7809123da1f3c2f8846707a20a4408383c107da137c26e848b01321a5c3048257272910ee1258373069602c406d83d108d609141118221044a119c32481e1053610ec27647b995b62a4c8968b10887710640588291020e0f0406d843b27322c2c3ea876b8f721dac58182bd19fd1ee632f865d16360af468a464986960f3c1e087330be21ee43e780910286009432482628f7317c41e783d107821ee402787c9014e1f6c048871509b2)))) (q (q (ReplayFast.packedGroup 6 0x15e405887a50776012c266868d07a5189605d843d8af211f41a0843c817715e43d280db0ed20d146b883ed0c4a02ec18682b1a71a0e8415884cc8c4b036c6b885790f4a2104ab385650ae60e841d18669061a133432b86248ed3036c23e87691ae2045a3b4c47d0af21e9406d835b1082559c02485650ae60e841d1830d099a19a432b834121d11c0e83b871f1dc60eec83b876927711be610293648def012c08b843320351ba63bb876d1a211a6608c811b163d105e2c885951eba46d21bcc3790dd2105a346c599078a19a233ece490cf909fe295827f06124a7233ec37f2aa2121a08bc1170b76052405d45c78eba1d3c36544dda90a4cfa16dcd37018d09b6391859d0373125430541578bf213720a5c6ef28a9047624a86f08097012c55481b900961e940a588bf02ae04720dec0db1fd210f41b183332bba0fb20dcc14b05b6012c3d288bf010a055c18681b88297012c55481bd05b602140ab804b01b61e9423e8579271a0e8c186834102960d1438980db1ae20d6c13690e6837b0b6c042815700961e9423e8579037a0d0438980db06b616ee2dd91f104ce45d22ddc27f22e50d6e35f809f074209720dec2db00961e941dd8579099a02140ab80db068a0f3c1f690410cae0abc1d0830d037244dc2b882851a7646b42e341b981b635c435f80ba82af012c55480db037a1c8c38f82db0096020c0dc815706960dcc36482430d0208e20dcc2db0106036c0de87150e3e008c02580b10372055c1dd8099048603ec2de82388373036c0de832f02ae4e341d1834502970b6c03a804b01b60dec23e8579061a0fb409782af058a46ec40287ff0f821fd4405814b060606e41ad44fb808a435c27d41bd85b6012c3d2930d1552020c21781bd06963e9c3fd41bd81b611ac16d842f00962aa423e80850f4a0eec2668f970af20d0432b81bd04760f442dd8b0b29fe17c46348f1b004a0e8409085cc837b40640de859d08b518de3c285408b7b182430380de8b770f14a73455b95560ccc53f4543803e18da26ec36b04bd0f8e1a5824a857b0f8c9d942b1a0820abe1588ae5055e311a158c2bd05622b0a1adc26706b50fb671e83ec899b542c15e82b1159d122e3f78b2916e511f664382bd05622a021eeced526750c361ee8c8702264d0a16dc04b1552055c18682da87db2b6c1578c4287bb0af4158912885b7012c554815704960d2c02585791552519c16d43738f0a150a186c34504950b6e16d87b9055e3174621912d16910b6e15e82b115922a048968ac084d7044c5d3415780961e92091c0fb05b5045e542827f1fb50336abd81d3235a15b416d404b8d1a055c08b804b01620d1c245404b82ae1a3408b8123271a033402587332b86032cae2811301b63fa428080ba82471e0c06683c101b61c54391854301620a94399809903a60c749b3411784d61a340ab80cd02460f7410081168247012cae280b1019a1ccc02580cb04d6036c7f48501024509ae02580db0d1a3e5c0ab80cd0e66074c1ee8f4703c21c2cae283410cae09ac3a683d10652322c21d426b8096036c3468f970e16055c066873303a60f747a38657054a085c1b9846b1615096e06f809882af1a340ab80cd00963fa406d95c503324e3439195c30226049433e83ed04d6421a0ccd30d1f2e51a20abc0db009603346b895c508d6048eae780ba819b012c066868d04b6036c09181570162066406d8f47010e005c0228047050a0c341d0938d04c61c2c69d83d38cae15c2186d5c50226570a091c0db00960334186868d040211f49c6825b02461e141e94199803e066223ec3c1033a13ea186c30d019a0ae604f87c2819b036c346847d019a055e3c295dd0a860f740ab836304021c441d740cd8d1a033412d82b9023911f612d868d009603340918785061a08049c683d3a6ce1c2c98986bd1fc2197c2b8430d84b604743464123a70e0d4c21e40cd8d1a036c1bf80cd0246055e3c283dd068e11f4118412381b6012c1bf868d1e8e048c0ed95c50b7a4e34385834101b60dec3448e6d1fc1048e025868d01620334a3180db06fe027c148810707820aa4116830d0d12048c10080b904d1048e05680db06f6570c2de8157039e13340919366861b0f3c2ad40cd81b60dfc346804b07820f4c075830d03a6033414f84650d321e1404c93670b76137234cc0db06fe1bdc2de870b1e8e036c1d08d3f0cae15cc69d82d30d3116f67a380ad01b60decae1846908aa142c34485bd16ca0af455b46f78f0625f2186c3d301b6012c04f80ad0d1a54e454e95c52b860e8c385830d0d110f4e06d837f015a1a3402583c106f60a6c37c80150d160f4c3c186f70e161a24ae2879f2b851be635f87730def0e840ce8d3f012215b484946198f0208c2245c619091516f66198b9f16ca30ea12dc0db0dee1c8c38a871f0f9e17c40258291020e0f04304868d074603c400f8025019616f43ae80b104b617940c2916d079e0b44048864f09ae050a2dec291020e0f0404c82a901be16f411b46f78d1a012c22d859d0076159c385930d0782036cae286f704020e840788ead1e36007c01280cb046e0b5c2ad95dd1e8e195c1a081bc8def571422d803b0e16036c1d795c306d61bb43c2823101321a0c34481130a421be415e8c2d0dee2ffa37ccaab156a1bde19995b88ddb57147a38bef0d111a6606d938706a6) (ReplayFast.packedGroup 6 0xa523dbc7850d0a1eda402d0a105d246f2401c1d50c15133626690c68ad70efc3428494804f15ac01346538f02194a3ffc7810e59096e1df825a8f9f010c3e747fd8eaa1d2c36347fba46e42e425f922c8feb17ec89b47f3895a4baa3f8d0a1238212d48e347eda28e453425a90888fcf497c91f84b924b11f96090875f04b11f6e2b3860a8fab4c94ab04039a09e00e485d47cf807a408219bc523066d09fe13f920a8f8300649e247b98076453c8298287246115a6863856922a51ede1a38b568ae315c43c9475180761d423acc03b0eb1178600f85e08113182404443cb8a7e0f2a00ec02300391e8601d8f40819b0a6c06646558cb219523cfc03b15951e5601d8e868c9700ec9fb45bb8c9616ea374c7750dd116ce3c185b2805f02140418023005d03ee10b80fa8eef56b45d64485807650d21cec39d09091dae1d287b684ab17ac12a4769a16e450c180922a8e174224854827120251c0e17d82fd21d1198690e8661228509f601d827d24611bde06780908ddb451c922828b209d1a5e01d908921920a2c8094695a176451c174920c8d1b450c85b82e924111a269239147060242ea173c2fd05ce458a33ecc0f067a2cf233ac3292ae604e2334c4b10cea4b2230ed5730c39196e1a08cba8c9b0cfc19e8b748c9304140484175804a05d434a46259b5643bc8bf82e924e90a4e1498c948c474b3c32d93f50b89176e32480988ad704342b545bb86ce0b4a11ac069046904760b7811c8b2b0f14a5045798eae1cba08ec1dd08f205b408e44f989f20ec20a5d543094e052a07dc00701f514465df91e68a0354c45cc44fba51a45bc143906089bf0efc09c802f0122041419644cd860249a2250ccb3196e2d6465e88db1969126e5b78b710a262dda240c51f0a3a2e8a23ec4a1025510f682d843ba2ae09c48f443efa28e491c175920c87db0ef404843d38076413c8a3827123b90da62888bda86b700eca259126861b010c7b943038b2a536a0dec03b03790aee2fc8098856348748a1828924510abe61c8ca918290ab601d8d751d660a2c70042a796660cfc5a0428596860d0461f41bd837a4912141c03b1fad09fe91b82ed217109f692e8289229d09d68a29237060242e2137c03b1cca09bc7004267871e0e641cd8bc484b300ec12c8267050e09d4898426780760ab2090cdf90241096601d950684a300ec90e904b050e450a113c03b115a4514826828b246906f601d8ef8833300ec87c412180763994a848d74822f00ec3f940db8b0e160c92240b180763782025c041211100ee06d804b007602c45548ee30e0604840de834703324e3409280b1009600ec7718aa90242036c38181bd068e1b140cc8689271a570c39381172b8906f609080b101b6012c01d87031dc6571455487850b2e008c9b3868903a6080439995c30eba17947cb87230e4e1b2c219842902263f84092903704fe096428f82f70c9a318a090c0b101b6012c01d8ee32b8a165c2f8845b0e4e0e8c9c682632b86005c01281210d1210b408bccab1fc102c60258431016102ee0fa8aa28163012c01d859701b617640588117017606f411e82a50f920e8c22d41bd822e02eca3d804b0bb202c40de873303a64d9c3c184de837b012c01d859701b6116c11383a31d5a4e1c34b40bb822e0eec02585d9016200ec2cb80db06f611f42bc8251037a0cbc1e8834507da02ec1868283050a0e8c15784c9058a46ec3ff87f50606099c13e903a850b036c01d804b0b2e09442bc8ec7257a1332141c46b007506f606d803b0096165c12885d90af211f408b81bd01b600ec025859704a215e423e8d71068209fc186938d1d8e133432b843a84ff42b4133908c84a3094422d41178096176405887a504fe045c152427f8f4a0f0402585d9016200ec2cb802301b617c422d871f0e2a026406f8351009617643d2811704810946a3883a30f4906f61a0903c82cf04bcaba9524828701149bd8250816b029c7dd403b809610b498980b500960a0c0de827f0d8a214c06d8d7100961abc35d83c10046027c1bf80d50076185c2f2829d053e3b8c69f94f32a720f3c1a383630746005400c95c3061e193c38581431fc2126c0b3427f80960a14216827e850b02d406d8283037a0a143c293672b8a074c1e0801f013e3eb437b82a726a6577213fc0b501b606f4ae283c10a02094413f4283809610b41414285816a3b8a141c0b50506214c02585db01b634fc1d083a32b861bb43854283816a0d5405880b501b606f41e08e090a02094413f95c484a3219c27d41bd955202d602585d9009610b405a931281970d8c16985731a7d02d6025842d01b602d4058804b037a08f415480cb0a020944a3d83c1054a0a0c69f857307a2132402585d70cda1732141c0db07421e8415d4251809602c40de8283085a036c05a804b047a0aa4065850106d106f6025842d016a06f4a3d938707dd06f605a804b022e188c120843307dd045e10b822104a102ee3d282b101b502d602585d9009602d411f843d009602d411f87a501b601141ad85bb0af20d0423e40b58f4a0eec02580db016a0d2c23e80bb1fd2055c9898487037a1fe205dc7a5016a11f4025834b0ba2036c12080bb04fe19f408b40bb8a024d4c00f95dd047102d63d283bb01b602ec31283cf07a23fa41e9938d0746120412e81e1002e02d4186828487a7)) (q (ReplayFast.packedGroup 6 0x180c32b83b51d8e4acc8d382f505ba17bc88b43b5a5e64ad43d4876723520b74942809326a60d8c83f827124010c26037885f04da0a9c1a083090b622e841cc81130ab62e846138125076a32aa2adc341054e16c45d081130a560d045d08113170114ae17b8125212d0c261368341050a0e6c301859b184d09b661b83411679065e0cb8b41066a2cba0cbc3410fd901be03786cd273a42c442f81970c3211741e185b104da04941848b37163a0e6428f811b22260ed639290ee8613186422e85b1024a0ccc407852b0a1a1c9417790ee832f217c01d83090cfa065c5998377871e32a20cbc33d18223054301839b032d0c2642f806f0d9a194431190b107861e147d383c506ee09b41848b3f16860e6c01d855b27c607f41da43099b420c22268c3ff09a109b659e833310cd06ee3018c2880df217c03885cf0ba601bc22e86852ae609b435981bb0cc6031c33d8615111d06ee03881b9037600ec19e8c1111223052136c85f00de11744af85c70c3209b222ecbf50fe109b613681bb967a2ccc5a181bb111509b642d837b067a30446078c150c06065e2cd8c0a80df217c01d85c30f0a065c03785b1024a09b459e8b3f163a2cdc94d8b3484db1a9c03885cf0a560bbc17a82dd21de3f4c86a826d08ba084444182730cf617d4857406f90be065c353878500e200ec2e981b900de2cfc5a188918c064972037c0710d4e174c3c281b90b9e0c24ab9806f0d4e55cc03885d30f0a06e4aee86430e7a223e2fa8852910701c4447430986ee469c18482dd0fc24a0a2f7d2832b124d4c44141978f0a01c42e985c312be171c42d8231032e16c41d184c9060f04942e6419790b600ec1bb88d50c1617bc1838b3d167e2d0c666850f0a26065c59d430786662ff45ff830717ed223e2e785d300df1acc35380c7078a01ba445c03b071e4faa441c3631f6d203e199861917ea2fe42d8880f1721219e4338c0e876b21cc0b188a90e7e0ed2433cfa717f9217e01d922285c30b848a0437786ee0ccca99437797fe180c6014105820a0dda42dd59d22fe0bcc8d445bf8b7e45aa416c2f72289207632482d6856300ec15847dba60648723e1c7851a590da603d851d06d1054e34281528f830e4c67e41538bca054a3d4c5730fb50e2e1c5941c8ea704bc63b462f89d62eb22f3c5970b9e179a26fc6110c1e2e920a9c153018d1316262862e86b71dec3b78cfc84b71c5c386825a83af4d5401340638862018a0c2c35b2399021e34284de80cf068c0ce809080c7019c043842f00c5050e25d915081df302c0648c22810f1ea407787c307761e14100814307b5018e0778063175211ac13e406381de011404380610ea6019c03187a90f86075c72281850c46050c2358794830b03bc022808700c601843d487c303ae0d340778045010e01843a987a91c8a019c03187c100460efc342832d02860b5cac1856f0ae6159c0c285e70f291d4e78180ee80cf019c1a9875307761ea4077814327521f0a3a9cee310cd1b3e17292088cc33c3427645e185ae54b421c42ff85fe4222033c03b0d9e03bc1df8045010e050c03385e1054e1982367c03b06aa019e07783bf008a008c3d487c1010e050c3e1813900c21784a03820103ae1d3499c95832666019c2768fec8c9304043244669a67610846e746238ec21d4c36745c58c46171425e8668902b1a14363480d90be2cca402cbf9184630945c28b988fe32cbc1988b328ecf1d9c88c45ed8b3a1254386860a82a708b40a940ef80761ea4077458fa17612b48604577a47e158e86184bb24b10fd639c933287db42f440e924c8327041408083ed05a503be1fa85770862220c0c985ed0f822c5c3f887850d26109c2c78039083a10bc07786950ad20fdc413878f1dc255842d691c281df4efc07788050ac615b42b7882d08e920169df80ef0ac615bc406866e8fe30d4c33587831f8e52649b3871103a603bc72291368fdb0ccc60045ed910615dc21784310f8220520f8d0b724560bb490441939106109c01c85770776107421784310f82008c22984671116167458b885b0d261e142f6862d0d9e0cbc40986950ad2161c1fb88270f1e07c43f893b31b421fb4044819310091fc62b78641277e1fc40c987ec83e3216c2f680750c4e07c40da805117a62f448fe8bae83e316740f84813975a21940ec86411026390a446c2fb10fd216e1a9885a911710bc40ac3bb11161e1440a488b86a621022f6c3bb0bda17ac0ea825710b1220e2178883110b414c92e828b229d220e217857708623e9c21387c11106167422984670cd61e0c39183db039e0fac3d894f724a6484c91f914f24b20b249274883885e3fb2440d13706c6089a43fc2e9241515de1fa88670d2610742178427086200e492d923f249206242bb83f6900716744014867885e0d54153922290c71f8c617485f9ed22cf2364c7810d9121762c39561007a223a42dc66b10b31c8ca4c48578e46390a423d14f05ea430a420c7970ed120560c28814906f17dc6f48230905b1134371866e807300e4020803d2025208e08c90308f2f1e5c84482f72195207618091489033452c18090be85ff0bfc8ab48158dce009a409c3eb095113362669152902311fc841815e854f0a9c19e83411825203e0928caa901b1c3c3fe468b84621a2a3a1d14f0e86484a405d14b241e0bac928480781fe) (q (ReplayFast.packedGroup 6 0x25c38e88d291171ea421dd4e7020908d601d843b164d01ce0278ded035e01cc3824233846608d418e811c8cc314e429e853f19bd18b6330888b1871025e55f8097157111fe33d862d08fd08e607d823891ff0ccc63846cfa43a1b3c85b48b1a45a42e425d92328483090c21882408ba701442e948a980764962424d2592012036483d4839a4aa12cc932454b9132238c2d4854a815702ac271476f8bb21b32385c03b0e151bb601d86ec8d3f1dbc42445498076152223ec341275505ce0b9847c855b0e84a3f412182420ab2066c1db01990a7e2fa829e84d3083c34f420d841a09a2008c3bd00211dde27587768a9722c4930436990720da4454451b82a220e472f80b319aa33dca778cf086130c241e344c5898a17fc3d482670a96146c43f489b891e03c23d8c1050f0f11ac3dc464596c6335c3228cda894b12942b393b68ecf32b465c900d196d174e5ce85d3173d02ae0ec81e101551876233842311fd11b615487c903b6426222fccfb160633fc4688cda88af31646508d031ce633fa210c03b0c39007698687a900390e0e0898626820b11ac2338383024a041421083530832114c3b34383820a10841a98383077608042768467036a4c1c27f80af08ae10646e74457a7961ea43c187b088430e0c9d4827b824a09ea1c1c10506aa3b8c2f7416b87320e3c1c18bb2820b0414092846b02d506ce4ca80f082d7119c45e842106a20804a3f81b302d603c412c442188ce114c20c88bd020a0d1412c85f109da123c1fa8e8104c10416210846d082a115c082818f11fa13141fa835107761e0c2d984c8820b1084276859f0f5255fc97b845b08be23f41a284c505aa0414169445f8f0e23f41a883bf28911086210827b08ce0d14235845f1136171222fc1b50c4e04d401d80508843119c13d8351065e240422f84c507ea4c04210948a920300ec0da88ffa0fa01445e8913b177923ee1cc838f17811d9e26283f587ea13b220fc421083e092a2cdcb41183a30ec2cd8c368e0717c45a29470890b305c5cc8ab3184a309c061860f0eea121230ed157246e0a1c82d45bf89b6473a239c1f90ecd0a7e14f91ac85e7518c115875d0c3909ee13d88fb05e611cc84742f385e60bc484f427b8b7e1c0c13d47618e9a1d8247ec4290856092a47dc2f505de0bdc87a48999132400245ec42f085a092a43fd0f123020c0495c43b5876a4cca28dc8bd0a3622ba2b7d301004d136e8508301224d12de92a90c5096e4992252c4a502de15ba0a8c4db02a1164e85c887f22890f7e2c983df232616148c748f786ae189a47ac5ab1dc10d9e18c836701310d5e0898357165523c61de82d091df0f443c3471d8e3a1402476c6890ce20fba2a5c54b05a523ae0e884e891d313b4949835091cb1f9cadd901c859b037c166927f2131025e54c809715791f1661587c52b3d1986240850087eb373c1fa8660893f1b6c24f82d086e30dc41514863886a4f3c122415182a22bfa1c3c387070a2f8a28bc8631685054658a85171611042e0a8810b0a3e148c689486390c630e2471d23d248e12bc92048e1a5fe12c498b488da4a612b491f42e585ca22348a048df86fa2e4a46ecc8f070a2ef2333c31d06a115be9db84a50ade199a37bc06906361bda200c40109d9236e11082448f371e6c6fa48d999aa2bf465a83e919e52356122835491a74e6c4e54479891e049c09c80fd06590dbe18b831906de11e404842939cf22b64149451b8a42146c6848cc119c20fa458444df89be058a461c8c3013123460fe900c831f1d3c0c742658e9a0992467c76109c9232e6058c1715663dac61248c381f6186a055c0ab027d0dbe048836f103923061f48cda917b2f4c5de8aa107d22f1a45cc139065922d637195da8b270f7c2c9858925a522be65e8d0119ba0fa458248a5915e229445a48b1a5de22c23f9c7f3259522d68c4919291634b1425792d2915f46bc8cf918c85b30b6495c4899a00e3ffc25790028fe71fcc25c88988fe71fcc96645018a02308a3e0c7c1196d22ae0b7850691532f8428b8bd8914f4f2c6e743598dca1322173c2e706b11b7617186dd05fa12b493e48a5897212b48d0438797c20e1c5db489ba6aa1312173c2e7235e0b8c94347618eaa1d743b085da8327064c16a4899895e4b0244ac4f50af5224e0d593da911f223c19f833118f9224601d85ee911f31ac19a8cba9117148c5ce454983fa1522441c57d0e551566051855890cf00647ac485b81fa10e2416cb75067e2d62324c021019e1922407c711042917ee2fd84748fe348dc91a86fb24651fb601d90c9215209e48094223955e3da455c41778446437c0bb90e88577392415d8d3e8fbf0e6c1c78c148fb707bc548476783fa07cc53e407383b601ca33ecbe508b9188e07d82348bdf4c0c3ed882d246d174e8068b968b8f2aec53f8ab91562166e9f4900c8a573cd43ef44dd9fee3f741458fc287af181c2bd43b58e722e3a184c60f19ad09b601d8cbe832f54a49b68d4280df01bc42f915f00de217c1368197054e0c245a083b50b622c741cc852b07ae2ce42e382f505be45fc8b083a30e4a166c59843d78f064cfc26e86431f1a0f5a2e3cb1d16820a9c59c812521de425c1d1872505ba2cc486a859ba212577c59d452b854e16c458e852b0ab7046c59b452b8ab614ac8d4455b85ee2e021dac2850736) (ReplayFast.packedGroup 6 0x85c00381510e2a1d7c0cd81a1024601a415081de82a3123c0c787ff0dca03c423587e4829f13ac2ec85ff20fa091410b8007029e0dec3af947d0c1a0f1c65b8e8316b1053e3c0818f0ffe1b9445a84c919d24c3c13f412d8da21042087c14f196e2bac0fe8766815702ac3d8804f021e123c0928d71074a03c408b410f8f620dec23385ff065e043c01d907d04a9043e0558009009e119c1a2938d007641f447b90c2815710b402780090f62091410b80070156123c092938d033606841a888db0ded02ae2168009048a13b420c804f08ce00ec2b783450b66127c0134073847a087a027c7a91b42119c229846b261a1ea400485ff009e01cc2ec8349048a00ec055837b07560ec439c816d021e1f9c36891ed115e23640b3867127963e8409694651016144c0a884f7196e0f2c66b41679bda075c7d0410f80120d242ec86930f5217fc27584a3021e41f4471867101de5192087c3df065e22bca3e88d911da1f3c1fb88270f1e043c08684a1029f3da4184410f899a07acab087671d3208ca055c46b0f72013c235845308ce01cc004803b06921ea419784eb029e04340928671276e22ac05588a511c608ac25c8420815712841c7810e80e700ec027846708a61ea419787b106a201cc1d587e720fa1ce420c88a709d901ce2ff87b106f60952027c46b0f5200241a2804f0ce2123c09281b300e60914216811680e70024235846706961ec402781250f520d14338848f03660f4401d83d30f9e0cbc2ff8453021a426c1fb8825105e1e9c593880b011e0ad4a3281830f160eec11a84c7042e08f408b841900e612e4926956324d101ce313845f02ce31ec63c900d18e5013e004834b0f620f3c1e883450776119c229846b261a1ea4011804f046a09c414385d7047a106c22d807301560ebc9aa815506f10a1e0278023048a1b4401d870520fa0ebc313873906ae146c862427180120eec1a2834b0f620f442358467046a10b420c8245007641f43138027093e2d841b183570e1508d698687a909da1a4411a81b884ab09540c5811d196d07ae0f581af0f990956a3e87671ed219141f48afe846b165c431423396e233ac67e8c7928d65442115c9bf050e0b6208ec1fd098501ae47886e68013018c03580090d8a0cbc2e186bb023a3b8c23387e71195088e928926509e2495a08ec06b0046002436286af0d82047432c85cf0b2e0eec12a857b0c621b0401d86f30d761b14349846b08ce1cb41d39375024a3efc91f940924bd04762cb807103710026031806b0012047435e83c90e1a1c8c35586b70b3a008c21a821907760f0469494331d263a341718e008433125444a411d8f5236840044105879234c43408609020903be25c84ad24ad0026035811d0f0200241e487fd102a0d3423385b30e5a0b4c1d38306801301ac08e878107be5614349832f004613ac21786b1092a08ac771834d0616119c077937520fa123c119837b0e2a0e946b8819b0342203411180f107a61f3c11a8315094e54bc18b8899002a024403b8453019e0fdc2a58291104a15549908831043247148e591c7001240d211ad07d08a61824252864f0a9616942bd4233a0fa1e043ff93f90dbe1b94aed8093114a0b9c36e810e84570d1c9c6846700764dd44028626823b17fc233811d04563b8c03187e7086a0ffc119422b80d604743fe846708a61ea41a387850d8e19cc341912109461fcc3138063184a10d46118c1f17f64fa4268411d88ce114c23587a900d61a4c19784eb085e106408e8ee30fbe03bc157907d0cbe4edc92692690b56152a08ec3470d8656143588495261a1ea41ef86930bfe00ec47687cf07ee209441393210f1e08ac1e78235024a123c9db867103362d844558b2701e21bc408e86a1114a186c1388291102246dc46491de846b41f42669561046508aea03812526ea1404115887e8467309460b8ab306b6065a0a7c46708d6053a08ecc2318523084289811c84570e641cd8ba2823b189c6038c2318524fa436b838a80d701ac1aa410580460f5a035c11d00d6025e3918ec680d7025c352811d012e35c4082835300c60f441e783bb20ee4c343d48435024a2d840cd809300d610440a0823514cd025e08e8105079e17fc04b938d007623942424097820a119c2ff846b0f52114c04b8169835e0d942e6409780c60ebc39c80970e3a212208ec7b108d6119c2ff8ec7271a1e0c1ed803b024a07ac2e9410588d60d5408e8419271a0414233872308a60d4c01d812507ea009a082c783271a17fc1ed810503d61c84092803b0ba5047608e8354829f06d430e411d88ce1064217811d111617fc1e7837b2afe16742c0930d0bd6186c01d87570e9e1d743d4832f00460d4c1198b6102d201cc2cd85c7021a024c374832d14ce04b428b8b27056a0fbc3dd803d01ae3d840a788f282d3420c115815f0336013c0b44233aafe167432b411d8f5204741e8843a823b08cc1dd84670f524c3444583cf27321f141a98b610f92420c36d831d023a08d60489315273608d23e2c7a92732195e2ff803b26ea1212119c23307a2222a119caa90776119c22987a9261a1064217842d065e17fc011888b079e234c5b0823327320d4c03983df0b8e043442d859b07de2c9c15a8a670dd21f3c1fb80d71ec2145c41288f30cae1e2c3e2924d239e1f4445d48d38f5217fc9cc83af0e72))))) (q (q (q (ReplayFast.packedGroup 6 0x31a05fc007017d02be00380ae8133001c04c4091800e02421dfc24b06d3218403ec07d00dd01ee1b48e5f00f6178c67b435daace17ea0b9c025293e19b40b9844c866b001c2f080250c910c3669f835c8113001c04442cb8b3e002412542c7800e55540678488843b00ec8a9828924cd035600380d4837300641658674826f001c2cb86b30d4e174424a867b0371017e2d7805f0086081c2c683e11ad60c3477088250c0209cc3c593210fae21bc20588c9043a2dec19a82c7026e1fa470e43bd807642e21ddc0b3173d09be2d684a0830b00ec0c241dd85aa4d5401081e5154d0486313807182362c72003c3bd0242001c10b81dd048a10ac03841dd8776150c0ee826f1d7107760ee84c31d1d09be7008c4b04dd0ef6212812083bb0ef41df83c11d1a36d41e08e8d189607746dd43c185ba38020eec2f91d7104860ee812087770f041dd943283bb02b40ee45439b76150c6948eb9060238022a1ce8d05d238020eec1dd1abd14de26995b08a3704c43a94519a43a17bc8a2864705ea562485c45179fe2487c9109227122a392a208c57b0afa125439741e5a5164cec16a410b83ca042a107c20f082105fe0ee817e85030a04a4e44d78a3a135a035c75d00d514061a48062823b0e8c88e4083823a020a087c1f3021d11e61df86f682a70efc0a9401b803611e227bc7e5226d0b961bd82e484b7167412d44d783f251d21dbc3b70eda19e43a444d18b3a182a266c057006e163472585ad104a3dcc7aa84430b524c8430f81f5190637d2243c03b2195035624380d500dd0bfe16e82fe847f190408142358fe208fc11a44c5976233e2241c1a90e610776056846509060774421803b1d7209be1758e8c83bb39241df87e103ba00ec1378e9288e311c400444c3aade01c20eece4903ba0eec0d384f8894700ec3bc90550516498a250c8551be904b609684a68217028c085449f95fe4fac57541e998b633f46808f4f1609064e0f4819289371c9436444858a861562035c74d063201aa22fd39d21621a2a17fc03b243509d613a86ad05fd115e04c8215293e06da21dd58f08e9108620c875a882f20b4326865a8823179457343cd82521e042e885d51105062e0c583cc87eb1d3447343ef8dca39821f3c56d0aca527c3ce43d79a7e0f5a1efc217000e1c44a4f88c287af02d40d743d190520fe21e5c8e301de20e2155c24300c50976131825d0ada17d41e080c682d305c4394410ba2ba0a7c04c40618b3e0024304816908ce16742cb80610d9a042c454426d824a0dba0b4c59d0b2e09b2030c59f001216742cb86cd0b3e00ec1e585b108d6119c15683d70b2e16742cf83cb08d6119c1e883df055a08042b3806102d206d2030c20107764bb400f806100ca0594078819b05561d3c69643df855a00ec2b383df28f60b4c3a143df855a16c401d86cd07af32fc3f3845687a3165c1e443cb8c12167c2ce85970bfe119c01d86cd197e1f9c5818d03197633fc1cb88c086df00ec420419386de064a1e4c24b00dd07de9aa95431945049e0fb86770686326a015c06300dd006e00d802b024d078e89b888103c60b421e3c2d105a600942d1438b8cfa0a9a1bcc74f0af10db6316850086b308ec0314357895a35e21a9c0990632132218ec53303690c262128008860f018406742e788460022171c46300110b66ac684ec859b14cc39842818bf2098209cc13906a1087e3c0821f06b20a0215ac3e70f190abe23890fc85430a1c39c414f8e3e1c540a74183977e060a143c5b726d109fe3be863884e30c5c053809084ab04b43b1410389ae040a11fc6ff0e0249aa11ad2630dfa4992119c58b0b0649a2115c5190bee1ca210fc74f0eae1caa0f6cf0d267d07ae20b92d483bf11342b9809283131bbc0c441d78dc644820d9c1290afa1ffa0c4d4b12a85029e053836d0b4620720c1cae3178104ee3aa874b0bd904760c5811c8107062c04181f515e1043e0f687da8107062c08e8b5c80e71dc42a6404f861e44da004c0230012013c11d80730306020c0878683083a14dc09d84531025043e2ce8ec729ee19b43918717021d060e217804e82cf06248a385892485051e8f29152825b38cc34340858e060962039c04f085e01cc04187230f0d020e004804f085e021401d914f24be1d0c180952f218501ce027842f00120214041823f00461ea40968349069611ac22984671b421ff40a384a30fe64c64039412d8f52013c2178009010a17fc197846b08a6119ca7387b106f604b41a283ab0e72128c3f9931904a904b6a738351025a123c092952f0366045a096c5cd05a60d8c08b410f8ae6190453388cf03a25242055c2e3216901ce2ff832f00e60dec087947c80e71ea41978073021a049433882e701564edc45540ab8942126c0648c8119f21f041ad863880e706d4262404f81561674027812d030619b432085730e421c8c004802302ce0d1401d933b00e648fc918925924a60b34256930e83071c3438b859d0012008c2ec86ab0cc610d401d8ea50431059e096804f01560d442ce94f70e464e340a8c1250c49053e30385da825b013c05587170e46167420c86bd0cda18f4320812d11d213b41a8831b09d104b61ed88eb09d902ae004804f015617640a784351a621a0c340812d0489053e02780ab0f0200241a583490bb20cbc27586b108ce00ec0a78125048a) (ReplayFast.packedGroup 6 0x9ae02c859d04d60bf40ac8d6100b23ee4275957085fb09ac22981591ac201647dc84d31b1a14ec29c86f30e420e246ce88070a4a34ac2cd886884d701642ce81591ac214fc29d853d1b2a1624412878b1062213c2488dad092615742ab86311af6003421f821129ee56242068d912b0219bc35a86e5092a36320accd9902b209aa0cbc53b0a7212ec020858d10d505660ac8d9d05fa36341ec8d890976065a1ecc53f084e34ac231844f081236a46c88835107e53ea17ec4191b3105660ac84611b1105660208d9902b209ae2168da282b3161c23384511b5205646c8419787b2398a02cc26b032e0164140c4231b3109ae232819780b2065c2aa826b0502362479f84bd1ba2384c17e8d711e1d0f46a7d8f32850309ac2aa80590502065a135c55509fa12cc01b859f0b2e09ac22a83d11f5e16547bc43d1832e16441fc882b10da2094418826b0a7614e41e885251efe1bfca938f291a423a122cbc55509fa12cc01b859f032e16942d185af08aa10642cb45af84d6065c7af83d11ecd169613581971bce0f446f844fd8aaa016413581971b123d2c79f94e108aa3cca259c4b31a7a10bc79d44b38aaa065c25984b92b3210bc6a744b38966155413584fd1f5e38bc02185950b4913f627e8e29085e34ca27ec26b032e010c1e88d59085e3e8a259c1970b22155402c826b1b52367425c84fd2a050a0625c84b3050236747c585a98092556a2d2c4551ef10f462c883d08b4705b49a7933c8b3f065c2c8805904d636a46ce83d187a2540a2cdc78b02d9165e13581971f46378c7ba8041097e1656ad994fa8aab0164135819708d211446d48d891b2253ec4188825267a15546b045899af2359a2aac0591ace01641358da9051256ec6c1446f80763a5a1fec53f0a7a0ff202cc26b08de0164211842d083210bc7a58f2f1e8a34f46d88e9680b309ac7d1846f0a7e14f42aa85890b1610942138f631aa601642038835107e38142278f7a8b170a2c70945898826106c7a2455588de3cec20984271eb6352c6d88ea688df11bc2aa44a187b24e22237c46f032e1644abc803d04d616247bf8f67094212e42288fae8b131644abc803d27122094415878b10da53e47a984512a3e3d7a2aac46f007a09ac2aa842d085e3d8c7da8d5327124d3c0b64555832e1644abc85550b0b14fc29c8cd688df065c2c89579083211bc0cb8555ab3211447ba446f832e1644abc803d04d6391c4158fa31eea21b4a8184511f3109ae0cb846308de16442ff853f0a72114c233803b04d655e47bc84b919ad150641a883f08a653ac799446f9e76065c29e842d083210bc7a28f2f1a7a161423782e71ddd144e3ea94f88943391c1ecd34f29f10e2629d85390a6233c2140c4b9097e379a135c7470a7e06fc0e5873b0a722bec9c58ce2832f00ec75d416d8a7e14f4a63415987ee20eca7d414b88ba361c15340e782da0e840d840d587b256fc6a14077807601dc5a380d518ae2d1c03b832f01ce16c45d38113024a2b1c0fa80b307320ef41d18c4502b606343e3887327c63152073c5890f0a01dc19793d1174e316c62b8c551cb62b1a06ac33d189101de62a85890aaa31245a3807709d6314409880d5158a2fac2c5826a81ab162406a8ba7117e2faa06ac50f168e31440988ac70a42145462d8c530dc6533414080b3029631141c490d880ef31542c4855518921e145a38ac7020e16540738ba7189e315c03b852118b6044c06a87e317d631441a5854080ef183c56380c318aa14e42aa8c49168e07d42c48693135226b4a018d270db246cc701887110ee21f42e185ab0b0601e403b88450f5a3e9c2e59437292a3104444808f02b22c62073c5890aaa31243c294070b2e143c2aa8c490402162462a8595158e2d1c0fa8107074e316c2898c531ca605bc62b8603189e1a7c0508197015a10dc1ff81af0a1622acaaa848f01ce1a743ab8475094210d22cbcc550aaa3124563859706f60e9c62d941b18ad165e2c4855513f631222cac77b18ad162e45f85888aab032462a40d58f02170c21885cf0bb2196469380d500de15542878b7d1a6d16262c48c4918ae2b1c2c5847718a9162e2c48c49067e31622c4cc59168e0d0401d8beb18aa2d1c62c85892446108c216841909da10bc90f92272442131c8218ff08b130d141608c40851f0a3c5b84331867a0cc45a7455f8abe33fa2b7c03b0c0646ca25bc36306a512be07d82390af617942fe4487896e15bc86084af090d16068aa8579860249aa1afd35906be056c5e745598ab245722b7c4b7096212f492b4339982e30946058939156505160a281490671104609283bc800f001c208423f800e08fa244c0070911121600384848ab3001c2ac4457800e115a22fc00708bd053e003814e843f001c10f4353800e0d4a138c00704e1064e0038192814f001c0534103800e040a16dc00705b50d9e00383668433001c10c4459800e11622b3c0071185155600386f88a97001c42d4543800e203a27ac0070b2913260038622857b001c15e44c3800e207209dc0070275019e00380668943001c2f34497800e1d7a091c0070245095e003825680d3001c034420d800e083224ac00709e908560038214891b001c2644439800e125a215c0070929102e003848c878b001c21c409d800e02721e0c00707890816003820482cb001c0b240c7800e)) (q (ReplayFast.packedGroup 6 0xb741778de31dae4d4c78e408981fe042417a82dd1b8500f613580e9000e10647ce8e29007a3e1c04484ad01c902267c380890006378a01ec007007a16a46f1403d800e00f4459882505d24c8476b93550c260c2c6fa8e5481d300040a080e91a950506000842f083a3d6a074c4191a81022625a94231165002e2328f2e800b11a47af40038b0e00dc1fc88270f1e20ac4368825109e001c05687470a7606fc0e5873b0a7a14e401d8e9f0926124400680e90aae56849a892f92ad217240bd938b0a4e0a2479040018002000c01d8eae800753e40058005000e1154001403d89760392005c001007a3d140c894f8800300f40008159107a20cc0aa4001800e1154002800100073dd441a883f0a7e14ec0018551087d000600384550a7e14ec29e816d080e101400580010a9e0fdc4128831088210c46a24005800a0224003814108aa3dba0a0c005011200f479b8007028211ac7c841418a7e14f42c694fb000620c420388252799022601e8089028234f40b68191906a20fc0acc00708d611541e88f4a8283022401e800708d611547a58f3329f620f441994f908663d12044c0890b0e0504a7c408981121e2c4128d6b1c6a370402c4141800e1e2c00188251ad6115470f403d88ca001a002c00708ca001401e81411ba100f601e94e310a220cc0028154807b00140038141007a12c40ac418788d2001a0a0c0051e76050407b8851106605b42178d3c8283043476480fd028105662348f3e82ab53e417e8f448283001c426803d800e11946e84005800e0014256803d01cb11a47cc403d800a12b401e80f710a220cc044403d807a05b43c588251c96001c23480591f563b6c2cc86b929ed00f6217800708d2353a002c005104a1e2c01e40058a7614f40028851106600f60b694f9007a0226217842d02b100f66a584311f39001e01e853f0a722f245b485850076001c08a8dbc807b14e429f853b19c2001c044845108a61984072805919ae05040aa8de7095a37746f1849d0a6e375401e842d1bd5055629c853f19ae14ec670866101ca016425d84b51f163e6424e85371ebe10b401e8faa8283001c0728df109763eba044c53b0a7214fc670816f01ca0fc402c85310a5e141c7218474800f022402c81910c824edc0c38007021a03941f8853f0a72335c5128ce70282055439c84750a1632642ff859d10ae539c37581c517924c2c3bb41c5837e1cec19b41558a7214fc66b81870e8207140df873b0a5e0e745e441418a7214fc66b80590c8219443a081c5037e1cec0b781551792081464c408980b2064432093b7030e001c08680e507e214fc29c86e307d614b40ec815508ea56242ce88570e2e181c04481290ec215ec19682192986050463a4191800e061c07283f100b2064470b850508ea18fc6d04191830e001ca2b852f0712061c296850f021a016432887410a7e07140df873b0a7207240c887cb118e1c1c67341c9830e14bc2968539070d001e29f853919c60a0420c8661081e001c63a853b19c21124512810d00b22da4104867b19ce0ccc77f81c9195e0d2c60c41c983920e4c13f42818a7214fc0038c750a763384228844908962894330810d01ca0fc402c8141060a19045b482090d061cf456f80470869082629c853f19ca016432881bf0e76320a0a0c0590ca214fc0df873b0a7213ac5b48c8319c9001e3308007050238ca003c4530cc20504533800704120a1c79285751d6a09e473342098a7e14e429d8ce100b219840a0838d0a064cfc66b825704110e36aa38dce860b0164328853b037e1cec29c84e110ca138c3aa81d90a12342c6418b7e840b0e349b7414188a201643f09589040a190c9db9557050204b420d814127b20b0c108810d0ca214fc39d85390b0a11246718afb04123e9c33d8caf19ce0afc1c9934510361fdc5b4833d0609082629c853f0e8a06fc0e4873b19ca08245b442818e8a14fc0df81c90e7614e42758ce516d208242c24205aa86061e29f853b0a72338201ec00701ca00f4250411b827655fc10a8ec681cb08140c386610236374402c86510e8a14fc29d81bf03961cec29c8ce102de2bec29781b5035e338c1bd8b69040232bc15f9345103e1ebc07281491e7622dcacd411b9ba214fc29c8bc90a7e14e408d4187840a061c140850f1bda016420984230cc21684273428188c2001c717846305163eba0c3c00708c20a041c4818700763aaa1c4c53f0a722f22140c281089e3764a75883d106605b42098dd48503109c2118d4a8237046c66b4205800e0814135c41308dd081602c853f0a7614e41028f2f0846113c2308ce10cc21ce47199589193231d41628ecc840b081413582fd050215047a542fd82da10c469e4281840a162a135c2051e8a53e441a883f29d63ccc3c588890b56114c74d8f4a840b14fc29c8463089e10942138ce302b220d441f94eb1ef63dfc3108e9c82b353e40b68d52800f001c1408d88800b12442498553000a0fe207bc63b01ee1262003cd99000e36a42c6842d1b4635dc310815928b253e20acd53f1b3210b46d18e4b104a1e2c0b684191b19001e0ac8d6100b2167413582fd0e421c3439187171b3a04a42568d951f721904aaf84d51b1a001c10280fb1b4635b42c383fd0006114c6c842fd84d601642ce81591ac210b46d184671b3a12b46ca86412ae2557c34985131b19) (q (ReplayFast.packedGroup 6 0xfc85d403d817e13d201bc59305ca02ac84440158a66005200dd3b1091e53fa00ac037003600549c687a5108100de01e8037002a006c0038731074a01349ed8d3706ba13da026c425084e092a01ec03d0dca0e943ff87b0807b006c9c687a5002a00dc0118463048222f43f3930f2462181c38f819b03421c542b385bd0245006e00a803700360884120401b802a00dc1208015003600dc01e85d90d4500f600d829d0a6634dc00a938d169a11ac80c401b803614cc00a8037295e08849ed8265074a1f2200dc533002a00dc01e801b0f0217640b4401b807a006c9c68b4d009a069c00a8712809b4e345a680150a6600dc02688fd108246ac98c865d253d01363b48177263100f69c6803d169a005400d83a50e3e12340118609029e13b49a0403d8036125c01187aa8037005429980370e6209943d885d90d91005602c82e3009a00f400d8015006e4e342998d3700ce01a60e993830551019e0d7938301d50166026801b271a0d443d282e3074a00f400a802726660c6418b931300360b62026c03d002a0c7201ec015271a01641d281ad009a4ccc01e931908ca171201ec059074a013401e8471035a006c00a8037271a11940f5868908aa019c20d841d059d019e999848707e6209499083ed00ce4c042df4067842e2324148933301360c1c122842d01b900f602c801b002a4e340338351062e00f202cc4710599013e05b81388037006c173804f020a006a027c5d9006d006e01b8023003617542e886af0a660b6a026c015007b00ec013401b8076006c3588781007a00dc1a4804d05a2123410f85bb020234dc0d2804e809b0054013403d8dca4dfa00dcd310a664f6a00ac03700460b8c02c8015003600f4698401b85c60b341d28533000e002c171938d06a2005402c8037009a006c11d823d06a209147fd87a5062a1d0a00ad38d010a0d4400a869d09da10546e7401585c614cc9c6808506a20b340cd81a1074a0164003802308ea021c00a801f00d2556c45c8c6f03bd021e17182cd0a66001c2178475271a02141a8819b034200dc2168ffb1772024405280ce810b0b8c2998007084611d43c0848f0455016644983f4807b0f342ea85d10d5e06ac16d4037807a00dc9c68059010a021c1d281a70342066c38f8715092e152c0518063012201bc26c80e501e23c6c191848481cb406439984c90715028e04383a5010a00dc01e871f0a96069c02c938d03c202340a59018811b028c078408780b22242042c085007a1d7402c8037271a0e940d3806300de226c80c82a7085a1b2202cc037271a01643ae874f0eae021c1d281a7034206ac0cd808d03c2039414f81e10eba0d341aa832d01fa024c99986310d26001401d86f32ad60f4c1e587cf281103960af84c8811b00dc0d0803d015e55ac004408780b20216299818e80b34e341aa8781006e0d3430c86e50a9600f4342849700b207440cf832d04b20214116824c80b300f4304938d06aa1e0401b834d0c321b942a5803d0d0a102c24b802303660164236832d010a078409e8049016e021a02cc22d08e2021201ec037271a001c01e82cd034206ac69b9137069a0d5430c87810ab20c6c02c403d859a00dc0d593db074a001c9c691370e264eb415387810d921b2c2148474806f00ec420803b271a0d34074808d271a0d5401b803d034a068c18487811a6e1ca402c9136807b02349c68355006e1abc01e87810046039432c804f8e5202640d6804e81cb0c24046403da71a0d543c0803703b2074401e87270e2a06bc1578008807b02349c683550f02008c32c803c811b00ec420938d011a1e041aa40bd85360832046c0bd01ca00ec01b83a5271a02342998ded01ee05043ae8ee90656221c1738d30828303c4012801f0e2a125c30c8f1b078a181415381f081ef14cc04680e5007600dc69b872901d20162046c0bd01ca00ec0a38063006e1c2c002830b00760e947df802701d20c0426d9333204244c47ee82070b5a45340468057056a539205ec0e5007600dc1d2938d034606b405e80e9804e0c5442040bd815a00ec1bd80e91a6e1ca436986e306fe0a9401388410f2e0b0c0c980bd01ee2abc6028c11181a094c5f440f781ee30cc61a8c090fb22fc207bc03b1f66205c40480f72a9e2ab207bc29726b22fb2074c03b08e22102072c03b271a0d344204089807643148a8830124c901663aa815702160aa201ec5330e5100de13a938d1dc5003e470858f25fd003603785d90791002e23a93ad226d001e0d38482800b00ec21e40038b56470a000c0030836000470c8001000e001400080031eb6016435c859900161cdc7ab400b80023d6c001800708ca3cbc02c86b90b320d5c412884f01ee53dc76640038002001c007800b0002003c70c8f6301d2001c0068dd5009211a47af955b000612b47ab400d801a00040078e191eb601640c38f5f05f6356c78986f30e46065c7b3400d8002003c00380050002003c7798e19001a0bd46ea400d8002003c0068ef301fe00040078e19000e0bbc9a88f12801b00040078f63001a03a2007c03d01d2001c135808908323e74072800d800e115401b853f0a7614f40a084ad1166209441788271062213c3d1878f09261244007800d0aba155c03f8447274e0d0477b414180763a7a044c089083238a2044c03d0112106477f4089800e0164044853705ea) (ReplayFast.packedGroup 6 0x2400d802100be00f416a81f7017900f601e8063255231a489b403d807a0d14031403d91020ea2010c01b0eba190c00694a1015600f421a83c90042091402e8317110e190c00694a1007a0f2400d875d015610d4010824500ba0c5c1e7805f061e045a02ecdb507460d3a010c3150c264f3c79184e48037190c00694a1007a1c6c388801f00360f2418c835307460d4200dc063003e190c00694a100420c6400d40218e460082006c71b0e461c440068231004302946da400d8e461c6c33282110c861c44392803d0156003434985e500ba00ec05f81e500ca10d401093cf0616059c14187a104de0612032c64306ca1c9401e87230cca084438880ab001a179405f812b21620174280805f1b6a05d405c400d8c86019435d80630019008616a802126aa3c8c7d08211086a12542bd81dd11ae17f2055c723015502fe0849333025a0a84254405d8c860d8c02e8025041d02f601280b99bd211d201ec7230156017c321872508ea02e42b2803d05aa07dc012844c807b02ac02f872508ea2204392871b0c860b5caef803c81731c9402f80ab08ea190c38d8711042202e416a81f7004a37a422b40b98156017c39284750c8619b402f864306ca1c9438d84eb094e04ac01e88812b0502ae211871b0c86029416987110b4202ac118866c8157109432180a505a6168438d80090422179419a866d1f4e080a052c36300be44da032c5d92941017e02f866508ca0024032886725f2190c16a83a306c602b4392871b06f6029418a832107be510401d8339001e12a422a8738814b19942cc886725f2190c16a83a306c602b4392871b06f6029400f82a506ce1a3c3d282432766003c19c40a58b32219c3ae90d306e20a8c02281e1048a221a02fc4650c8600240328867126e0e8c1b287250e361c441bd803b08aa190c10882d50cda08c42f292f90e722e3c00780a5063e017a052c0ad014a018c2808240814b52fc19c40658012190c43382d680bf080c21c403d804a113441b856502e5006e1908242802b0a4408385e48013006c01e827d00124e34031803d00de0d5400a801b0046198c33286ab074a007c2f287f910a500f69c680090036005401e83a51dc610b403180230832108c02f86930cca198c2a185e50ff206f414187a1130e1d6202fd37d054e48a48a192270332488490f87092ace027c0d381a31a7e017c346856d017246fc6da82f3017900f69c680091dc64e3400a800926fa006c01e82a7056100f600d8781007a14cc1f7403d80124e3400a937d00361e049b08519192214cc8a882ef2449006e00a87230e1a1c5c390800900464e3423581b5261600f41a683550c3215ac279867b2aaa006c85295892a8100f600a87230e4211ac0da800900c616743868717004601bc22b848f0bd600f423f94ff04b100f600a872308d600249c682a704a1005e84490c905120ef2004c0a5002a005c3918721260e02ac004875d0e66005400b87210e4606d4004938d00790166121824b00ca08e201ec63d0eba1674386871700b200f43369555048608c411c405980461aac2de83508013005400b87230e4202ac9d8930b271a00ec05f86410cc637ec02c84ed09d2107c20a8008817f005400b870d0e2e026401d842b0e461c840da80ab27625624985859d00464e342bd86150b72090c122954106a21af4aae8c6f00b102ae00a80170e461c8498581b50b3a008c2f880ab0c861f8407e826904b6037cab585b900120caa055c0170be247fc2478262814b11ac00b40a39b6a00da04dc43b226d0006000814480d300041db406780021f4a025c00101a5010e00081cc805f00043cc401f8e361c4404c4017807600bc2998043002a008c9c680670096005c00f80250136027c9d681b50e0a14c438d871124f60f0401e8069042a4c4a034d49f0cda097c2d080692552003c4478708813702dc89b404b80ce00ec017853300860054011938d013644dc3ca871b0e2200f404c804b014606dc2d08665037a02940cc83530476100442940a5969a105c34784ed0ac5028e22a85fc8137019c0178043002a098c370949f0f020854118848d010f00ec31940678a66010c00a938d23fe4ec41d283ef0ed6220404f8781293e098403494c1169a0ac2017c533008600549c6848f005e019ca4f808504c60984034876a810b44dc0d3879480cf005401187810cca1aac12b83ef04ba1c443ca4059a4b23244918404f911a4962017d5550a6600bc1138795033e05fc3b59315048100be247801500864e341d2871b0e22069c0d08099007a44dc0258243262a02bc017404d84fa069c989404b8496091412b86668087010c01d85331dea012c212842d08ea4eb492e905304f24782025c5331dea0de4021842d016e012c4294043809e0134021824b008a090c3a7875d271a3c949d881990f2a2d340d192a9016e0cd433a404f80861d7445e958a809b010c12185331dea3ba489b40438a663bd40219137275a3ba423a84270489012e3a7875d02163ba472240438a661d5c3ae801500464e341bc8ef5034e068c021861707ae13cc1a88ffb044201147d688b9266619a4276885280870de40d1819d00960914021827680973bd41bc81a30e9e0cd40ce81a7002a00ec9c6804502ca10e402583510d7a18ca025c0230692013a021c2451772027423c403f807e012c8a3403f8086)))) (q (q (ReplayFast.packedGroup 6 0x1e406080d900b5030601d80e28127070c0e3814d01a20634466837b070a143c28a8c0706ea3082039c3c316b21a4c7a7807728f6146c9f188750f7a053403c803b00b7430c21684190846431c85e88f52175009609283c316b200045e8811300b604041998c2318f251ec03b84c50c22033c0928bd107862d64089805b0202308c1998c7928f601dc06083b90d0a33ac09887850fd6010c0ad815d193a33c401293570bb20dccad89457038217cc5c3861a8097012c0b38c2280b70d2c611404b8142012c02d85451731016e02580a10a8a0494090813e80970004050800d06f6012c1d1805b2876059c1b6405b97ae506c301850f00e601ea025c1250096059c5cc404b81260f0c5ac80cd06f600043bd83c316b2056c089832500b6143c025816717f1012e1e18b5902260dec199812f058a0404025834b216a07dc61040cd98ce044c19981010696301a049c34709d60f72006c00101422bfc550800d02ee2c12006c00d0746028455081250f6604fa006c0a115c22a8409287b3070a0ef401d80930f6e577410b800d01d1024e1e18b5915ae0ccc049834b15650286050813700020f0c5ac81f5040203341d3953b000200ec6148603201a305a066c7c30696002461486030736506c74c850f019a308209bc8bf1845028645f8ab280e71ce421b80a1178d0006062807317a62c04059803b03de33e40008cb9072a1dfc9a2881f0f96122c0c681c31d7d00060bf8d0119f2065c0398bd3160202cc0f7834b03362dcc0ce8077077203040b38ced026205ac0928399026e0ef400083a3032906760cb834b00e605ac5b9947b066631ea0cdcb7300e61fba0bfccf900e62f4c0bf8b00832f33e467f803b0336065c65c419b80e62dcc092848b06820b040cd810080e72dcc67c819d0012067c67f80730abe19ac01d8341245501ce0cf8cff160207d40048d0100e621d43b880c5068a0c4c63d419f917e03120ceccb9067a002468083931ed1066e1a28c7a832f33fc5b9834316e62c040fd8cff1a72207c43c931f19f104de5b98b0103fa05343df87ad007604da0cac15b193d05ae092848b0201059e2ec834b0c6d04de580937119b104a639c94470751043e0b586e504cd02ee08784730175045e3868166812704943d98100803b0b8c08b801d26ce1e14763836f003a0f549b38785022e35c409281ab055a3b1c3d4803b0125007600e82010249007601581d3022e0dbc04b859d1d8e04ec00e87851f4e016208bc00910b209b2049c0931081042622d8116812f17647638097004604dc184885908c60424094861500761904321800f082e1b3a094c5d91d8e1c5c27a41098bb2055476340c5984a2cfc08480c517fe04bc19995a51869031661a8b3f0212309426b887d1042544460888730f8e147455d839b018a11f40ca8c0902f604a45cf41958a4602cc0ca4109987a002459f8c25173e042460893ed1869042661e819700122e7c59f83990211065e0048b9f184a30d428f8abb06f60e8c60483bb0a8d05fe290817e83270d0c656416f8c1e1dec586413f87320ef2038c82300e104a61d08fea8243208c09040eb8d3201da066c20102de13fc00381b0816f404c82d84bf209d013693480eb218d001e003846b0099001e05b84ed08ca02dc23886bd000e1b140d381290352067c024842f08aa1294066803b046a0f2c61440cd8692091424480cd0f2902de024813f033e02dc163413f809254bc275819109d6069c094819f00920f6c3a6874f1c1204fcaad82d883233a041a84093812604120c7ccf919ae3dac65b41678f02059a0acc38502b1062600d8d1c804b00940dc40a783b6029a081c1e1020505e60bc8188828f00ec0a34187865e0e2a0a7c609029d06160f0823e814f073c053410383a2040a0bdc17b186d05fe2a48e5103861e44439417b82f62e840bf851f184d05fe61d817b17424d3455e417b987605ec55e94df1189031632f80c482f7002461f4177873e07cc29086030ade1cfcae94175813e2a5a0b9c3ab00120ea20b6c46b11f104161c0810505c2455a0b4ccf9057e32da0b3c66508fd02663c087ab01310596092800903a9057e2958df482b3056c52240e981d216fa0abc643003619ba0aac0090249019e09280091ab501563cd88b280a7014c02a8066826f1c8409b8ec6829741f49e583ca828b16e45be40fd8e1a03f209ec1251aaa040209cc5330e4e1c8413d412d85ba486207cd15500fb0bac90c406d80da01f418f842d0836095203ec42d025a01f407c932f0bb21c4c04b84fa81f34cbc09c80f9027905063d98d55057e122a09cc84d265e04f203ec5b500da08dc18f932f027201f409ec03b0d1901f6031932f024a002403e41398b6a01b411b831f025b4cbc01d83808247066c0d0809082131fbc20841078d8623ba082c2f705fd040601d90b681fb1c5c04c40e78402039a07bc6ab003e198c33285e48147028c13a40eb897e490a072d26b0d36499a06fc0090cd503765a183431829034e38787190131033e14c82170f6d02fe5cf8b97153223445ce40bd81fa388a05cc8650c824d22055c8230ab62c72026c04d2625029601d926b04e647a2032c84f0ac1017e01d84dc809b0134a5b885280bb01745ca8385180901761c888de807b044c1c883bc80434c0446a401b8c86003410887250e361c8c1f394a10156) (ReplayFast.packedGroup 6 0x8e0118781004a003411880e30046009410a825710bd00963328663000a008c3c0802d0a1e1cbc006801516d6009426086630cca0004012802d0a1e003400a8077000a00245758511195a093ca1b8d43086e0ffc05c81d6805b00343318665002a2dac000802d005e0094a1d849e805f00b4006800100122a845de8e5917a100b6006800907320e3c5de40238dca00340048023009e2372011c0090e22104400680090046202440b86e50e2201cc016814129f9008e388800d001200f437287110012008c016c12502b9008e0048665028e1b8c37287110da61d543c0804f00460cbc7b44023824a0ef4017835f005a008c2868b4e805f2d540898bb480470b0c16f8327005e08a4117802308bd00f665b8bd1024a00f45b8404f86fa0e445da402d82b22d2c5e740298eba033200ec1d10309005e01d8016800b0b8c00e803b00521ea4231802d009e11ac216842f0832114c233907d0796052c9db81030e72131c27585170f6222f40bd800501e2023409184ca809f007420c8001005200ec00e85ff085a10bc02792f705962acc61188d1182d013e01d802900a2114c00e842f085a11ac000835b08c60b8c2ff807b009e33f40888cd719f63b74307952919e213b444f86d503da01a463c404f800217fc030804f03f22d62027c5ff0002018422982e3201a33746568177178e3b749d4804f19a901860ff8ca9201a0e5c66e40518052119c229801d085a000401687a900760b8c2ff84eb001a00940b880832242403466a8cdd0bba32b2016c59d023500a6030802d05c604e401d8463001200742ff846b085a10bc20c807b022202cc5888afb0c1e01440148af1072a1cd203dc5ff209e415c7e1813320a1018601680090bfe2a8c5ee807b17822f2447d83e8805b018403d803b001200b41bb8bc2805b00ec00e842d0012018403d8ae90c0e17fc80684df17762a7c0168477067e2f2a03dc2e3027200ec2318009003a21642d99375001a2c8c09a842109d90186235801d0076018400081f305c617fc03d9499001a13b40a7860d02c501ee00e85ff03e600ec0308001201a181c1718af901663d3c8258077085a00b4098406185c604e423180090a3e192c82a80b300a22a1c08a81252189014600482e310b24dd2027c37b1d31007601d846708c6014400e804f0fce15dc07f829505c601bc04b83c8803b014423582e30bfe0004030807b0ede02642e19053003a18a4451887902221dec574854c813332fc5818bd50166414a03dc2e300de10c408c406180c2007423582e3082e047a030c2e3005604ec171809721620264401405188d600240308108805b0b8c304811702a5008e35486b5024a014401180eb005a07545c38535018e186c9ab402380a21aa435e8419085a13ac03d8665004501ee09284510a6a04fc06383b12b81014609286a90d6a1af420c842d028a014401181d509a2034a011c66302a2008c00a85c1044a00ec22e80c1027901460a28125084610bc20c842d0d2601ec0a68051017e198c09286a90d6a1af43d280bb042a1cbc07d93691e4a055c27c847503b224dc194815a81771c44371810f0176037c654807280a31a4c2168419085e108c35e86b5028a01ec09286a90e461c3402880fc829b03ac349814c80f7049433780eb0c82031c0bc807b029b441487d8fd5130e446a0a2c1250d6a167433280d281d71ecc0398d5501d60acc65482f10191034e069813f80e635543d9848b028232a4178847681a70ec409f83bc817f049435e8423085e10b43288144805b1aa400481250d7a1944211842f085a126c09c80d3029a00b405f414d9e4a1e520a2c247017f00ec05590c9218e3f2c85d84cd21410146217842d0e5e17fc0a2846b0f4a091c02880be81731a0c317814d09d607649ee850b017105766aa88dd0779016e02a91cc8047008c02d41178046045a04cc023013103de01180f682b7008c25741538046194a0a7c023029d05460118152829b008c32a4147804615f209fc267021e1cba09bcd3f0bea0aea03cc0790bdd04c666d819316c5047e80c871306c20942020c041023e1ed44158e6307f6499a08cccbf0d9a05ea074c3e127e63a82071c33116b20ccc63540df8306479a06cc5ff044d01561858054819f16840ab4005800a1a6c0a340cd8e9a135415e40c7875a0a4c1de40c388ba1d74ad585b9030d03060648125020201ce039828e81771cbc08783bc8143180c61c4093912e169a043cd6f1b5900be017832680f321049a9810480e7046443d405b8cc60054063404b885a016c02586bb0b3253dc0a8406da0ba422202dc6bb085a16640c4804b024a021a025c6bb01bd00be0368328804b003465b838f0002003465b877d15fe05a45b8833d0316207c425881703f60ecc51c8a3b0d260094098818f19ae183c1f489390186133c6a1847b0806160c0478031005e1f7444488310f12058422240258002003465b877d15fe05a40c5881f10961a4c0c78cd707d2133c6a185830ec9003600683c316b2028405d80010096009402d8bcd17324f8c438937310ea20043bd83c316b20d2c0398baf06664cd4a9e807500f1016e05083c316b202ec006804b004a0494089805a80f3085c1244073a8f61edc03b82170c220adc14c405b800201cc3bd83c316b21a4c9f1887510e621dc3de87c70f5a024c60f8131029a)) (q (ReplayFast.packedGroup 6 0xa6add80d8804700c401d82330bfe013483e8ce9004602dc14687fb0c5600e425f90b5041618d422890bf0052177c85e85ab01d100e62ff8031007633a401180b7051a1fec315901d085e41f4026823321763fcc906820b0c6a03b422880b7007248ec01483e50bbe023c33f9238806f1a5c25f86ec806317fc2b8402f800a4c4a010d1410516412200fc4232625006e5bb86030001002601d801f021a006c017801f00360024232803b021a00c4016845508d2009c8a3881922a20ed499e914d00ca2092004c01f003600ec0868275003e043401d801b005a0be40189143003e0024055801b003e0434004803b004e44dc01e8881266215cc023401b8012006c01084630f2a05d411340218076007c086801b006e013c0048021228645148a382e3009608743cf88ad0572219c7ee8b171a3e0c2c0af9126804300ec00f810d003600dc027801500120bec90e82e300961e5411382b910ce0084ac187830dca05b200dc03b003e013c08680090de61c9400d87230d1a12ac02585690b060104109828b04e60ba490a91d71d16412415c817510ce3fbc34a88a1097620ac4368455241e014429484ef09e249ec9084051914220bc3d18113030205f4040805300fd0106004804110ce1c9401d91510036450400f810d009e1a3402585690e221bcc22a846522961a542f484bb104a20ac427886d012a453493d84ef02520e0c2944041803e006c01d914101da1c948a8810d009e1a340258723002a194400491372042448ca4f80b500a219b42d086ed08ea0c3425d80410fea0e8c07a8bbd0322049c5e640518e4a043489191510036450438d86f3078219048a6812b0962021c278914b015237a2027c2df05e20bd48a2801b2281007e0048125003e00ec080804f21120b7417790b500360ef2027c36f003f002401d82e302aa004c00f804f10ce4224013801704e601ac854933106c61e0c09b404f85c61a5a014c4192039007e17181550d2e055401d82e3009e0ef400d90b50e4a4314009804b218e0024433908904e642a415c809f02ea3f2c85d8455217e0b2486086510076430c266802921422a0c00f404f86f6005a024c0490012013c19e8cd1050a0ccc646947b18ca344c7a78d14809f0cbc0048d23009e0cf4665404f865e348c0248009067a013c60a85d9199e4f8c438887726e61eb40288075084e10bc20e80e1247e496c42e924880a3176466794a9049252ec626404f867a00241978d2311fd01260048b1b0012012457b8b15009e0322024c0090091013e004833d15ed012645f8abe808f0d141694007824a001c01ac06700960b8c0289137044e049400481a1091e5554335816522ba1adc355825704c2042c5419539015e1164122956b21222a9a018c301005900be1718840805b00b40138275108200bc171801322ae0a2c82d846908aa41f4052837f014e18ac2858223184100be420915704ea009c17180130516416c17180a501960d8c018402d90820b8c23287928057004c145802b0ae2019c028904b05ba4122015c013051600ac17b904a80571944009842d2a46017c1458b27044e56ec25180130622079c440862b017a413c1e380ef00aa40d2009d25d22aa004c0158ff7008e00b4935806724520b74a979218805b00ac7fb8013008e00ba015c01322aa013c914802d006a473402b802a805b013c9148049005a03948aa801300a204b202bc1e7025900d692e8075005a013c1259155006a499c0bd8057249616ac77084232489015e7ef925c809f013c92e402ba48a012482c802d22aa499c015830280a32204ac4404f809200b4933801300ce49ac11391372b76498c0279245097203e444080bd00b60f1a027c01300ce49ac8aa81e700f90126009804922aa00cc6b892292a5e191a019c007009235c435f8794805f54bc07c4013805e004c933915500a24322009d0c90b024554864802f05f612ac91a864300ba004c36d83151a3e219c1d0956d24b9004e864804f1fee00cc02b80db248a3e1441293210b8600bc8e682451eca004c6fa405d80ba015c017804f1fee4164440802b0db6473202ec02f21924554180926b0956190c030805d11021b6a030d0c922aa0c0493584ab0c860bec91a802f00ba1b6c18a8d1f24ba55b44338dc701cd017602b80db009e49147fb94db2399015e8aa90c9060249ac17d9235019e12aa028c04b0af1013e217925c80870d141e78f2305a60274a65403d9102078c018c34502e500be8aa90c905ea48a2016c42d24b900ae2d680d101ae00c402b82071d62036c92283e11dc222847b984430eea20949908df5043604bc653889d1146200402191bb01e6022a012c04b085a00aa001c5ad0005008e6b287ed097e02c200ac015009610b401785d900dd0056017802d07920054012802d000a04747d381550076028c00a834b00761aac0128005023a0554011800901ee007c3fc807121124174864402d802a00b42a186bd134500b600a8025000a0de4017800902aa1af401d801b07c60484080908905ba42d200ac005005e00b435e824b02aa0094331866500121e0401e872f042a006c00a80ab0186040201ec02f005a1af4125803b00121c44372805d0a3100b6002802d00761194442402d82aa00940168022805f10bc0048125004a008c213802d807615da012c7250e1e1c843c0816d044d) (q (ReplayFast.packedGroup 5 0xec0048034801b002c01d800d006601e2006c003007609d2001c00b0076004c0018d71002a0034674802d004e1a2431584bf0061003600880150016000c6b88009007619ac0ea86a90d6a006c007800d003a13ac08580b5012256c400c8772803711a40054011802a002c0018d71007611a42bb400d8016000c6b8803b002600c43a884bb0379000e001800b1ae202b401d80130012003401686fb0069003600584690111000e0068011084e10c400f800300c6002c6b8800900761e8400d8568803f018c0058d71001200ec0de86950037190c0218b6c8007002c006841d00220d6401d80031ae2109c01f80091e623b82008c00b001a018c120803b1ae201140088847001635c401d81990d1a1dcc1b18643262a130a006c009001a2184012400d8022005401d801300120f2421a83ff065e19ac000800d0c0632f458280d519b90056232800a802300246ad842d0076004c004953703760312005c009002a19ac008800b044e56ec008c57100221c4c00f80150076004c0048697006e00e400d80630292017a008d1370046074c11381e10ab20a7c01d801f005e004c0048029002200842b882ed008e1a5a014c107096d008e01d8021004600f4027802680471c4c01d8013002a00a403180230073002400d80010c06340c19d834318fe32f4a3d81e880470084014801f005e00ec00984330045008600480208053005401c80090082007c017803b002619440144039844e00e402686968017089c00f803b0016004a027c227009b007c01d8013008f56ec005403980be005401d8013001200e40a49521007a004417680418cd615c201ed137044e00244408b6d075e0f1c1008270807300ec0098009003500d60008cdd19fa285c5824031807601b2015c227296e1e52010c66b002b00bc01086bd0056268c1bd86b527a20054216803b002600c412580c50c06028455f8c2917461204a1d4031a26e00bc01086bd0056268c35a93d1002a10b403182ab075e0d8c1b595dd042a0a7402c402b80420054017842d0d7a089c89b87130afe2db410a802b1e4a090a015c187053a030a010c009003e008401d8013005e0034014c42d0045008601780210d8a15c489b82270d2600ec0098b6d0022007c01186350dda009c59395bb1c9e128c049882a804344dc113803b16da0412008c03b0041002e23a85ff2626002c2ff809a801710b40148039001250b42ff803b021a00c437a8503024a10bc04281a10056017c2b89523006a002c71684cd003a2e1ca9b8011224d00c63288023086e002437d8001160a33740b78cfc805317fc37640238bfe1bb40118031097200a401cc5ff0945) (ReplayFast.packedGroup 2 0x5000600ec009800f0c0600340048001000e0efc06240018076004c007860300160002007c00f0007000c217827c801f0034004800f00960da2007c00f001a000c004803b0056001c15893a9049603740248b42801f003c005c00b08ca000c00b803b002611a445882890286451a007c00b015a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34999 : (runProg 6 (evenMask 217) (s34999,get4 s34999 0) p34999).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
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
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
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
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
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
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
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
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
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
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6349 := (m.poolC false [23, 24] [30] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h26 h44 h76 h82 h88 h90 h100 h102 h104 h106
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u86 := (R u22 Z1076 22)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34999 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3575,Z6844,(R u1 Z3 1)⟩,⟨(R u79 Z787 79),Z4510,(R Z7482 u44 44),(R u79 Z787 79)⟩,⟨Z1782,(R Z5245 u20 20),Z1782,Z1782⟩,⟨(R u22 Z2757 22),(R (R Z6178 u82 82) u88 88),(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3767,Z7033,(R (R Z167 u20 20) u36 36)⟩,⟨(R u22 Z1090 22),(R (R Z4736 u72 72) u76 76),Z7622,(R u22 Z1090 22)⟩,⟨Z2084,(R Z5639 u112 112),Z2084,Z2084⟩,⟨(R u127 Z3049 127),Z6340,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4018 u72 72) u103 103),Z7136,(R u65 Z446 65)⟩,⟨(R u26 Z1308 26),(R (R (R Z4886 u72 72) u106 106) u120 120),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2319,(R (R Z5851 u106 106) u120 120),Z2319,Z2319⟩,⟨Z3197,(R Z6476 u44 44),Z3197,Z3197⟩⟩,⟨⟨Z684,(R Z4208 u20 20),(R Z7244 u82 82),Z684⟩,⟨Z1504,(R (R Z5048 u76 76) u120 120),Z1504,Z1504⟩,⟨Z2541,Z6056,Z2541,Z2541⟩,⟨(R u127 Z3291 127),Z6624,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3619,(R (R Z6903 u82 82) u88 88),(R u65 Z25 65)⟩,⟨Z948,(R Z4628 u103 103),(R Z7503 u88 88),Z948⟩,⟨(R u100 Z1853 100),(R (R Z5293 u20 20) u106 106),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2872,(R Z6204 u82 82),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z227 65),Z3830,(R Z7054 u88 88),(R u65 Z227 65)⟩,⟨Z1174,(R (R Z4761 u72 72) u106 106),Z7684,Z1174⟩,⟨Z2128,(R Z5691 u106 106),Z2128,Z2128⟩,⟨(R Z3095 u44 44),(R Z6380 u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4052 u76 76),Z7170,(R (R Z506 u76 76) u90 90)⟩,⟨Z1382,(R Z4910 u76 76),Z1382,Z1382⟩,⟨Z2364,Z5918,Z2364,Z2364⟩,⟨Z3220,Z6519,Z3220,Z3220⟩⟩,⟨⟨Z709,Z4326,(R Z7282 u82 82),Z709⟩,⟨Z1529,(R Z5071 u20 20),Z1529,Z1529⟩,⟨(R u113 Z2575 113),Z6090,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3357,(R Z6682 u44 44),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3666,Z6936,(R u1 Z44 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z4664 u106 106) u120 120),(R Z7527 u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z1893 u38 38),(R Z5436 u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2946 113),(R Z6240 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3875,(R Z7089 u88 88),(R u15 Z308 15)⟩,⟨(R Z1207 u20 20),(R Z4800 u72 72),(R Z7754 u44 44),(R Z1207 u20 20)⟩,⟨(R Z2157 u44 44),(R Z5743 u112 112),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3115,Z6404,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z557 79),(R Z4104 u76 76),(R (R Z7202 u82 82) u88 88),(R u79 Z557 79)⟩,⟨(R u26 Z1410 26),(R (R Z4935 u20 20) u76 76),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5995,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3239 63),Z6556,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4366,(R Z7310 u88 88),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5144 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2645,Z6118,Z2645,Z2645⟩,⟨Z3437,(R Z6714 u82 82),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3722,(R Z6977 u44 44),(R u65 Z115 65)⟩,⟨(R Z1072 u86 86),Z4708,(R Z7561 u88 88),(R Z1072 u86 86)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5506 u120 120),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2986,Z6290,Z2986,Z2986⟩⟩,⟨⟨(R Z376 u40 40),(R (R Z3974 u72 72) u76 76),Z7112,(R Z376 u40 40)⟩,⟨(R u26 Z1292 26),(R (R Z4842 u72 72) u106 106),Z7807,(R u26 Z1292 26)⟩,⟨Z2236,(R (R Z5828 u103 103) u112 112),Z2236,Z2236⟩,⟨(R u127 Z3152 127),Z6442,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4160 u103 103),(R (R Z7222 u44 44) u82 82),(R u15 Z631 15)⟩,⟨Z1471,(R Z5010 u76 76),Z1471,Z1471⟩,⟨(R u49 Z2524 49),Z6031,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3259 127),Z6588,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4464,(R (R Z7406 u44 44) u88 88),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5189 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2707 49),(R Z6150 u44 44),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3506,(R Z6752 u82 82),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3589,(R Z6874 u44 44),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4532,(R Z7489 u88 88),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1788 u36 36),(R (R Z5255 u20 20) u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u102 Z2796 102),(R Z6186 u82 82),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z194,Z3793,(R (R Z7039 u82 82) u88 88),Z194⟩,⟨(R u22 Z1094 22),(R (R (R Z4743 u72 72) u76 76) u103 103),Z7631,(R u22 Z1094 22)⟩,⟨Z2090,(R Z5650 u120 120),Z2090,Z2090⟩,⟨(R u127 Z3057 127),Z6348,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4028 u72 72),(R Z7147 u44 44),(R u65 Z452 65)⟩,⟨(R u26 Z1314 26),(R (R Z4894 u72 72) u112 112),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2344,(R (R Z5863 u112 112) u120 120),Z2344,Z2344⟩,⟨Z3201,Z6490,Z3201,Z3201⟩⟩,⟨⟨Z690,(R (R Z4228 u20 20) u106 106),(R Z7251 u82 82),Z690⟩,⟨(R u22 Z1508 22),(R (R Z5053 u76 76) u112 112),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2545 49),Z6063,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3317,(R Z6656 u44 44),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,(R Z6908 u82 82),(R u65 Z30 65)⟩,⟨Z952,(R (R Z4638 u103 103) u120 120),(R Z7510 u88 88),Z952⟩,⟨(R u100 Z1858 100),(R (R Z5297 u20 20) u106 106),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R Z2882 u40 40),(R (R Z6215 u44 44) u82 82),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u65 Z239 65),Z3847,(R Z7068 u88 88),(R u65 Z239 65)⟩,⟨(R Z1180 u88 88),(R (R Z4769 u20 20) u72 72),Z7696,(R Z1180 u88 88)⟩,⟨(R Z2134 u106 106),(R Z5704 u112 112),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3100,(R (R Z6384 u44 44) u88 88),Z3100,Z3100⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4070 u76 76),(R Z7176 u82 82),(R (R Z510 u90 90) u106 106)⟩,⟨Z1390,(R (R Z4918 u76 76) u120 120),Z1390,Z1390⟩,⟨(R Z2373 u38 38),Z5954,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3224,Z6527,Z3224,Z3224⟩⟩,⟨⟨Z715,(R Z4341 u106 106),(R (R Z7286 u44 44) u82 82),Z715⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5098 u112 112),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2596 49),Z6095,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3392,(R Z6688 u44 44),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3684,(R Z6946 u88 88),(R u65 Z66 65)⟩,⟨(R Z1021 u88 88),(R Z4670 u106 106),(R (R Z7534 u44 44) u88 88),(R Z1021 u88 88)⟩,⟨(R u102 Z1905 102),(R Z5457 u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2955 113),Z6250,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3879,(R Z7093 u88 88),(R u15 Z320 15)⟩,⟨Z1261,(R (R Z4809 u72 72) u112 112),Z7758,Z1261⟩,⟨Z2203,(R Z5748 u112 112),Z2203,Z2203⟩,⟨Z3119,Z6411,Z3119,Z3119⟩⟩,⟨⟨Z579,(R Z4114 u76 76),(R (R Z7206 u82 82) u88 88),Z579⟩,⟨Z1429,(R (R Z4963 u76 76) u120 120),Z1429,Z1429⟩,⟨(R Z2477 u44 44),Z6008,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3247 63),Z6562,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4426,(R (R Z7315 u44 44) u88 88),(R u15 Z737 15)⟩,⟨Z1629,(R (R Z5168 u103 103) u112 112),Z1629,Z1629⟩,⟨(R (R Z2670 u20 20) u36 36),Z6124,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3454,(R Z6731 u82 82),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3742,Z6983,(R u65 Z126 65)⟩,⟨(R u22 Z1078 22),(R (R Z4712 u112 112) u120 120),(R Z7565 u88 88),(R u22 Z1078 22)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5595 u120 120),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R Z3013 u90 90),(R Z6296 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z406,(R (R Z3982 u20 20) u72 72),Z7117,Z406⟩,⟨(R u26 Z1296 26),(R (R Z4851 u72 72) u103 103),(R Z7834 u44 44),(R u26 Z1296 26)⟩,⟨Z2241,(R Z5838 u106 106),Z2241,Z2241⟩,⟨(R u127 Z3163 127),Z6450,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4174 u112 112),(R Z7226 u82 82),(R u79 Z645 79)⟩,⟨Z1481,(R (R (R Z5032 u76 76) u103 103) u112 112),Z1481,Z1481⟩,⟨(R u113 Z2528 113),(R Z6036 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3263 127),Z6596,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4472,(R Z7410 u88 88),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5211 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2724,Z6156,Z2724,Z2724⟩,⟨Z3540,(R Z6763 u82 82),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3595,Z6886,(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4542 u120 120),(R Z7495 u88 88),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1817 u103 103),(R (R Z5265 u20 20) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u63 Z2815 63),(R Z6194 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z206 1),Z3808,(R Z7043 u82 82),(R u1 Z206 1)⟩,⟨Z1129,(R (R (R Z4747 u72 72) u76 76) u112 112),Z7642,Z1129⟩,⟨Z2104,Z5658,Z2104,Z2104⟩,⟨Z3068,(R Z6356 u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u26 Z469 26),(R (R Z4036 u72 72) u112 112),Z7162,(R u26 Z469 26)⟩,⟨Z1364,(R (R (R Z4898 u72 72) u112 112) u120 120),Z1364,Z1364⟩,⟨Z2349,(R (R Z5870 u112 112) u120 120),Z2349,Z2349⟩,⟨Z3210,Z6496,Z3210,Z3210⟩⟩,⟨⟨Z694,(R (R Z4242 u20 20) u120 120),(R Z7255 u82 82),Z694⟩,⟨(R u26 Z1512 26),(R Z5060 u20 20),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2549 49),Z6071,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3321,Z6667,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3642,(R Z6915 u82 82),(R u1 Z36 1)⟩,⟨Z964,(R Z4650 u106 106),(R (R Z7517 u44 44) u88 88),Z964⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R Z5303 u20 20) u112 112),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z2912,(R Z6220 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u22 Z259 22),Z3860,Z7080,(R u22 Z259 22)⟩,⟨(R u22 Z1186 22),(R (R (R Z4776 u20 20) u72 72) u103 103),Z7722,(R u22 Z1186 22)⟩,⟨Z2143,(R (R Z5729 u103 103) u120 120),Z2143,Z2143⟩,⟨Z3107,(R Z6393 u88 88),Z3107,Z3107⟩⟩,⟨⟨(R u15 Z519 15),(R Z4078 u76 76),(R (R Z7188 u82 82) u88 88),(R u15 Z519 15)⟩,⟨(R u26 Z1395 26),(R (R Z4925 u20 20) u76 76),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2384,(R Z5962 u82 82),Z2384,Z2384⟩,⟨Z3228,Z6536,Z3228,Z3228⟩⟩,⟨⟨Z720,Z4348,(R Z7290 u82 82),Z720⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5124 u120 120),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2621 113),(R Z6102 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3399,Z6696,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z88,Z3699,(R Z6950 u88 88),Z88⟩,⟨(R u22 Z1026 22),(R Z4684 u120 120),(R Z7545 u88 88),(R u22 Z1026 22)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5488 u106 106),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2965,Z6264,Z2965,Z2965⟩⟩,⟨⟨Z354,Z3883,Z7097,Z354⟩,⟨(R Z1282 u90 90),(R Z4826 u72 72),Z7766,(R Z1282 u90 90)⟩,⟨(R Z2214 u44 44),Z5752,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3123,Z6420,Z3123,Z3123⟩⟩,⟨⟨(R Z589 u44 44),(R Z4124 u20 20),(R (R Z7211 u82 82) u88 88),(R Z589 u44 44)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z4988 u76 76) u120 120),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u49 Z2510 49),Z6016,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3251 127),Z6568,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4446,Z7332,(R u79 Z743 79)⟩,⟨Z1645,(R (R Z5174 u106 106) u112 112),Z1645,Z1645⟩,⟨Z2682,Z6131,Z2682,Z2682⟩,⟨Z3462,Z6742,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,Z6990,(R u65 Z130 65)⟩,⟨(R u22 Z1082 22),(R Z4722 u120 120),Z7576,(R u22 Z1082 22)⟩,⟨(R u102 Z1969 102),Z5607,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z3017 u90 90) u106 106),Z6310,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z421 1),(R Z3998 u72 72),Z7124,(R u1 Z421 1)⟩,⟨(R u26 Z1300 26),(R (R Z4855 u72 72) u112 112),(R Z7845 u44 44),(R u26 Z1300 26)⟩,⟨Z2300,(R (R Z5843 u106 106) u112 112),Z2300,Z2300⟩,⟨Z3175,Z6456,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z656 79),Z4182,(R Z7234 u82 82),(R u79 Z656 79)⟩,⟨Z1494,(R (R (R Z5038 u76 76) u106 106) u112 112),Z1494,Z1494⟩,⟨(R u113 Z2532 113),Z6042,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3267 63),Z6608,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4492,Z7432,(R u15 Z761 15)⟩,⟨Z1712,(R (R Z5219 u20 20) u120 120),Z1712,Z1712⟩,⟨(R u113 Z2733 113),Z6163,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3550,(R Z6794 u88 88),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,Z6899,(R u65 Z21 65)⟩,⟨(R Z938 u20 20),Z4550,(R Z7499 u88 88),(R Z938 u20 20)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R (R (R Z5288 u20 20) u103 103) u112 112),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u127 Z2850 127),(R Z6199 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3826,(R Z7049 u82 82),(R u1 Z213 1)⟩,⟨Z1154,(R (R Z4751 u20 20) u72 72),(R Z7673 u44 44),Z1154⟩,⟨Z2109,(R (R Z5683 u103 103) u112 112),Z2109,Z2109⟩,⟨Z3082,(R Z6364 u88 88),Z3082,Z3082⟩⟩,⟨⟨(R u26 Z475 26),(R Z4044 u72 72),(R Z7166 u44 44),(R u26 Z475 26)⟩,⟨Z1371,(R (R Z4902 u72 72) u120 120),Z1371,Z1371⟩,⟨Z2355,(R Z5886 u82 82),Z2355,Z2355⟩,⟨Z3215,Z6512,Z3215,Z3215⟩⟩,⟨⟨Z702,(R Z4252 u20 20),(R Z7264 u82 82),Z702⟩,⟨(R u26 (R u22 Z1517 22) 26),(R (R Z5066 u20 20) u106 106),(R u26 (R u22 Z1517 22) 26),(R u26 (R u22 Z1517 22) 26)⟩,⟨(R u113 Z2569 113),(R Z6083 u44 44),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3327,(R Z6675 u44 44),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3651,(R Z6932 u88 88),(R u1 Z40 1)⟩,⟨Z969,(R (R Z4657 u106 106) u112 112),(R Z7522 u88 88),Z969⟩,⟨Z1885,(R (R Z5309 u20 20) u112 112),Z1885,Z1885⟩,⟨(R u49 Z2929 49),(R Z6226 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3866,(R Z7084 u88 88),(R u102 Z291 102)⟩,⟨(R u22 Z1196 22),(R (R (R Z4780 u20 20) u72 72) u112 112),Z7729,(R u22 Z1196 22)⟩,⟨Z2153,(R (R Z5735 u106 106) u120 120),Z2153,Z2153⟩,⟨Z3111,(R Z6398 u88 88),Z3111,Z3111⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4094 u76 76) u106 106),(R (R Z7197 u44 44) u82 82),(R u79 Z550 79)⟩,⟨Z1401,(R (R Z4931 u20 20) u76 76),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5970,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3234 63),Z6548,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4358 u120 120),Z7296,(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5137,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2633 113),Z6112,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3432,Z6706,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3710,(R Z6957 u88 88),(R u1 Z92 1)⟩,⟨Z1064,(R Z4698 u120 120),(R (R Z7557 u44 44) u88 88),Z1064⟩,⟨(R u102 Z1957 102),(R Z5492 u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2979,Z6280,Z2979,Z2979⟩⟩,⟨⟨Z365,Z3902,Z7105,Z365⟩,⟨Z1287,(R (R Z4834 u72 72) u112 112),(R Z7790 u44 44),Z1287⟩,⟨Z2225,(R (R (R Z5820 u103 103) u106 106) u120 120),Z2225,Z2225⟩,⟨(R u63 Z3136 63),(R Z6432 u44 44),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4142,(R Z7215 u82 82),(R u15 Z619 15)⟩,⟨Z1452,(R (R Z5005 u76 76) u106 106),Z1452,Z1452⟩,⟨(R u49 Z2516 49),Z6023,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3255 127),Z6580,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4456 u112 112),(R Z7399 u88 88),(R u79 Z747 79)⟩,⟨Z1655,(R Z5183 u112 112),Z1655,Z1655⟩,⟨(R u100 Z2693 100),Z6139,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3467,Z6747,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z152,Z3762,Z7023,Z152⟩,⟨(R u22 Z1086 22),Z4730,Z7586,(R u22 Z1086 22)⟩,⟨Z1990,(R (R Z5634 u106 106) u112 112),Z1990,Z1990⟩,⟨(R u63 Z3025 63),(R Z6330 u44 44),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4005 u72 72),(R Z7132 u44 44),(R u65 Z434 65)⟩,⟨(R u26 Z1304 26),(R (R (R Z4876 u72 72) u103 103) u106 106),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2312,(R (R (R Z5847 u106 106) u112 112) u120 120),Z2312,Z2312⟩,⟨Z3189,Z6464,Z3189,Z3189⟩⟩,⟨⟨(R u79 Z660 79),(R Z4194 u20 20),(R Z7238 u82 82),(R u79 Z660 79)⟩,⟨Z1499,(R Z5042 u76 76),Z1499,Z1499⟩,⟨(R u113 Z2537 113),Z6050,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3271 63),Z6615,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4502 u120 120),Z7443,(R u15 Z765 15)⟩,⟨(R Z1736 u36 36),(R (R Z5240 u20 20) u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2744 113),(R Z6170 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3569,(R Z6805 u88 88),Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3577,Z6847,(R u1 Z4 1)⟩,⟨(R (R (R Z810 u72 72) u76 76) u112 112),Z4512,Z7485,(R (R (R Z810 u72 72) u76 76) u112 112)⟩,⟨Z1783,(R Z5246 u20 20),Z1783,Z1783⟩,⟨(R u22 Z2768 22),(R (R Z6180 u82 82) u88 88),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u100 Z177 100),Z3769,Z7034,(R u100 Z177 100)⟩,⟨(R u22 Z1091 22),(R (R Z4738 u72 72) u76 76),(R Z7625 u44 44),(R u22 Z1091 22)⟩,⟨Z2086,(R Z5640 u120 120),Z2086,Z2086⟩,⟨(R u127 Z3050 127),Z6342,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4020 u72 72) u103 103),(R Z7140 u44 44),(R u65 Z447 65)⟩,⟨(R u26 Z1309 26),(R (R Z4887 u72 72) u106 106),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2338,(R Z5852 u106 106),Z2338,Z2338⟩,⟨Z3198,Z6480,Z3198,Z3198⟩⟩,⟨⟨Z686,(R Z4212 u20 20),(R Z7245 u82 82),Z686⟩,⟨(R u26 (R u22 Z1505 22) 26),(R Z5050 u76 76),(R u26 (R u22 Z1505 22) 26),(R u26 (R u22 Z1505 22) 26)⟩,⟨(R u49 Z2542 49),Z6059,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3294 127),Z6628,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3620,(R Z6905 u82 82),(R u65 Z27 65)⟩,⟨Z949,(R Z4632 u103 103),(R (R Z7507 u44 44) u88 88),Z949⟩,⟨(R u104 (R u100 Z1855 100) 104),(R (R (R Z5294 u20 20) u106 106) u112 112),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨Z2877,(R Z6210 u82 82),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z232 65),Z3831,Z7057,(R u65 Z232 65)⟩,⟨(R Z1176 u88 88),(R (R Z4764 u72 72) u112 112),Z7691,(R Z1176 u88 88)⟩,⟨(R Z2130 u106 106),Z5700,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3096 u44 44),(R (R Z6381 u44 44) u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4056 u20 20) u76 76),Z7171,(R (R Z507 u76 76) u106 106)⟩,⟨Z1387,(R (R Z4914 u76 76) u106 106),Z1387,Z1387⟩,⟨Z2367,Z5922,Z2367,Z2367⟩,⟨Z3221,Z6520,Z3221,Z3221⟩⟩,⟨⟨Z711,Z4328,(R (R Z7283 u44 44) u82 82),Z711⟩,⟨Z1530,(R Z5072 u20 20),Z1530,Z1530⟩,⟨(R Z2593 u82 82),Z6091,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3359,(R Z6683 u44 44),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3668,(R Z6941 u44 44),(R u1 Z45 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4665 u106 106),(R Z7528 u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z1894 u38 38),(R Z5440 u120 120),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2947 113),Z6242,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3876,(R (R Z7090 u44 44) u88 88),(R u15 Z309 15)⟩,⟨Z1235,(R Z4801 u72 72),Z7755,Z1235⟩,⟨(R Z2158 u44 44),(R Z5744 u120 120),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3116,Z6406,Z3116,Z3116⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4108 u76 76) u112 112),(R (R Z7203 u82 82) u88 88),(R Z562 u76 76)⟩,⟨Z1413,(R (R Z4936 u20 20) u76 76),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5996,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3241 63),Z6558,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4368,(R Z7311 u88 88),(R u15 Z732 15)⟩,⟨Z1606,(R Z5145 u120 120),Z1606,Z1606⟩,⟨Z2647,Z6119,Z2647,Z2647⟩,⟨Z3445,(R Z6717 u88 88),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3733,Z6980,(R u65 Z116 65)⟩,⟨(R Z1074 u86 86),(R (R Z4709 u112 112) u120 120),(R Z7562 u88 88),(R Z1074 u86 86)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5507 u120 120),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2992,Z6292,Z2992,Z2992⟩⟩,⟨⟨(R Z377 u40 40),(R (R Z3976 u72 72) u76 76),(R Z7113 u44 44),(R Z377 u40 40)⟩,⟨(R u26 Z1293 26),(R (R Z4845 u72 72) u112 112),Z7814,(R u26 Z1293 26)⟩,⟨Z2237,(R (R (R Z5832 u103 103) u112 112) u120 120),Z2237,Z2237⟩,⟨(R u127 Z3153 127),Z6444,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4164 u106 106),(R Z7223 u82 82),(R u15 Z633 15)⟩,⟨Z1478,(R (R (R Z5029 u76 76) u103 103) u106 106),Z1478,Z1478⟩,⟨(R u113 Z2525 113),Z6032,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3260 127),Z6591,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4466,(R Z7407 u88 88),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5190 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2712 49),(R Z6151 u44 44),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3531,(R Z6753 u82 82),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3591,(R Z6876 u44 44),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4536,(R Z7490 u88 88),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1789 u36 36),(R (R Z5261 u20 20) u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2801 u86 86) u120 120),(R Z6188 u82 82),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R u1 Z199 1),Z3794,(R Z7040 u82 82),(R u1 Z199 1)⟩,⟨(R u22 Z1095 22),(R (R (R Z4744 u72 72) u76 76) u106 106),Z7632,(R u22 Z1095 22)⟩,⟨Z2095,(R Z5651 u120 120),Z2095,Z2095⟩,⟨(R u127 Z3061 127),(R Z6349 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z455,(R Z4030 u72 72),(R Z7158 u44 44),Z455⟩,⟨Z1341,(R (R Z4895 u72 72) u120 120),Z1341,Z1341⟩,⟨Z2345,(R Z5864 u112 112),Z2345,Z2345⟩,⟨Z3203,Z6492,Z3203,Z3203⟩⟩,⟨⟨Z691,(R Z4232 u20 20),(R (R Z7252 u44 44) u82 82),Z691⟩,⟨(R u22 Z1509 22),(R (R Z5054 u76 76) u120 120),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2546 49),Z6064,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3318,Z6659,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,(R (R Z6912 u44 44) u82 82),(R u65 Z31 65)⟩,⟨Z960,(R (R Z4640 u103 103) u120 120),(R Z7511 u88 88),Z960⟩,⟨(R u100 Z1859 100),(R (R Z5299 u20 20) u112 112),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2883 u40 40),(R (R Z6216 u44 44) u82 82),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨Z244,Z3848,Z7069,Z244⟩,⟨Z1181,(R (R Z4771 u20 20) u72 72),Z7710,Z1181⟩,⟨Z2135,(R Z5705 u120 120),Z2135,Z2135⟩,⟨Z3101,(R Z6387 u88 88),Z3101,Z3101⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z4072 u76 76),(R Z7177 u82 82),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1392,(R Z4919 u76 76),Z1392,Z1392⟩,⟨(R Z2374 u38 38),Z5955,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3225,Z6528,Z3225,Z3225⟩⟩,⟨⟨Z716,(R Z4342 u106 106),(R Z7287 u82 82),Z716⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5099 u120 120),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2597 49),Z6096,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3393,Z6691,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3686,(R Z6947 u88 88),(R u65 Z68 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4672 u106 106),(R Z7537 u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u102 Z1906 102),(R Z5461 u120 120),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2956 113),Z6252,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3880,(R Z7094 u88 88),(R u79 Z340 79)⟩,⟨Z1273,(R (R Z4810 u72 72) u120 120),(R Z7759 u44 44),Z1273⟩,⟨Z2204,(R Z5749 u112 112),Z2204,Z2204⟩,⟨Z3120,Z6412,Z3120,Z3120⟩⟩,⟨⟨Z586,(R Z4116 u76 76),(R (R Z7207 u82 82) u88 88),Z586⟩,⟨Z1438,(R Z4964 u76 76),Z1438,Z1438⟩,⟨(R Z2478 u40 40),(R Z6011 u44 44),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3248 127),Z6563,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4428,(R Z7316 u88 88),(R u15 Z739 15)⟩,⟨Z1630,(R Z5170 u103 103),Z1630,Z1630⟩,⟨(R (R Z2671 u20 20) u36 36),Z6126,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3456,(R Z6734 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3745,(R Z6987 u44 44),(R u65 Z127 65)⟩,⟨(R u22 Z1079 22),(R Z4716 u112 112),(R Z7566 u88 88),(R u22 Z1079 22)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5601 u106 106),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R (R Z3014 u90 90) u106 106),Z6298,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z3984 u20 20) u72 72),Z7120,(R u1 Z411 1)⟩,⟨(R u26 Z1297 26),(R (R Z4852 u72 72) u106 106),(R Z7836 u44 44),(R u26 Z1297 26)⟩,⟨(R u100 Z2276 100),(R (R Z5839 u106 106) u112 112),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u127 Z3164 127),Z6452,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4176 u112 112),(R Z7227 u82 82),(R u79 Z646 79)⟩,⟨Z1482,(R (R (R Z5033 u76 76) u103 103) u120 120),Z1482,Z1482⟩,⟨(R u113 Z2529 113),Z6038,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3264,Z6598,Z3264,Z3264⟩⟩,⟨⟨Z758,(R Z4482 u103 103),Z7412,Z758⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5215 u20 20) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2727 113),Z6159,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3542,(R Z6779 u88 88),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3596,(R Z6887 u88 88),(R u1 Z18 1)⟩,⟨(R u26 (R u22 Z881 22) 26),(R Z4544 u120 120),(R (R Z7496 u44 44) u88 88),(R u26 (R u22 Z881 22) 26)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5266 u20 20),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u63 Z2820 63),(R Z6195 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z207 1),Z3813,(R Z7044 u82 82),(R u1 Z207 1)⟩,⟨Z1130,(R (R (R Z4748 u72 72) u76 76) u120 120),Z7646,Z1130⟩,⟨Z2105,(R Z5659 u112 112),Z2105,Z2105⟩,⟨Z3071,(R Z6358 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4038 u72 72) u120 120),(R Z7163 u44 44),(R u26 Z471 26)⟩,⟨Z1366,(R (R Z4899 u72 72) u112 112),Z1366,Z1366⟩,⟨Z2351,(R Z5871 u112 112),Z2351,Z2351⟩,⟨Z3211,Z6499,Z3211,Z3211⟩⟩,⟨⟨Z695,(R (R Z4244 u20 20) u120 120),(R Z7256 u82 82),Z695⟩,⟨(R u26 Z1513 26),(R Z5061 u20 20),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2550 49),Z6072,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3324,Z6668,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3644,(R Z6916 u82 82),(R u1 Z37 1)⟩,⟨Z965,(R Z4652 u106 106),(R Z7518 u88 88),Z965⟩,⟨(R u100 Z1864 100),(R (R Z5304 u20 20) u120 120),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u49 Z2920 49),(R Z6222 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u22 Z261 22),Z3861,Z7081,(R u22 Z261 22)⟩,⟨Z1190,(R (R (R Z4777 u20 20) u72 72) u106 106),(R Z7725 u44 44),Z1190⟩,⟨Z2144,(R Z5732 u106 106),Z2144,Z2144⟩,⟨Z3108,(R Z6394 u88 88),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z525 15),(R Z4080 u76 76),(R Z7190 u82 82),(R u15 Z525 15)⟩,⟨(R u26 Z1397 26),(R (R Z4926 u20 20) u76 76),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u102 Z2394 102),(R Z5963 u82 82),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3229,Z6539,Z3229,Z3229⟩⟩,⟨⟨Z721,Z4352,(R Z7291 u82 82),Z721⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5127,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2622 113),(R Z6104 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3412,Z6702,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3701,(R (R Z6954 u44 44) u88 88),(R u1 Z89 1)⟩,⟨(R u22 Z1027 22),Z4686,(R (R Z7552 u44 44) u88 88),(R u22 Z1027 22)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5489 u106 106),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2966,Z6272,Z2966,Z2966⟩⟩,⟨⟨Z356,Z3884,Z7098,Z356⟩,⟨(R Z1283 u90 90),(R Z4827 u72 72),Z7767,(R Z1283 u90 90)⟩,⟨Z2217,(R (R Z5817 u103 103) u106 106),Z2217,Z2217⟩,⟨Z3124,Z6428,Z3124,Z3124⟩⟩,⟨⟨(R Z590 u44 44),Z4130,(R (R Z7212 u82 82) u88 88),(R Z590 u44 44)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z4989 u76 76),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2511 49),Z6019,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3252 127),Z6571,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4448,Z7351,(R u79 Z744 79)⟩,⟨Z1648,(R (R Z5175 u106 106) u120 120),Z1648,Z1648⟩,⟨(R u100 Z2687 100),Z6132,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3463,(R Z6743 u44 44),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z139,Z3759,Z6991,Z139⟩,⟨(R u22 Z1083 22),(R Z4724 u120 120),Z7577,(R u22 Z1083 22)⟩,⟨(R u102 Z1970 102),(R (R Z5625 u103 103) u106 106),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z3018,Z6312,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z423 1),(R Z4000 u72 72),Z7126,(R u1 Z423 1)⟩,⟨(R u26 Z1301 26),(R (R Z4856 u72 72) u120 120),(R Z7848 u44 44),(R u26 Z1301 26)⟩,⟨Z2302,(R (R Z5844 u106 106) u120 120),Z2302,Z2302⟩,⟨Z3177,Z6459,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z657 79),Z4184,(R Z7235 u82 82),(R u79 Z657 79)⟩,⟨Z1495,(R (R (R Z5039 u76 76) u106 106) u120 120),Z1495,Z1495⟩,⟨(R u113 Z2534 113),Z6044,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3268 63),(R Z6610 u44 44),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4496,Z7433,(R u15 Z762 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5221 u20 20),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2738 113),Z6164,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3561,(R Z6796 u88 88),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,Z6900,(R u65 Z22 65)⟩,⟨(R Z940 u20 20),Z4552,(R Z7500 u88 88),(R Z940 u20 20)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R (R (R Z5289 u20 20) u103 103) u120 120),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R (R Z2855 u103 103) u120 120),(R Z6200 u82 82),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z221 65),Z3827,(R Z7050 u82 82),(R u65 Z221 65)⟩,⟨Z1167,(R Z4753 u72 72),Z7677,Z1167⟩,⟨Z2121,(R Z5688 u106 106),Z2121,Z2121⟩,⟨Z3086,(R Z6368 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u26 Z478 26),(R Z4046 u72 72),Z7167,(R u26 Z478 26)⟩,⟨Z1375,(R Z4903 u72 72),Z1375,Z1375⟩,⟨Z2358,Z5890,Z2358,Z2358⟩,⟨Z3216,(R Z6514 u44 44),Z3216,Z3216⟩⟩,⟨⟨Z703,Z4318,(R (R Z7267 u44 44) u82 82),Z703⟩,⟨(R u26 (R u22 Z1518 22) 26),(R Z5068 u20 20),(R u26 (R u22 Z1518 22) 26),(R u26 (R u22 Z1518 22) 26)⟩,⟨(R u113 Z2570 113),(R Z6084 u44 44),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3328,(R Z6676 u44 44),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3661,Z6933,(R u1 Z41 1)⟩,⟨Z1004,(R (R Z4659 u106 106) u112 112),(R Z7523 u88 88),Z1004⟩,⟨Z1886,(R (R Z5310 u20 20) u120 120),Z1886,Z1886⟩,⟨(R u49 Z2932 49),(R Z6228 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3868,(R Z7085 u88 88),(R (R Z294 u72 72) u86 86)⟩,⟨(R u22 Z1197 22),(R (R (R Z4781 u20 20) u72 72) u120 120),Z7730,(R u22 Z1197 22)⟩,⟨Z2154,(R Z5736 u106 106),Z2154,Z2154⟩,⟨Z3112,(R Z6399 u88 88),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4096 u76 76) u106 106),(R Z7199 u82 82),(R u79 Z551 79)⟩,⟨Z1404,(R (R Z4932 u20 20) u76 76),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5990,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3235 63),(R Z6551 u44 44),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4360 u120 120),Z7305,(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5140 u103 103),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2634 113),(R Z6114 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3433,Z6708,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3716,(R Z6958 u88 88),(R u1 Z101 1)⟩,⟨Z1069,(R Z4700 u120 120),(R (R Z7558 u44 44) u88 88),Z1069⟩,⟨(R u102 Z1958 102),(R Z5493 u106 106),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u26 Z2980 26),Z6284,(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨Z370,Z3930,Z7106,Z370⟩,⟨(R u26 Z1289 26),(R (R Z4835 u72 72) u120 120),Z7793,(R u26 Z1289 26)⟩,⟨Z2229,(R (R Z5821 u103 103) u106 106),Z2229,Z2229⟩,⟨(R u63 Z3138 63),Z6435,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4144,(R Z7216 u82 82),(R u15 Z621 15)⟩,⟨Z1468,(R Z5007 u76 76),Z1468,Z1468⟩,⟨(R u49 Z2517 49),Z6026,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3256 127),(R Z6583 u44 44),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4458 u120 120),(R Z7400 u88 88),(R u79 Z748 79)⟩,⟨(R Z1656 u88 88),Z5186,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2695 u120 120),Z6140,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3498,(R Z6749 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3763,(R Z7027 u44 44),(R Z163 u36 36)⟩,⟨(R u22 Z1087 22),Z4732,Z7587,(R u22 Z1087 22)⟩,⟨(R Z2001 u40 40),(R (R Z5635 u106 106) u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3036 63),(R Z6332 u44 44),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4006 u72 72),Z7133,(R u65 Z437 65)⟩,⟨(R u26 Z1305 26),(R (R (R Z4879 u72 72) u103 103) u112 112),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2313,(R (R Z5848 u106 106) u112 112),Z2313,Z2313⟩,⟨Z3194,Z6472,Z3194,Z3194⟩⟩,⟨⟨Z671,(R Z4196 u20 20),(R Z7239 u82 82),Z671⟩,⟨Z1500,(R (R Z5043 u76 76) u112 112),Z1500,Z1500⟩,⟨(R u113 Z2538 113),Z6051,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3272 63),Z6619,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4504 u120 120),Z7451,(R u15 Z766 15)⟩,⟨(R Z1737 u38 38),(R Z5241 u20 20),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2745 113),(R Z6172 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3570,Z6817,Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3578,Z6870,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4524 u103 103),Z7486,(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1786 u36 36),(R Z5247 u20 20),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2774 u38 38),(R Z6182 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u100 Z183 100),Z3771,Z7036,(R u100 Z183 100)⟩,⟨(R u22 Z1092 22),(R (R Z4739 u72 72) u76 76),(R Z7626 u44 44),(R u22 Z1092 22)⟩,⟨Z2087,(R (R Z5647 u112 112) u120 120),Z2087,Z2087⟩,⟨(R u127 Z3051 127),Z6343,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4022 u72 72) u106 106),Z7141,(R u65 Z449 65)⟩,⟨(R u26 Z1311 26),(R (R Z4888 u72 72) u106 106),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2342,Z5856,Z2342,Z2342⟩,⟨Z3199,Z6484,Z3199,Z3199⟩⟩,⟨⟨Z688,(R (R Z4222 u20 20) u103 103),(R Z7246 u82 82),Z688⟩,⟨(R u26 Z1506 26),(R (R (R Z5051 u76 76) u112 112) u120 120),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2543 49),Z6060,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3297 127),(R Z6654 u44 44),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3632,(R Z6906 u82 82),(R u65 Z28 65)⟩,⟨Z950,(R (R Z4634 u103 103) u112 112),(R Z7508 u88 88),Z950⟩,⟨(R u104 (R u100 Z1856 100) 104),(R (R (R Z5295 u20 20) u106 106) u120 120),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R Z2880 u40 40),(R Z6212 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z233 65),Z3832,Z7066,(R u65 Z233 65)⟩,⟨(R Z1177 u88 88),(R (R Z4765 u72 72) u120 120),Z7693,(R Z1177 u88 88)⟩,⟨(R Z2131 u106 106),(R (R Z5702 u112 112) u120 120),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3097 u44 44),(R (R Z6382 u44 44) u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R Z4062 u76 76),Z7172,(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1388,(R Z4916 u76 76),Z1388,Z1388⟩,⟨(R Z2369 u38 38),Z5930,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3222,Z6524,Z3222,Z3222⟩⟩,⟨⟨Z713,(R Z4338 u103 103),(R (R Z7284 u44 44) u82 82),Z713⟩,⟨Z1536,(R Z5094 u103 103),Z1536,Z1536⟩,⟨Z2594,Z6092,Z2594,Z2594⟩,⟨Z3373,(R Z6684 u44 44),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3680,Z6944,(R u65 Z62 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4667 u106 106),(R Z7529 u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R Z1896 u38 38),(R Z5447 u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2952 113),Z6244,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3877,(R Z7091 u88 88),(R u15 Z315 15)⟩,⟨(R u26 Z1236 26),(R Z4802 u72 72),Z7756,(R u26 Z1236 26)⟩,⟨(R Z2159 u44 44),Z5746,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3117,Z6408,Z3117,Z3117⟩⟩,⟨⟨Z573,(R (R Z4110 u76 76) u120 120),(R (R Z7204 u82 82) u88 88),Z573⟩,⟨Z1425,(R Z4955 u76 76),Z1425,Z1425⟩,⟨(R (R Z2475 u40 40) u44 44),Z5999,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3242 63),Z6559,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4422,(R Z7312 u88 88),(R u15 Z734 15)⟩,⟨Z1627,Z5147,Z1627,Z1627⟩,⟨(R Z2668 u36 36),Z6120,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3451,Z6720,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,Z6981,(R u65 Z117 65)⟩,⟨Z1075,(R (R Z4710 u112 112) u120 120),(R Z7563 u88 88),Z1075⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5508,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z3002,(R Z6294 u88 88),Z3002,Z3002⟩⟩,⟨⟨(R Z378 u40 40),(R Z3978 u72 72),Z7114,(R Z378 u40 40)⟩,⟨(R u26 Z1294 26),(R (R Z4846 u72 72) u120 120),Z7817,(R u26 Z1294 26)⟩,⟨Z2238,(R (R Z5833 u103 103) u112 112),Z2238,Z2238⟩,⟨(R u127 Z3154 127),Z6446,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4168,(R Z7224 u82 82),(R u15 Z634 15)⟩,⟨Z1479,(R (R Z5030 u76 76) u103 103),Z1479,Z1479⟩,⟨(R u113 Z2526 113),(R Z6034 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3261 127),Z6592,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4468,(R Z7408 u88 88),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5191 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2717 49),(R Z6152 u44 44),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3536,(R (R Z6759 u44 44) u82 82),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3593,Z6880,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4538 u112 112),(R Z7491 u88 88),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1791,(R Z5263 u20 20),Z1791,Z1791⟩,⟨Z2806,(R Z6190 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z200 1),Z3795,(R Z7041 u82 82),(R u1 Z200 1)⟩,⟨(R u22 Z1096 22),(R (R Z4745 u72 72) u76 76),(R Z7638 u44 44),(R u22 Z1096 22)⟩,⟨Z2096,Z5652,Z2096,Z2096⟩,⟨(R u127 Z3062 127),(R Z6350 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z459,(R Z4032 u72 72),Z7159,Z459⟩,⟨Z1343,(R Z4896 u72 72),Z1343,Z1343⟩,⟨Z2347,(R Z5865 u112 112),Z2347,Z2347⟩,⟨Z3208,Z6494,Z3208,Z3208⟩⟩,⟨⟨Z692,(R Z4236 u20 20),(R Z7253 u82 82),Z692⟩,⟨Z1510,(R (R Z5055 u76 76) u120 120),Z1510,Z1510⟩,⟨(R u49 Z2547 49),Z6067,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3319,Z6660,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,(R Z6913 u82 82),(R u65 Z32 65)⟩,⟨Z961,(R Z4644 u103 103),(R Z7512 u88 88),Z961⟩,⟨(R u104 (R u100 Z1861 100) 104),(R (R Z5300 u20 20) u120 120),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R Z2884 u40 40),(R Z6218 u82 82),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z247,Z3854,Z7070,Z247⟩,⟨(R u22 Z1184 22),(R (R Z4772 u20 20) u72 72),Z7719,(R u22 Z1184 22)⟩,⟨Z2141,(R (R Z5725 u103 103) u106 106),Z2141,Z2141⟩,⟨Z3105,(R Z6388 u88 88),Z3105,Z3105⟩⟩,⟨⟨Z512,(R Z4074 u76 76),(R Z7184 u82 82),Z512⟩,⟨Z1393,(R Z4920 u76 76),Z1393,Z1393⟩,⟨(R u102 Z2382 102),Z5956,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3226,Z6532,Z3226,Z3226⟩⟩,⟨⟨Z717,(R Z4343 u106 106),(R Z7288 u82 82),Z717⟩,⟨(R Z1549 u90 90),Z5101,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2598 49),Z6098,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3395,Z6692,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3688,(R Z6948 u88 88),(R u65 Z70 65)⟩,⟨Z1023,Z4676,(R Z7538 u88 88),Z1023⟩,⟨(R Z1923 u103 103),Z5463,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u113 Z2958 113),Z6256,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3881,Z7095,(R u79 Z343 79)⟩,⟨Z1274,(R Z4811 u72 72),(R Z7762 u44 44),Z1274⟩,⟨(R Z2210 u44 44),(R Z5750 u120 120),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3121,Z6415,Z3121,Z3121⟩⟩,⟨⟨(R Z587 u44 44),(R Z4118 u76 76),(R (R Z7209 u82 82) u88 88),(R Z587 u44 44)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z4980 u76 76),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6012 u44 44),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3249 127),Z6564,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4440 u103 103),(R Z7318 u88 88),(R u15 Z741 15)⟩,⟨Z1631,(R Z5172 u106 106),Z1631,Z1631⟩,⟨(R (R Z2673 u20 20) u36 36),Z6128,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3458,Z6735,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3746,Z6988,(R u65 Z128 65)⟩,⟨(R u22 Z1080 22),(R Z4718 u112 112),Z7567,(R u22 Z1080 22)⟩,⟨(R u102 Z1967 102),(R Z5605 u120 120),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R (R Z3015 u90 90) u106 106),Z6302,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z414 1),(R Z3990 u72 72),Z7122,(R u1 Z414 1)⟩,⟨(R u26 Z1298 26),(R Z4853 u72 72),Z7839,(R u26 Z1298 26)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R Z5840 u106 106) u120 120),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3165 127),Z6454,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4178 u120 120),(R Z7228 u82 82),(R u79 Z647 79)⟩,⟨Z1490,(R (R Z5036 u76 76) u106 106),Z1490,Z1490⟩,⟨(R u113 Z2530 113),Z6039,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3265 63),Z6600,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4484 u103 103),Z7421,(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5217 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2731 113),Z6160,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3543,Z6791,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,Z6889,(R u65 Z19 65)⟩,⟨(R u26 (R u22 Z882 22) 26),Z4546,(R Z7497 u88 88),(R u26 (R u22 Z882 22) 26)⟩,⟨(R u100 Z1846 100),(R Z5267 u20 20),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u63 Z2826 63),(R Z6196 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3814,(R Z7047 u82 82),(R u1 Z211 1)⟩,⟨Z1141,(R (R Z4749 u72 72) u76 76),Z7648,Z1141⟩,⟨Z2107,Z5662,Z2107,Z2107⟩,⟨Z3073,(R Z6362 u88 88),Z3073,Z3073⟩⟩,⟨⟨Z472,(R (R Z4040 u72 72) u120 120),(R Z7164 u44 44),Z472⟩,⟨Z1369,(R (R Z4900 u72 72) u112 112),Z1369,Z1369⟩,⟨Z2352,(R Z5872 u120 120),Z2352,Z2352⟩,⟨Z3212,Z6500,Z3212,Z3212⟩⟩,⟨⟨Z696,(R Z4248 u20 20),(R (R Z7260 u44 44) u82 82),Z696⟩,⟨(R u22 Z1514 22),(R Z5062 u20 20),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2551 49),Z6079,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3325,Z6672,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3645,(R Z6918 u88 88),(R u1 Z38 1)⟩,⟨Z966,(R Z4653 u106 106),(R Z7520 u88 88),Z966⟩,⟨(R u100 Z1868 100),(R (R (R Z5307 u20 20) u112 112) u120 120),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u49 Z2921 49),(R Z6223 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3863,(R Z7082 u88 88),(R Z269 u38 38)⟩,⟨Z1191,(R (R Z4778 u20 20) u72 72),(R Z7726 u44 44),Z1191⟩,⟨Z2145,(R Z5733 u106 106),Z2145,Z2145⟩,⟨Z3109,(R Z6395 u88 88),Z3109,Z3109⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4092 u76 76) u103 103),(R Z7191 u82 82),(R u15 Z530 15)⟩,⟨(R u26 Z1398 26),(R (R (R Z4929 u20 20) u76 76) u103 103),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z5964 u82 82),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3232 63),Z6540,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z722,(R Z4354 u112 112),(R Z7292 u82 82),Z722⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5131 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2624 113),Z6106,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3417,Z6703,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3703,(R Z6955 u88 88),(R u1 Z90 1)⟩,⟨Z1039,Z4692,(R Z7553 u88 88),Z1039⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z5490 u106 106) u112 112),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2977,(R Z6275 u44 44),Z2977,Z2977⟩⟩,⟨⟨Z359,Z3885,(R Z7102 u44 44),Z359⟩,⟨(R Z1285 u90 90),(R (R Z4830 u72 72) u103 103),Z7768,(R Z1285 u90 90)⟩,⟨Z2218,(R (R Z5818 u103 103) u106 106),Z2218,Z2218⟩,⟨(R u63 Z3127 63),(R Z6430 u44 44),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z591 u44 44),Z4138,(R (R Z7213 u82 82) u88 88),(R Z591 u44 44)⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R Z4995 u76 76) u106 106),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u49 Z2514 49),Z6020,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3253 127),Z6572,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4452,(R Z7391 u44 44),(R u79 Z745 79)⟩,⟨(R Z1653 u88 88),(R Z5176 u106 106),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2688,Z6135,Z2688,Z2688⟩,⟨Z3464,Z6744,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z141,Z3760,Z6997,Z141⟩,⟨(R u22 Z1084 22),(R Z4726 u120 120),(R Z7583 u44 44),(R u22 Z1084 22)⟩,⟨(R u102 Z1975 102),(R (R Z5628 u103 103) u112 112),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u63 Z3023 63),Z6314,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4002 u72 72),Z7127,(R u1 Z424 1)⟩,⟨(R u26 Z1302 26),(R Z4857 u72 72),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2303,(R Z5845 u106 106),Z2303,Z2303⟩,⟨Z3183,Z6460,Z3183,Z3183⟩⟩,⟨⟨(R u79 Z658 79),Z4186,(R Z7236 u82 82),(R u79 Z658 79)⟩,⟨Z1496,(R (R Z5040 u76 76) u106 106),Z1496,Z1496⟩,⟨(R u113 Z2535 113),(R Z6046 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3269 63),(R Z6611 u44 44),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4498 u112 112),Z7440,(R u15 Z763 15)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5236 u20 20),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2739 113),Z6166,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3564,(R (R Z6801 u44 44) u88 88),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3617,(R Z6901 u82 82),(R u65 Z23 65)⟩,⟨(R Z941 u20 20),(R (R Z4621 u103 103) u106 106),(R Z7501 u88 88),(R Z941 u20 20)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R Z5290 u20 20) u103 103),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2860,(R Z6202 u82 82),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z225 65),Z3828,(R Z7051 u82 82),(R u65 Z225 65)⟩,⟨Z1168,(R Z4755 u72 72),(R Z7680 u44 44),Z1168⟩,⟨Z2122,(R (R Z5689 u106 106) u112 112),Z2122,Z2122⟩,⟨(R Z3092 u44 44),(R Z6371 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u26 Z479 26),(R Z4048 u72 72),Z7168,(R u26 Z479 26)⟩,⟨Z1376,(R (R Z4904 u20 20) u76 76),Z1376,Z1376⟩,⟨Z2360,Z5902,Z2360,Z2360⟩,⟨Z3217,(R Z6515 u44 44),Z3217,Z3217⟩⟩,⟨⟨Z705,Z4320,(R (R Z7278 u44 44) u82 82),Z705⟩,⟨(R u26 Z1519 26),(R (R Z5069 u20 20) u112 112),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2572 113),Z6087,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3351,(R Z6679 u44 44),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3663,Z6934,(R u1 Z42 1)⟩,⟨Z1005,(R (R Z4660 u106 106) u112 112),(R Z7525 u88 88),Z1005⟩,⟨Z1891,(R (R Z5311 u20 20) u120 120),Z1891,Z1891⟩,⟨(R u113 Z2940 113),(R Z6230 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z300,Z3873,(R Z7086 u88 88),Z300⟩,⟨(R u22 Z1198 22),(R (R Z4782 u20 20) u72 72),Z7732,(R u22 Z1198 22)⟩,⟨Z2155,(R Z5737 u106 106),Z2155,Z2155⟩,⟨Z3113,(R Z6400 u88 88),Z3113,Z3113⟩⟩,⟨⟨(R u79 Z555 79),(R Z4098 u76 76),(R Z7200 u82 82),(R u79 Z555 79)⟩,⟨(R u26 Z1406 26),(R (R (R Z4933 u20 20) u76 76) u112 112),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5991,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3237 63),(R Z6552 u44 44),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4362,(R Z7307 u88 88),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5141 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2635 113),(R Z6115 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3434,Z6712,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3718,Z6969,(R u1 Z103 1)⟩,⟨(R Z1070 u86 86),Z4704,(R (R Z7559 u44 44) u88 88),(R Z1070 u86 86)⟩,⟨(R u102 Z1959 102),(R (R Z5503 u112 112) u120 120),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u26 Z2981 26),Z6286,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z374,(R Z3946 u106 106),Z7107,Z374⟩,⟨(R u26 Z1290 26),(R Z4836 u72 72),Z7796,(R u26 Z1290 26)⟩,⟨Z2230,(R (R Z5822 u103 103) u106 106),Z2230,Z2230⟩,⟨(R u63 Z3140 63),Z6436,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4146,(R Z7217 u82 82),(R u15 Z622 15)⟩,⟨Z1469,(R (R Z5008 u76 76) u112 112),Z1469,Z1469⟩,⟨(R u49 Z2518 49),Z6028,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3257 127),(R Z6584 u44 44),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4460 u120 120),(R Z7401 u88 88),(R u79 Z749 79)⟩,⟨(R Z1657 u88 88),(R (R Z5187 u112 112) u120 120),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2700,Z6147,Z2700,Z2700⟩,⟨Z3500,(R (R Z6750 u82 82) u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3764,(R Z7029 u44 44),(R (R Z164 u20 20) u36 36)⟩,⟨(R u22 Z1088 22),(R (R Z4733 u72 72) u76 76),Z7596,(R u22 Z1088 22)⟩,⟨(R Z2002 u40 40),(R Z5636 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3037 63),Z6336,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4007 u72 72),Z7134,(R u65 Z440 65)⟩,⟨(R u26 Z1306 26),(R (R Z4884 u72 72) u106 106),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2317,(R (R Z5849 u106 106) u112 112),Z2317,Z2317⟩,⟨Z3195,(R Z6474 u44 44),Z3195,Z3195⟩⟩,⟨⟨Z678,(R Z4202 u20 20),(R Z7240 u82 82),Z678⟩,⟨(R u26 Z1501 26),(R (R Z5044 u76 76) u120 120),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2539 113),Z6052,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3273 63),Z6620,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4506,Z7459,(R u15 Z767 15)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R (R Z5243 u20 20) u112 112),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨Z2750,(R Z6174 u82 82),Z2750,Z2750⟩,⟨Z3572,Z6837,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3579,Z6873,(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4528 u106 106),Z7488,(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1787 u36 36),(R (R Z5251 u20 20) u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u102 Z2787 102),(R Z6184 u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3773,(R Z7038 u82 82),(R (R Z188 u72 72) u76 76)⟩,⟨(R u22 Z1093 22),(R (R Z4740 u72 72) u76 76),Z7629,(R u22 Z1093 22)⟩,⟨Z2089,(R Z5648 u112 112),Z2089,Z2089⟩,⟨(R u127 Z3056 127),Z6346,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4024 u72 72) u106 106),Z7144,(R u65 Z450 65)⟩,⟨(R u26 Z1312 26),(R (R Z4891 u72 72) u120 120),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2343,(R Z5859 u112 112),Z2343,Z2343⟩,⟨Z3200,Z6488,Z3200,Z3200⟩⟩,⟨⟨Z689,(R (R Z4224 u20 20) u103 103),(R Z7247 u82 82),Z689⟩,⟨(R u26 Z1507 26),(R (R Z5052 u76 76) u112 112),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2544 49),Z6062,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R (R Z3316 u112 112) u120 120),(R Z6655 u44 44),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,(R Z6907 u82 82),(R u65 Z29 65)⟩,⟨Z951,(R (R Z4636 u103 103) u112 112),(R Z7509 u88 88),Z951⟩,⟨(R u104 (R u100 Z1857 100) 104),(R (R Z5296 u20 20) u106 106),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2881,(R (R Z6214 u44 44) u82 82),Z2881,Z2881⟩⟩,⟨⟨(R u65 Z237 65),Z3843,Z7067,(R u65 Z237 65)⟩,⟨(R Z1179 u88 88),(R Z4766 u72 72),Z7695,(R Z1179 u88 88)⟩,⟨(R Z2133 u106 106),(R Z5703 u112 112),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3099,(R (R Z6383 u44 44) u88 88),Z3099,Z3099⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R Z4064 u76 76),(R (R Z7174 u82 82) u88 88),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1389,(R (R Z4917 u76 76) u112 112),Z1389,Z1389⟩,⟨(R Z2370 u38 38),Z5942,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3223,Z6526,Z3223,Z3223⟩⟩,⟨⟨Z714,(R Z4340 u103 103),(R (R Z7285 u44 44) u82 82),Z714⟩,⟨Z1542,(R Z5095 u106 106),Z1542,Z1542⟩,⟨(R u49 Z2595 49),Z6094,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3380,(R Z6686 u44 44),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3683,Z6945,(R u65 Z63 65)⟩,⟨(R Z1020 u82 82),(R Z4668 u106 106),(R Z7530 u88 88),(R Z1020 u82 82)⟩,⟨Z1897,(R Z5451 u120 120),Z1897,Z1897⟩,⟨(R u113 Z2953 113),Z6248,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3878,(R Z7092 u88 88),(R u15 Z318 15)⟩,⟨(R u26 Z1239 26),(R (R Z4806 u72 72) u106 106),Z7757,(R u26 Z1239 26)⟩,⟨Z2189,(R (R Z5747 u112 112) u120 120),Z2189,Z2189⟩,⟨Z3118,Z6410,Z3118,Z3118⟩⟩,⟨⟨Z576,(R (R Z4112 u76 76) u120 120),(R (R Z7205 u82 82) u88 88),Z576⟩,⟨Z1427,(R (R Z4959 u76 76) u106 106),Z1427,Z1427⟩,⟨(R (R Z2476 u40 40) u44 44),Z6000,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3244 63),Z6560,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4424,(R Z7314 u88 88),(R u15 Z735 15)⟩,⟨Z1628,(R (R Z5165 u103 103) u106 106),Z1628,Z1628⟩,⟨(R Z2669 u20 20),Z6122,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3452,Z6729,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3739,Z6982,(R u65 Z118 65)⟩,⟨(R u22 Z1077 22),(R (R Z4711 u112 112) u120 120),(R Z7564 u88 88),(R u22 Z1077 22)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5591 u106 106),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R Z3012 u106 106),(R Z6295 u88 88),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z379 u40 40),(R Z3980 u72 72),Z7116,(R Z379 u40 40)⟩,⟨(R u26 Z1295 26),(R Z4847 u72 72),(R Z7833 u44 44),(R u26 Z1295 26)⟩,⟨Z2240,(R (R Z5834 u103 103) u112 112),Z2240,Z2240⟩,⟨(R u127 Z3162 127),Z6448,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z643,Z4172,(R Z7225 u82 82),Z643⟩,⟨Z1480,(R (R Z5031 u76 76) u103 103),Z1480,Z1480⟩,⟨(R u113 Z2527 113),(R Z6035 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3262 127),Z6595,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4470,(R Z7409 u88 88),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5192,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2719 49),Z6155,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3538,(R Z6762 u82 82),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3594,(R Z6884 u82 82),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4540 u112 112),(R Z7493 u88 88),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1799 100),(R (R Z5264 u20 20) u112 112),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u63 Z2814 63),(R Z6192 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3799,(R Z7042 u82 82),(R u1 Z201 1)⟩,⟨(R u22 Z1100 22),(R (R Z4746 u72 72) u76 76),Z7641,(R u22 Z1100 22)⟩,⟨Z2102,(R Z5656 u106 106),Z2102,Z2102⟩,⟨(R u127 Z3063 127),(R Z6354 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z463,(R (R Z4034 u72 72) u112 112),Z7160,Z463⟩,⟨Z1355,(R Z4897 u72 72),Z1355,Z1355⟩,⟨Z2348,(R (R Z5869 u112 112) u120 120),Z2348,Z2348⟩,⟨Z3209,Z6495,Z3209,Z3209⟩⟩,⟨⟨Z693,(R (R Z4240 u20 20) u112 112),(R Z7254 u82 82),Z693⟩,⟨(R u26 (R u22 Z1511 22) 26),(R Z5058 u20 20),(R u26 (R u22 Z1511 22) 26),(R u26 (R u22 Z1511 22) 26)⟩,⟨(R u49 Z2548 49),Z6068,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3320,Z6664,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,(R Z6914 u82 82),(R u65 Z34 65)⟩,⟨Z963,(R Z4648 u103 103),(R Z7514 u88 88),Z963⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z5302 u20 20),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R Z2885 u40 40),(R Z6219 u82 82),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u22 Z250 22),Z3858,(R Z7077 u44 44),(R u22 Z250 22)⟩,⟨(R u22 Z1185 22),(R (R Z4773 u20 20) u72 72),Z7721,(R u22 Z1185 22)⟩,⟨Z2142,(R (R Z5728 u103 103) u112 112),Z2142,Z2142⟩,⟨Z3106,(R Z6391 u88 88),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z518 15),(R Z4076 u76 76),(R Z7186 u82 82),(R u15 Z518 15)⟩,⟨Z1394,(R (R Z4924 u20 20) u76 76),Z1394,Z1394⟩,⟨(R u102 Z2383 102),Z5960,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3227,Z6535,Z3227,Z3227⟩⟩,⟨⟨Z719,(R Z4344 u106 106),(R Z7289 u82 82),Z719⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5120 u106 106),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2610 49),Z6100,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3397,Z6695,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3697,(R Z6949 u88 88),(R Z87 u82 82)⟩,⟨(R u22 Z1025 22),(R Z4680 u112 112),(R (R Z7541 u44 44) u88 88),(R u22 Z1025 22)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z5481 u103 103) u106 106),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2961,Z6260,Z2961,Z2961⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3882,Z7096,(R (R Z349 u72 72) u103 103)⟩,⟨Z1277,(R Z4812 u72 72),Z7765,Z1277⟩,⟨(R Z2212 u44 44),(R Z5751 u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3122,Z6416,Z3122,Z3122⟩⟩,⟨⟨(R Z588 u44 44),(R Z4120 u76 76),(R (R (R Z7210 u44 44) u82 82) u88 88),(R Z588 u44 44)⟩,⟨(R Z1442 u90 90),(R (R Z4984 u76 76) u106 106),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u49 Z2509 49),Z6015,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3250 127),Z6566,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4444 u106 106),(R Z7319 u88 88),(R u79 Z742 79)⟩,⟨Z1644,(R Z5173 u106 106),Z1644,Z1644⟩,⟨(R u100 Z2681 100),Z6130,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3460,Z6738,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3756,Z6989,(R u65 Z129 65)⟩,⟨(R u22 Z1081 22),(R Z4720 u112 112),(R Z7573 u44 44),(R u22 Z1081 22)⟩,⟨(R u102 Z1968 102),Z5606,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6304,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z415 1),(R Z3992 u72 72),(R Z7123 u44 44),(R u1 Z415 1)⟩,⟨(R u26 Z1299 26),(R Z4854 u72 72),Z7841,(R u26 Z1299 26)⟩,⟨Z2295,(R Z5842 u106 106),Z2295,Z2295⟩,⟨(R u127 Z3166 127),Z6455,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4180 u120 120),(R (R Z7233 u44 44) u82 82),(R u79 Z648 79)⟩,⟨Z1492,(R (R Z5037 u76 76) u106 106),Z1492,Z1492⟩,⟨(R u113 Z2531 113),Z6040,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3266 63),Z6607,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4488 u106 106),Z7423,(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5218 u20 20) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2732 113),Z6162,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3545,(R Z6793 u88 88),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,Z6895,(R u65 Z20 65)⟩,⟨Z917,Z4548,(R Z7498 u88 88),Z917⟩,⟨(R u100 Z1848 100),(R (R (R Z5285 u20 20) u103 103) u106 106),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u127 Z2847 127),(R Z6198 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z212 1),Z3823,(R (R Z7048 u44 44) u82 82),(R u1 Z212 1)⟩,⟨Z1153,(R (R Z4750 u72 72) u76 76),Z7651,Z1153⟩,⟨Z2108,(R (R Z5680 u103 103) u106 106),Z2108,Z2108⟩,⟨Z3080,(R Z6363 u88 88),Z3080,Z3080⟩⟩,⟨⟨(R u26 Z473 26),(R Z4042 u72 72),(R Z7165 u44 44),(R u26 Z473 26)⟩,⟨Z1370,(R (R Z4901 u72 72) u120 120),Z1370,Z1370⟩,⟨Z2354,Z5874,Z2354,Z2354⟩,⟨Z3214,Z6504,Z3214,Z3214⟩⟩,⟨⟨Z697,(R Z4250 u20 20),(R Z7263 u82 82),Z697⟩,⟨(R u22 Z1515 22),(R (R Z5065 u20 20) u103 103),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2568 113),(R Z6082 u44 44),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3326,(R Z6674 u44 44),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3649,Z6930,(R u1 Z39 1)⟩,⟨Z967,(R Z4656 u106 106),(R Z7521 u88 88),Z967⟩,⟨Z1871,(R (R Z5308 u20 20) u112 112),Z1871,Z1871⟩,⟨(R u49 Z2926 49),(R Z6224 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3864,(R Z7083 u88 88),(R u102 Z282 102)⟩,⟨Z1192,(R (R Z4779 u20 20) u72 72),Z7728,Z1192⟩,⟨Z2146,(R (R Z5734 u106 106) u112 112),Z2146,Z2146⟩,⟨Z3110,(R Z6396 u88 88),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4093 u76 76) u106 106),(R Z7192 u82 82),(R u15 Z531 15)⟩,⟨Z1400,(R (R (R Z4930 u20 20) u76 76) u106 106),Z1400,Z1400⟩,⟨Z2401,Z5968,Z2401,Z2401⟩,⟨(R u63 Z3233 63),Z6547,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z723,(R Z4356 u112 112),(R Z7293 u88 88),Z723⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5134 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2632 113),Z6110,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3420,Z6704,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3706,(R Z6956 u88 88),(R u1 Z91 1)⟩,⟨Z1063,(R Z4696 u112 112),(R Z7556 u88 88),Z1063⟩,⟨(R u102 Z1956 102),(R (R Z5491 u106 106) u120 120),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u26 Z2978 26),(R Z6276 u44 44),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z364,Z3886,Z7104,Z364⟩,⟨(R Z1286 u90 90),(R (R Z4831 u72 72) u106 106),Z7786,(R Z1286 u90 90)⟩,⟨Z2219,(R (R (R Z5819 u103 103) u106 106) u112 112),Z2219,Z2219⟩,⟨(R u63 Z3128 63),(R Z6431 u44 44),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z618,Z4140,(R (R Z7214 u82 82) u88 88),Z618⟩,⟨Z1447,(R Z5000 u76 76),Z1447,Z1447⟩,⟨(R u49 Z2515 49),Z6022,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3254 127),Z6579,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4454 u112 112),(R Z7398 u88 88),(R u79 Z746 79)⟩,⟨(R Z1654 u88 88),(R Z5177 u106 106),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u100 Z2689 100),Z6136,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3465,Z6746,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z146,Z3761,Z6999,Z146⟩,⟨(R u22 Z1085 22),(R Z4728 u120 120),Z7584,(R u22 Z1085 22)⟩,⟨Z1989,(R Z5632 u106 106),Z1989,Z1989⟩,⟨(R u63 Z3024 63),Z6320,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4004 u72 72),Z7131,(R u1 Z426 1)⟩,⟨(R u26 Z1303 26),(R Z4858 u72 72),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2304,(R Z5846 u106 106),Z2304,Z2304⟩,⟨Z3186,Z6463,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z659 79),Z4188,(R Z7237 u82 82),(R u79 Z659 79)⟩,⟨Z1497,(R (R Z5041 u76 76) u106 106),Z1497,Z1497⟩,⟨(R u113 Z2536 113),(R Z6047 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3270 63),(R Z6612 u44 44),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4500 u112 112),Z7442,(R u15 Z764 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5239 u20 20) u103 103),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2743 113),Z6168,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3566,(R Z6804 u88 88),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3618,(R Z6902 u82 82),(R u65 Z24 65)⟩,⟨Z943,(R (R Z4624 u103 103) u106 106),(R Z7502 u88 88),Z943⟩,⟨(R u100 Z1852 100),(R (R Z5292 u20 20) u106 106),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2870,(R Z6203 u82 82),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z226 65),Z3829,(R Z7052 u82 82),(R u65 Z226 65)⟩,⟨Z1171,(R (R Z4760 u72 72) u103 103),(R Z7681 u44 44),Z1171⟩,⟨Z2125,(R (R Z5690 u106 106) u120 120),Z2125,Z2125⟩,⟨(R Z3094 u44 44),(R Z6379 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z481,(R Z4050 u76 76),Z7169,Z481⟩,⟨Z1381,(R Z4906 u76 76),Z1381,Z1381⟩,⟨Z2361,Z5914,Z2361,Z2361⟩,⟨Z3218,(R Z6516 u44 44),Z3218,Z3218⟩⟩,⟨⟨Z708,Z4322,(R Z7279 u82 82),Z708⟩,⟨(R u22 Z1520 22),(R (R Z5070 u20 20) u120 120),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2573 113),Z6088,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3352,(R Z6680 u44 44),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3665,Z6935,(R u1 Z43 1)⟩,⟨Z1016,(R (R Z4662 u106 106) u120 120),(R (R Z7526 u44 44) u88 88),Z1016⟩,⟨(R Z1892 u38 38),(R Z5312 u20 20),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2943 113),(R Z6232 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3874,(R Z7087 u88 88),(R u15 Z302 15)⟩,⟨Z1202,(R (R Z4783 u20 20) u72 72),Z7744,Z1202⟩,⟨Z2156,(R Z5740 u120 120),Z2156,Z2156⟩,⟨Z3114,Z6402,Z3114,Z3114⟩⟩,⟨⟨(R u79 Z556 79),(R Z4100 u76 76),(R Z7201 u82 82),(R u79 Z556 79)⟩,⟨(R u26 Z1407 26),(R (R (R Z4934 u20 20) u76 76) u120 120),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5992,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3238 63),Z6555,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4364,(R Z7308 u88 88),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5143,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2636 113),(R Z6116 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3436,Z6713,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,Z6971,(R u1 Z104 1)⟩,⟨(R Z1071 u86 86),Z4706,(R (R Z7560 u44 44) u88 88),(R Z1071 u86 86)⟩,⟨(R u102 Z1960 102),(R Z5504 u112 112),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u26 Z2984 26),Z6288,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R Z375 u40 40),(R Z3958 u112 112),Z7108,(R Z375 u40 40)⟩,⟨(R u26 Z1291 26),(R Z4837 u72 72),Z7804,(R u26 Z1291 26)⟩,⟨Z2235,(R (R Z5824 u103 103) u112 112),Z2235,Z2235⟩,⟨(R u127 Z3151 127),Z6440,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4148,(R Z7218 u82 82),(R u15 Z630 15)⟩,⟨Z1470,(R (R Z5009 u76 76) u120 120),Z1470,Z1470⟩,⟨(R u49 Z2520 49),Z6030,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3258 127),Z6587,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4462,(R Z7402 u88 88),(R u79 Z750 79)⟩,⟨Z1659,(R Z5188 u112 112),Z1659,Z1659⟩,⟨(R u49 Z2706 49),Z6148,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3505,(R Z6751 u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3765,(R Z7030 u44 44),(R (R Z165 u20 20) u36 36)⟩,⟨(R u22 Z1089 22),(R (R (R Z4734 u20 20) u72 72) u76 76),Z7604,(R u22 Z1089 22)⟩,⟨Z2083,(R Z5637 u106 106),Z2083,Z2083⟩,⟨(R u127 Z3045 127),Z6338,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4008 u72 72),Z7135,(R u65 Z441 65)⟩,⟨(R u26 Z1307 26),(R (R (R Z4885 u72 72) u106 106) u112 112),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2318,(R (R Z5850 u106 106) u120 120),Z2318,Z2318⟩,⟨Z3196,(R Z6475 u44 44),Z3196,Z3196⟩⟩,⟨⟨Z680,(R Z4204 u20 20),(R (R Z7243 u44 44) u82 82),Z680⟩,⟨(R u22 Z1502 22),(R (R Z5047 u76 76) u112 112),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2540 113),Z6054,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3274 63),Z6623,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4508,(R Z7481 u44 44),(R u15 Z768 15)⟩,⟨Z1765,(R (R Z5244 u20 20) u120 120),Z1765,Z1765⟩,⟨Z2753,(R Z6176 u82 82),Z2753,Z2753⟩,⟨Z3574,Z6842,Z3574,Z3574⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34999 ok34999)
