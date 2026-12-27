import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s26884 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 828755800930844714) (lf 57349)) (node (lf 1351843) (lf 1135024766928781398) (lf 1351843) (lf 1351843)) (node (lf 15101173905) (lf 1135030259721961516) (lf 15101173905) (lf 15101173905)) (node (lf 16175177961) (lf 127556167958632) (lf 16175177961) (lf 16175177961))) (node (node (lf 79174032212100) (lf 3211631) (lf 9003056034351061729318) (lf 79174032212100)) (node (lf 63225878437907) (lf 112155286634520) (lf 63225878437907) (lf 63225878437907)) (node (lf 53332287332377) (lf 12885590080) (lf 53332287332377) (lf 53332287332377)) (node (lf 113643749955258445950812216) (lf 1004418178778546244) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1187977) (lf 112163272884248) (lf 1187977) (lf 1187977)) (node (lf 12550824091) (lf 123151745450008) (lf 12550824091) (lf 12550824091)) (node (lf 1925349) (lf 9298167931624653324364) (lf 1925349) (lf 1925349)) (node (lf 1007735) (lf 1044925282631090184) (lf 1007735) (lf 1007735))) (node (node (lf 14698373275) (lf 123156241842228) (lf 14698373275) (lf 14698373275)) (node (lf 1035945575865442498) (lf 112155286732840) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136355549880550) (lf 1004403881369075724) (lf 136355549880550) (lf 136355549880550)) (node (lf 3457297) (lf 7748542315054057996300) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1335435) (lf 3342667) (lf 891813892295540792) (lf 1335435)) (node (lf 1035927981061849222) (lf 702640710196887568) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 102158438020456222141603906) (lf 1080966172666970164) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16443662515) (lf 1004410480183771174) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476885643) (lf 3506553) (lf 7748515314347014651954) (lf 11476885643)) (node (lf 65424633258007) (lf 11677319192) (lf 65424633258007) (lf 65424633258007)) (node (lf 14698569931) (lf 9150666030031676768320) (lf 14698569931) (lf 14698569931)) (node (lf 141303956185305) (lf 1062958370959122502) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1220629) (lf 107214597963816) (lf 1220629) (lf 1220629)) (node (lf 138551351525532) (lf 85767544438812) (lf 138551351525532) (lf 138551351525532)) (node (lf 7852597349) (lf 9150566962934502342742) (lf 7852597349) (lf 7852597349)) (node (lf 2023615) (lf 9002839845076273135624) (lf 2023615) (lf 2023615))) (node (node (lf 10805813389) (lf 13087752250) (lf 10805813389) (lf 10805813389)) (node (lf 129207314800843) (lf 14630469672) (lf 129207314800843) (lf 129207314800843)) (node (lf 1941613) (lf 90169886367764) (lf 1941613) (lf 1941613)) (node (lf 3522845) (lf 891802896105521172) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000375941) (lf 3424599) (lf 972888581193007178) (lf 10000375941)) (node (lf 8633913991695749628042) (lf 79170474770448) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 46734814781461) (lf 112155823800372) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028083) (lf 882798991828877354) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7526974222789667537028) (lf 13086588963) (lf 8707773031077955321912) (lf 7526974222789667537028)) (node (lf 1515577) (lf 1008906378532012056) (lf 1515577) (lf 1515577)) (node (lf 15101173917) (lf 138552290541646) (lf 15101173917) (lf 15101173917)) (node (lf 16980599019) (lf 1044953867785855064) (lf 16980599019) (lf 16980599019))) (node (node (lf 1237015) (lf 105564055535660) (lf 1237015) (lf 1237015)) (node (lf 1581241) (lf 8265006121918684200988) (lf 1581241) (lf 1581241)) (node (lf 1892455) (lf 122606553464840) (lf 1892455) (lf 1892455)) (node (lf 17249050865) (lf 7453151215494289850380) (lf 17249050865) (lf 17249050865))) (node (node (lf 778255) (lf 13826023502) (lf 778255) (lf 778255)) (node (lf 13758980237) (lf 11677319212) (lf 13758980237) (lf 13758980237)) (node (lf 1135039063399416012) (lf 1004413777510744084) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3391789) (lf 7969822183543728963604) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 9002812839971183280166) (lf 13355786375)) (node (lf 11745419407) (lf 918813494458548240) (lf 11745419407) (lf 11745419407)) (node (lf 135804116164807) (lf 8855301946572114755638) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130803) (lf 1099000916571226162) (lf 16712130803) (lf 16712130803))) (node (node (lf 7600842263877932630150) (lf 927831143100301328) (lf 9002983993249698086980) (lf 7600842263877932630150)) (node (lf 66524279119897) (lf 14630469656) (lf 66524279119897) (lf 66524279119897)) (node (lf 1827031) (lf 136354475212896) (lf 1827031) (lf 1827031)) (node (lf 139105067245805) (lf 8559919828922833928200) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 48932092846101) (lf 107214061076526) (lf 48932092846101) (lf 48932092846101)) (node (lf 11953940565910645915652) (lf 3490021416) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1908841) (lf 1004418174752014344) (lf 1908841) (lf 1908841)) (node (lf 3293443) (lf 6789149493632830849036) (lf 3293443) (lf 3293443))) (node (node (lf 4362346525) (lf 113262784577614) (lf 4362346525) (lf 4362346525)) (node (lf 12322920488879339945998) (lf 14362001452) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040911023) (lf 105015709827128) (lf 16040911023) (lf 16040911023)) (node (lf 3473719) (lf 9002956945263654748180) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 286739) (lf 3342661) (lf 1044928583045021738) (lf 286739)) (node (lf 11074289796) (lf 1135030262339436640) (lf 11074289796) (lf 11074289796)) (node (lf 123159128408208) (lf 113261375242286) (lf 123159128408208) (lf 123159128408208)) (node (lf 1974505) (lf 129755191214188) (lf 1974505) (lf 1974505))) (node (node (lf 1138699) (lf 3441009) (lf 7231952432688632627242) (lf 1138699)) (node (lf 837769598262853778) (lf 131948911853592) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12691792317210438565912) (lf 131954281152576) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 136905775554793) (lf 1044942872669577284) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3422724115) (lf 123158389325848) (lf 3422724115) (lf 3422724115)) (node (lf 16845856923) (lf 981902372551442456) (lf 16845856923) (lf 16845856923)) (node (lf 1925351) (lf 1135020364117213262) (lf 1925351) (lf 1925351)) (node (lf 909407) (lf 7969741112153366380552) (lf 909407) (lf 909407))) (node (node (lf 18143888187405) (lf 138546787147828) (lf 18143888187405) (lf 18143888187405)) (node (lf 8486466157489704943750) (lf 837769590141796392) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742763) (lf 891789698409218060) (lf 7315742763) (lf 7315742763)) (node (lf 3195157) (lf 9002920912068589207564) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7158066364012550996100) (lf 3359055) (lf 1044936279626416184) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 8264843985735028801552) (lf 57727112241161) (lf 57727112241161)) (node (lf 102158438020456222074355730) (lf 105558753935412) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315699) (lf 1004418176765280294) (lf 16846315699) (lf 16846315699))) (node (node (lf 1155085) (lf 3375485) (lf 9002902918560800620594) (lf 1155085)) (node (lf 101717107957911) (lf 426008) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698504347) (lf 117661435084876) (lf 14698504347) (lf 14698504347)) (node (lf 9445854497302812360920) (lf 945866978798223434) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 46732801155093) (lf 113262784528424) (lf 46732801155093) (lf 46732801155093)) (node (lf 516155) (lf 95667980976156) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 9150593986731289870426) (lf 7852564549) (lf 7852564549)) (node (lf 2105473) (lf 9002893888271801679880) (lf 2105473) (lf 2105473))) (node (node (lf 1286293) (lf 1008908582051905594) (lf 1286293) (lf 1286293)) (node (lf 8634004080183119200394) (lf 16912449576) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129722662957) (lf 1004393986301149204) (lf 62129722662957) (lf 62129722662957)) (node (lf 3473695) (lf 1044925283436396564) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221666949) (lf 3359067) (lf 972892979239518290) (lf 13221666949)) (node (lf 164933992292364) (lf 100065222246416) (lf 164933992292364) (lf 164933992292364)) (node (lf 64327403610133) (lf 1135020364117164084) (lf 64327403610133) (lf 64327403610133)) (node (lf 138555110105330) (lf 1044957720505810986) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 1171471) (lf 878287698908119056) (lf 8560262128882793775160) (lf 1171471)) (node (lf 66524279136309) (lf 12885426200) (lf 66524279136309) (lf 66524279136309)) (node (lf 123159933714588) (lf 16107044948) (lf 123159933714588) (lf 123159933714588)) (node (lf 16846250203) (lf 1062977062656868447) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838921751) (lf 113260637044780) (lf 5838921751) (lf 5838921751)) (node (lf 1597507) (lf 113260167282716) (lf 1597507) (lf 1597507)) (node (lf 7047274535) (lf 1004400582565707784) (lf 7047274535) (lf 7047274535)) (node (lf 17249018081) (lf 9002677717688710758412) (lf 17249018081) (lf 17249018081))) (node (node (lf 1826977) (lf 14362894422) (lf 1826977) (lf 1826977)) (node (lf 13758980237) (lf 5637570604) (lf 13758980237) (lf 13758980237)) (node (lf 7584211023) (lf 1004421474092253204) (lf 7584211023) (lf 7584211023)) (node (lf 3359023) (lf 7453367392674450538516) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355901063) (lf 3228003) (lf 8707691956389057855526) (lf 13355901063)) (node (lf 8781505959233624260750) (lf 85765396856856) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8191327264458147414166) (lf 136351656640566) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880279) (lf 1004418177973239864) (lf 16577880279) (lf 16577880279))) (node (node (lf 10035172900632860393480) (lf 981891930814890000) (lf 8707836091368343273546) (lf 10035172900632860393480)) (node (lf 66524279021593) (lf 16912449560) (lf 66524279021593) (lf 66524279021593)) (node (lf 1585320401457315872) (lf 138555109113976) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 141304224719085) (lf 6789068426640514777096) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 84628054252200188107210772) (lf 107214061338670) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 112163408068740) (lf 360488) (lf 112163408068740) (lf 112163408068740)) (node (lf 66528037642281) (lf 1044957718224109576) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178761) (lf 9002812825677532119052) (lf 3178761) (lf 3178761))) (node (node (lf 6509830169) (lf 1008919579315667022) (lf 6509830169) (lf 6509830169)) (node (lf 13893197967) (lf 16643981356) (lf 13893197967) (lf 13893197967)) (node (lf 62129856946281) (lf 122608701177924) (lf 62129856946281) (lf 62129856946281)) (node (lf 3440955) (lf 9003056024455457079316) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 891810593760657458) (lf 1204357)) (node (lf 1368103) (lf 79168327057424) (lf 1368103) (lf 1368103)) (node (lf 131956429389968) (lf 138550143057966) (lf 131956429389968) (lf 131956429389968)) (node (lf 7852679219) (lf 134151425392735) (lf 7852679219) (lf 7852679219))) (node (node (lf 2885804043) (lf 3539313) (lf 8560262121186212380714) (lf 2885804043)) (node (lf 8929061901273685835922) (lf 100059182366744) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 136354476007638) (lf 8855355995265201438784) (lf 136354476007638) (lf 136354476007638)) (node (lf 136905775456441) (lf 1062972120760156228) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10403094675) (lf 10940022812) (lf 10403094675) (lf 10403094675)) (node (lf 9224227823600260169882) (lf 1008926169741606936) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990891) (lf 1008923970718318676) (lf 1990891) (lf 1990891)) (node (lf 2105583) (lf 6789203534629336137736) (lf 2105583) (lf 2105583))) (node (node (lf 1279039888305635340) (lf 918841538581725238) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 43435877294091) (lf 12482723880) (lf 43435877294091) (lf 43435877294091)) (node (lf 16846266603) (lf 972854491702034444) (lf 16846266603) (lf 16846266603)) (node (lf 3375385) (lf 9002983962463372509196) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630585349) (lf 3539279) (lf 945863684893851716) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 9664004112) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 981902380672499858) (lf 13690830900) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 68727329415221) (lf 1044926379995160614) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 42333143965709) (lf 3473789) (lf 7453367412465659838520) (lf 42333143965709)) (node (lf 135802102669463) (lf 119852807651352) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956382669815962) (lf 136353133035596) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445854497302006923448) (lf 1098989367538212938) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 83418980840614172431630340) (lf 123156241842216) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1564859) (lf 927827290380206108) (lf 1564859) (lf 1564859)) (node (lf 15638241445) (lf 9298276037806919712880) (lf 15638241445) (lf 15638241445)) (node (lf 8658067521) (lf 9002956938666584981512) (lf 8658067521) (lf 8658067521))) (node (node (lf 270351) (lf 12886237248) (lf 270351) (lf 270351)) (node (lf 59928551710789) (lf 1135019264605519912) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792233005) (lf 828743699524943892) (lf 68726792233005) (lf 68726792233005)) (node (lf 3260711) (lf 9002758786880050085908) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1006706695) (lf 3490139) (lf 1062968270321975384) (lf 1006706695)) (node (lf 61026049777679) (lf 112159850332176) (lf 61026049777679) (lf 61026049777679)) (node (lf 65426915254343) (lf 1135030259721961524) (lf 65426915254343) (lf 65426915254343)) (node (lf 2023543) (lf 882803388063408178) (lf 2023543) (lf 2023543))) (node (node (lf 5301723147) (lf 107212047745040) (lf 9003074058645175894072) (lf 5301723147)) (node (lf 31339772715033) (lf 1008911876090232856) (lf 31339772715033) (lf 31339772715033)) (node (lf 138553499156636) (lf 123159664394326) (lf 138553499156636) (lf 138553499156636)) (node (lf 68727732084845) (lf 1099008066416705644) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14429642887) (lf 119857706909740) (lf 14429642887) (lf 14429642887)) (node (lf 680003) (lf 123155772080156) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 882810539452432392) (lf 15638257863) (lf 15638257863)) (node (lf 17248821441) (lf 828752500785348620) (lf 17248821441) (lf 17248821441))) (node (node (lf 1826971) (lf 16107724912) (lf 1826971) (lf 1826971)) (node (lf 1941709) (lf 12482723884) (lf 1941709) (lf 1941709)) (node (lf 110620845065368920025317422) (lf 1062972117538930708) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3506479) (lf 9002893894868871446548) (lf 3506479) (lf 3506479)))) (node (node (node (lf 22541666164741) (lf 3178857) (lf 8560199068592405823526) (lf 22541666164741)) (node (lf 16174817425) (lf 85767544340504) (lf 16174817425) (lf 16174817425)) (node (lf 1777753) (lf 105565599039546) (lf 1777753) (lf 1777753)) (node (lf 66528440393833) (lf 1062950674377465912) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1224996691971768328) (lf 1116999919636250640) (lf 8707836095766389784658) (lf 1224996691971768328)) (node (lf 136352328261814) (lf 1008918473160097816) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843417) (lf 1008918473160163404) (lf 1843417) (lf 1843417)) (node (lf 16980549869) (lf 9002677715489687502856) (lf 16980549869) (lf 16980549869))) (node (node (lf 3959660571) (lf 105564055535668) (lf 3959660571) (lf 3959660571)) (node (lf 1630279) (lf 131948911886376) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860044840) (lf 1099000913752653832) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3293449) (lf 8560117989505461846028) (lf 3293449) (lf 3293449))) (node (node (lf 10805813393) (lf 1135020368882270286) (lf 10805813393) (lf 10805813393)) (node (lf 8781650092016033906830) (lf 1117004865827602476) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657386792662171752) (lf 111063493541962) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3375425) (lf 828753601907589158) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204359) (lf 3195211) (lf 1044932981091532850) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 963849490866044944) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 50033483997203) (lf 1008906378532012084) (lf 50033483997203) (lf 50033483997203)) (node (lf 7718199347) (lf 860288695038050342) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476770955) (lf 3252619) (lf 8707691962986127622194) (lf 11476770955)) (node (lf 64325255864341) (lf 5637505048) (lf 64325255864341) (lf 64325255864341)) (node (lf 1794139) (lf 8855401031261475225664) (lf 1794139) (lf 1794139)) (node (lf 141303956283577) (lf 1004418178912763974) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14161207443) (lf 1008895937198424092) (lf 14161207443) (lf 14161207443)) (node (lf 16980123805) (lf 1135039055815114776) (lf 16980123805) (lf 16980123805)) (node (lf 1990819) (lf 1117015860944044116) (lf 1990819) (lf 1990819)) (node (lf 2056431) (lf 7748461248061741924360) (lf 2056431) (lf 2056431))) (node (node (lf 10537361557) (lf 1008906383028650038) (lf 10537361557) (lf 10537361557)) (node (lf 99739700883462732043010058) (lf 1135012667535654952) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943787) (lf 1062926485121916940) (lf 16040943787) (lf 16040943787)) (node (lf 3375389) (lf 765702106538917908) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9463472261) (lf 3277139) (lf 909835987386449990) (lf 9463472261)) (node (lf 837765199679471754) (lf 837748699420852240) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 48933972369477) (lf 15033172020) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727329169461) (lf 1099000915765919782) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 81000833945388945089052676) (lf 3383707) (lf 8707746009480191049784) (lf 81000833945388945089052676)) (node (lf 9076653869361651925158) (lf 864791188308672536) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980336845) (lf 119860592590926) (lf 16980336845) (lf 16980336845)) (node (lf 8389615675) (lf 1044950569250971730) (lf 8389615675) (lf 8389615675))) (node (node (lf 10470203538) (lf 10939170860) (lf 10470203538) (lf 10470203538)) (node (lf 1441187619047669792) (lf 1134992876326256668) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16443547845) (lf 666607518017028104) (lf 16443547845) (lf 16443547845)) (node (lf 8657969249) (lf 8707908112678497615880) (lf 8657969249) (lf 8657969249))) (node (node (lf 778267) (lf 1008911880586788928) (lf 778267) (lf 778267)) (node (lf 1495254455082893380) (lf 1080987063388209192) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 110016824868412175078228012) (lf 1004410478975811604) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3195179) (lf 7231925398996240449556) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4765048839) (lf 3408225) (lf 1099008062457282668) (lf 4765048839)) (node (lf 11142328850567594819598) (lf 119856431841296) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 135804250415315) (lf 105565330604086) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986896983) (lf 1004411580500721714) (lf 7986896983) (lf 7986896983))) (node (node (lf 11745239183) (lf 878304191582781456) (lf 7969939303522319876164) (lf 11745239183)) (node (lf 35737953542169) (lf 13690830872) (lf 35737953542169) (lf 35737953542169)) (node (lf 778327) (lf 123159932829786) (lf 778327) (lf 778327)) (node (lf 1711438235534573684) (lf 6789032397843495747592) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 48929945346069) (lf 131952334995500) (lf 48929945346069) (lf 48929945346069)) (node (lf 1728707) (lf 927827290783072284) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 1004411577682149384) (lf 16577781959) (lf 16577781959)) (node (lf 3219847) (lf 972867688861466636) (lf 3219847) (lf 3219847))) (node (node (lf 1826959) (lf 963882483530252364) (lf 1826959) (lf 1826959)) (node (lf 13758931085) (lf 1116998268757737516) (lf 13758931085) (lf 13758931085)) (node (lf 16175194287) (lf 105014770303018) (lf 16175194287) (lf 16175194287)) (node (lf 3309875) (lf 8707773011286746021908) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9740061023700435124228) (lf 3178861) (lf 9002956955159259398182) (lf 9740061023700435124228)) (node (lf 16107700368) (lf 2953117720) (lf 16107700368) (lf 16107700368)) (node (lf 66526963769431) (lf 131953878499386) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528306077753) (lf 909834889686761540) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9731940489) (lf 107214061027352) (lf 9003074076237361938520) (lf 9731940489)) (node (lf 1531963) (lf 963883575726948376) (lf 1531963) (lf 1531963)) (node (lf 843877) (lf 9150548943038434689100) (lf 843877) (lf 843877)) (node (lf 1056891) (lf 828752500516913160) (lf 1056891) (lf 1056891))) (node (node (lf 10537361555) (lf 113262784528436) (lf 10537361555) (lf 10537361555)) (node (lf 12027736546106338197510) (lf 819750793317302312) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1117024664621465828) (lf 90169349496844) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3326221) (lf 7969876222341210996748) (lf 3326221) (lf 3326221))) (node (node (lf 15100813457) (lf 123158389325908) (lf 15100813457) (lf 15100813457)) (node (lf 16175079631) (lf 138546787287084) (lf 16175079631) (lf 16175079631)) (node (lf 16175194349) (lf 115459727548498) (lf 16175194349) (lf 16175194349)) (node (lf 3506497) (lf 1044926384021766182) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 90117) (lf 3227973) (lf 882798996459388970) (lf 90117)) (node (lf 1368227) (lf 1008926169741606947) (lf 1368227) (lf 1368227)) (node (lf 16174915729) (lf 102266258800686) (lf 16174915729) (lf 16174915729)) (node (lf 17248952557) (lf 127554355527775) (lf 17248952557) (lf 17248952557))) (node (node (lf 9195012228) (lf 3285391) (lf 6789203553321033809962) (lf 9195012228)) (node (lf 92487031301390908245950482) (lf 5637472280) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 66526426865689) (lf 117660629778496) (lf 66526426865689) (lf 66526426865689)) (node (lf 113643491687329514818043960) (lf 972885278027612228) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1319057) (lf 113262784528408) (lf 1319057) (lf 1319057)) (node (lf 16845856947) (lf 131948912214040) (lf 16845856947) (lf 16845856947)) (node (lf 1990885) (lf 981897974504915022) (lf 1990885) (lf 1990885)) (node (lf 1007727) (lf 1062939681140604936) (lf 1007727) (lf 1007727))) (node (node (lf 8043618171440365453450) (lf 123158389325876) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 963883583311200390) (lf 5637570600) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136355549880548) (lf 882810539720867852) (lf 136355549880548) (lf 136355549880548)) (node (lf 3490065) (lf 7969903243938975268876) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1597579) (lf 3391821) (lf 909828290805055544) (lf 1597579)) (node (lf 8486322024707295297670) (lf 7084252365015470014480) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102157552558725185994768402) (lf 1135009369000722484) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880275) (lf 1004411579695415334) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624369291) (lf 3539321) (lf 7969876243231931924530) (lf 13624369291)) (node (lf 93696104730989123407855638) (lf 963865983540641816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16846119123) (lf 9298239982621621616704) (lf 16846119123) (lf 16846119123)) (node (lf 141303956185273) (lf 1062972120894373958) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 46730922074131) (lf 105564055535656) (lf 46730922074131) (lf 46730922074131)) (node (lf 16912957596) (lf 85765396987932) (lf 16912957596) (lf 16912957596)) (node (lf 7047258181) (lf 9150593984532266614870) (lf 7047258181) (lf 7047258181)) (node (lf 1958111) (lf 7453367386077380771848) (lf 1958111) (lf 1958111))) (node (node (lf 1319069) (lf 927843788759089210) (lf 1319069) (lf 1319069)) (node (lf 120410416439435) (lf 15033172008) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727060930667) (lf 122606553563156) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359007) (lf 909817294615035924) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074117765) (lf 3178841) (lf 1044946175231066186) (lf 11074117765)) (node (lf 59926403964941) (lf 981863889644191760) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327135158293) (lf 1008918473160097844) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028069) (lf 1004410480452206634) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 918813498284261508) (lf 1597475) (lf 7969939296925250109496) (lf 918813498284261508)) (node (lf 35737953558581) (lf 1080963973643681816) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980385949) (lf 14362001492) (lf 16980385949) (lf 16980385949)) (node (lf 16980599003) (lf 1044957723592818776) (lf 16980599003) (lf 16980599003))) (node (node (lf 3691192343) (lf 1335340) (lf 3691192343) (lf 3691192343)) (node (lf 1581217) (lf 8855301932278463594524) (lf 1581217) (lf 1581217)) (node (lf 7449944167) (lf 860278797419986952) (lf 7449944167) (lf 7449944167)) (node (lf 17249050849) (lf 7748299120674179547148) (lf 17249050849) (lf 17249050849))) (node (node (lf 86441664369572614215221262) (lf 688163) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13758980293) (lf 100059182432300) (lf 13758980293) (lf 13758980293)) (node (lf 1135037413930598604) (lf 945837291984273428) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3440941) (lf 8560117993903508357140) (lf 3440941) (lf 3440941)))) (node (node (node (lf 11208351879) (lf 3539297) (lf 7231952430489609371686) (lf 11208351879)) (node (lf 16040452263) (lf 927820693713305616) (lf 16040452263) (lf 16040452263)) (node (lf 135804116164759) (lf 9150449851752004452406) (lf 135804116164759) (lf 135804116164759)) (node (lf 16712130791) (lf 882810542673657912) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187857) (lf 927848735286345744) (lf 8707908145663846449220) (lf 1187857)) (node (lf 35737953443865) (lf 15033171992) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827023) (lf 138553498501216) (lf 1827023) (lf 1827023)) (node (lf 16980599029) (lf 8707493781512778776584) (lf 16980599029) (lf 16980599029))) (node (node (lf 48930482233353) (lf 878301994572759086) (lf 48930482233353) (lf 48930482233353)) (node (lf 97926681115943859833552900) (lf 100059182366760) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 62129454243881) (lf 972852292678778888) (lf 62129454243881) (lf 62129454243881)) (node (lf 3318163) (lf 8560036924712169029644) (lf 3318163) (lf 3318163))) (node (node (lf 6509830173) (lf 963883583041880142) (lf 6509830173) (lf 6509830173)) (node (lf 12322920488879339913230) (lf 14630469676) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040714415) (lf 122607895871544) (lf 16040714415) (lf 16040714415)) (node (lf 3522871) (lf 8560262109091584475156) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 1098971778573565994) (lf 77978150488493595035746308)) (node (lf 15302172834) (lf 1135043458626453624) (lf 15302172834) (lf 15302172834)) (node (lf 131955221430416) (lf 123156980039726) (lf 131955221430416) (lf 131955221430416)) (node (lf 2105585) (lf 129753378816095) (lf 2105585) (lf 2105585))) (node (node (lf 1006739467) (lf 3457393) (lf 7969822195638356869162) (lf 1006739467)) (node (lf 1089973376620322978) (lf 136347495235608) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 136904298930391) (lf 136352327729216) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905775554777) (lf 1044957722250641476) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 5570207763) (lf 138551552344088) (lf 5570207763) (lf 5570207763)) (node (lf 102816351084699) (lf 1008923970718318616) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990887) (lf 8265123242996786741326) (lf 1990887) (lf 1990887)) (node (lf 115457138689183988937637950) (lf 8707610875103090622472) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10477894764999764770828) (lf 138551552344116) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1663051) (lf 864791188308672552) (lf 1663051) (lf 1663051)) (node (lf 8255266891) (lf 1004411577950584844) (lf 8255266891) (lf 8255266891)) (node (lf 3277077) (lf 8707809035685718540300) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1089541) (lf 3408207) (lf 1062950678135930936) (lf 1089541)) (node (lf 57728185999369) (lf 79168327188496) (lf 57728185999369) (lf 57728185999369)) (node (lf 133605361377491) (lf 1008911876090232884) (lf 133605361377491) (lf 133605361377491)) (node (lf 16309182643) (lf 972868785353195558) (lf 16309182643) (lf 16309182643))) (node (node (lf 24740152582155) (lf 3391869) (lf 9002920932959310135346) (lf 24740152582155)) (node (lf 135802102669491) (lf 112155286732824) (lf 135802102669491) (lf 135802102669491)) (node (lf 120410684874907) (lf 119860458373196) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445854497302812360888) (lf 972888576562495562) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 46732801187861) (lf 13086916648) (lf 46732801187861) (lf 46732801187861)) (node (lf 516151) (lf 837755296490618908) (lf 516151) (lf 516151)) (node (lf 15906709733) (lf 9150666047623862812768) (lf 15906709733) (lf 15906709733)) (node (lf 8658067577) (lf 9002902895471056437256) (lf 8658067577) (lf 8658067577))) (node (node (lf 1286285) (lf 1008913531397734458) (lf 1286285) (lf 1286285)) (node (lf 8634058123378647646346) (lf 1008918473160097832) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 68727060930637) (lf 1004396185324437524) (lf 68727060930637) (lf 68727060930637)) (node (lf 3490079) (lf 1062939681945911316) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221798021) (lf 3391835) (lf 1044950573277577298) (lf 13221798021)) (node (lf 1433647) (lf 102264245534736) (lf 1433647) (lf 1433647)) (node (lf 64327135043605) (lf 131948912214068) (lf 64327135043605) (lf 64327135043605)) (node (lf 136355885498596) (lf 1062942977796333610) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 3154255887) (lf 89619861667856) (lf 8707836081472738623544) (lf 3154255887)) (node (lf 35737953558569) (lf 918839882200645656) (lf 35737953558569) (lf 35737953558569)) (node (lf 138553499271324) (lf 16643981396) (lf 138553499271324) (lf 138553499271324)) (node (lf 16846119099) (lf 1062977070374420584) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282159251) (lf 113262784528428) (lf 12282159251) (lf 12282159251)) (node (lf 565315) (lf 10469670940) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 828737102455177224) (lf 6912794663) (lf 6912794663)) (node (lf 17249018049) (lf 747687707492532236) (lf 17249018049) (lf 17249018049))) (node (node (lf 1269911) (lf 14631329882) (lf 1269911) (lf 1269911)) (node (lf 1679557) (lf 864791188308672556) (lf 1679557) (lf 1679557)) (node (lf 7584210991) (lf 1044916484390510612) (lf 7584210991) (lf 7584210991)) (node (lf 3408175) (lf 7748515297854340235284) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13356032135) (lf 3260771) (lf 8560172046994641551398) (lf 13356032135)) (node (lf 12953444497) (lf 864776894657298456) (lf 12953444497) (lf 12953444497)) (node (lf 9076798002144061571222) (lf 8265060179407863906358) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781975) (lf 972882535221231672) (lf 16577781975) (lf 16577781975))) (node (node (lf 1224988445433233416) (lf 1008895936393117712) (lf 9002983996548232970314) (lf 1224988445433233416)) (node (lf 136902151184567) (lf 112155823800344) (lf 136902151184567) (lf 136902151184567)) (node (lf 12987084341976450662432) (lf 927853679062138956) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 17249050869) (lf 7231790284410349322248) (lf 17249050869) (lf 17249050869))) (node (node (lf 84628054252196339615170568) (lf 963877534318641198) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1026932878448541828) (lf 112155286667304) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13282196226605860044900) (lf 1062924286098661384) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3211529) (lf 7231952416195958210572) (lf 3211529) (lf 3211529))) (node (node (lf 4362346513) (lf 1080977173353726030) (lf 4362346513) (lf 4362346513)) (node (lf 16040714439) (lf 16912449580) (lf 16040714439) (lf 16040714439)) (node (lf 70926084186217) (lf 108864470286406) (lf 70926084186217) (lf 70926084186217)) (node (lf 3506491) (lf 9003074038853966594068) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335429) (lf 3293511) (lf 909824992270172210) (lf 1335429)) (node (lf 30239724216359) (lf 864770297587499024) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728595) (lf 9150512897748741242926) (lf 1728595) (lf 1728595)) (node (lf 7986896979) (lf 134155385208948) (lf 7986896979) (lf 7986896979))) (node (node (lf 5033287691) (lf 3178869) (lf 9003056036550084984874) (lf 5033287691)) (node (lf 31339638579221) (lf 105557411594264) (lf 31339638579221) (lf 31339638579221)) (node (lf 16644776150) (lf 9150503900445091135552) (lf 16644776150) (lf 16644776150)) (node (lf 136905775325369) (lf 1098986069003329604) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12013707411) (lf 13087506460) (lf 12013707411) (lf 12013707411)) (node (lf 12953542813) (lf 1135026961187029016) (lf 12953542813) (lf 12953542813)) (node (lf 1925315) (lf 1008926169741606996) (lf 1925315) (lf 1925315)) (node (lf 2105567) (lf 7231925392399170682888) (lf 2105567) (lf 2105567))) (node (node (lf 1279038238836817932) (lf 927841589735833654) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 58829979639883) (lf 12885426216) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726091) (lf 1004421473555382284) (lf 15906726091) (lf 15906726091)) (node (lf 3424537) (lf 8707908114877520871436) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409392645) (lf 3162451) (lf 972885282658123844) (lf 1409392645)) (node (lf 90068884532266470469812234) (lf 9664036880) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1089988771729391762) (lf 13825065012) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727597867093) (lf 1044957720237375526) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 42334217707533) (lf 3506557) (lf 7748515317645549535288) (lf 42334217707533)) (node (lf 100617327796375) (lf 123151745187864) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101288653) (lf 138552156323916) (lf 15101288653) (lf 15101288653)) (node (lf 9445854496202495295672) (lf 1099000918181838922) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 83418980840616371454885892) (lf 131954482479144) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1564855) (lf 981870486713958428) (lf 1564855) (lf 1564855)) (node (lf 16443613413) (lf 122605479125012) (lf 16443613413) (lf 16443613413)) (node (lf 8658034801) (lf 8560262102494514708488) (lf 8658034801) (lf 8658034801))) (node (node (lf 778273) (lf 13087801408) (lf 778273) (lf 778273)) (node (lf 42336231399437) (lf 117653516222504) (lf 42336231399437) (lf 42336231399437)) (node (lf 110016824881924623630630988) (lf 828743701672427540) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3309863) (lf 6789167512429386874900) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617319431) (lf 3539291) (lf 1098997067341004888) (lf 2617319431)) (node (lf 11142112669538808283150) (lf 113259361976336) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 103367511432038939215151126) (lf 1135039055815114804) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147507) (lf 882810542271004722) (lf 8121147507) (lf 8121147507))) (node (node (lf 3154239495) (lf 107212047810576) (lf 7969903274725300846660) (lf 3154239495)) (node (lf 66524279136297) (lf 1080969471201902616) (lf 66524279136297) (lf 66524279136297)) (node (lf 1826911) (lf 131955757547606) (lf 1826911) (lf 1826911)) (node (lf 70926889558125) (lf 5460866824533992112136) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14429905047) (lf 119859854393388) (lf 14429905047) (lf 14429905047)) (node (lf 1614019) (lf 131951865233436) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 882780300131205128) (lf 15638257831) (lf 15638257831)) (node (lf 3162371) (lf 882795696313892876) (lf 3162371) (lf 3162371))) (node (node (lf 1237135) (lf 927853686511222860) (lf 1237135) (lf 1237135)) (node (lf 1679501) (lf 102260219002924) (lf 1679501) (lf 1679501)) (node (lf 16175194347) (lf 1099000914557960212) (lf 16175194347) (lf 16175194347)) (node (lf 3522863) (lf 9002902902068126203924) (lf 3522863) (lf 3522863)))) (node (node (node (lf 22541666230281) (lf 3211625) (lf 8707773021182350671910) (lf 22541666230281)) (node (lf 12886327440) (lf 1008892084880637976) (lf 12886327440) (lf 12886327440)) (node (lf 53332287348821) (lf 112162668904506) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528440295513) (lf 1099000916973879352) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 9731956877) (lf 1135014318145765392) (lf 9002984000946279481426) (lf 9731956877)) (node (lf 16644513974) (lf 1117004865827602456) (lf 16644513974) (lf 16644513974)) (node (lf 17248821465) (lf 1080976068271833164) (lf 17248821465) (lf 17248821465)) (node (lf 16980549869) (lf 747687707224096776) (lf 16980549869) (lf 16980549869))) (node (node (lf 6107144219) (lf 1597492) (lf 6107144219) (lf 6107144219)) (node (lf 47834057990151) (lf 136347495268392) (lf 47834057990151) (lf 47834057990151)) (node (lf 13282196226605860028456) (lf 666609717040283660) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3326217) (lf 8707691942095406694412) (lf 3326217) (lf 3326217))) (node (node (lf 12953329821) (lf 117660831105108) (lf 12953329821) (lf 12953329821)) (node (lf 15101190349) (lf 117653516222508) (lf 15101190349) (lf 15101190349)) (node (lf 1657395039200723052) (lf 111061681037386) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3408193) (lf 891803996690890790) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335431) (lf 3244363) (lf 1062947379601047602) (lf 1335431)) (node (lf 819750800901554310) (lf 1008885487810838544) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 50033618214931) (lf 1080963973643681844) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577896691) (lf 1004403883113906214) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624254603) (lf 3277175) (lf 9002839868166017318962) (lf 13624254603)) (node (lf 1499191) (lf 117653515894808) (lf 1499191) (lf 1499191)) (node (lf 50033349713947) (lf 8855419045659984740416) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905641238745) (lf 972886377539240006) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12013756563) (lf 10939105320) (lf 12013756563) (lf 12013756563)) (node (lf 12886425756) (lf 1135043453861691416) (lf 12886425756) (lf 12886425756)) (node (lf 8929278100447367282850) (lf 1135030259721961556) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056383) (lf 7969822176946659196936) (lf 2056383) (lf 2056383))) (node (node (lf 10537361557) (lf 1008913531129298998) (lf 10537361557) (lf 10537361557)) (node (lf 99740291179273090748661770) (lf 13690830888) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846250187) (lf 1098955282677751820) (lf 16846250187) (lf 16846250187)) (node (lf 3391773) (lf 801730903557947412) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000343173) (lf 3293523) (lf 972886382169751622) (lf 10000343173)) (node (lf 1053944579064422562) (lf 9664102416) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 64327403610195) (lf 16107044916) (lf 64327403610195) (lf 64327403610195)) (node (lf 112434676557187077582389332) (lf 1004400584847409194) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 81000834017446539126980612) (lf 3408255) (lf 9002893914660080746552) (lf 81000834017446539126980612)) (node (lf 9076653869361651925142) (lf 12214255640) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14698520733) (lf 123159127523406) (lf 14698520733) (lf 14698520733)) (node (lf 8255332443) (lf 1044957723190165586) (lf 8255332443) (lf 8255332443))) (node (node (lf 10000416900) (lf 13086654508) (lf 10000416900) (lf 10000416900)) (node (lf 1441222253865320504) (lf 7084369465202851627036) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 16443547813) (lf 1004384089891045384) (lf 16443547813) (lf 16443547813)) (node (lf 8657969217) (lf 738671712144621580) (lf 8657969217) (lf 8657969217))) (node (node (lf 188431) (lf 13690830883) (lf 188431) (lf 188431)) (node (lf 13758980293) (lf 1135030259721961512) (lf 13758980293) (lf 13758980293)) (node (lf 9298240007368016167116) (lf 891794096455729172) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3309867) (lf 9002812830075578630164) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9597689991) (lf 3440993) (lf 6789167522324991524902) (lf 9597689991)) (node (lf 11745452199) (lf 123154966773776) (lf 11745452199) (lf 11745452199)) (node (lf 119311441748119) (lf 7527136373262611120182) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798679) (lf 1004418177570586674) (lf 7986798679) (lf 7986798679))) (node (node (lf 13892722831) (lf 10939924496) (lf 8707809066472044118084) (lf 13892722831)) (node (lf 66524816023605) (lf 13825064984) (lf 66524816023605) (lf 66524816023605)) (node (lf 778319) (lf 131956025983066) (lf 778319) (lf 778319)) (node (lf 1711438235534573676) (lf 7231754255613330292744) (lf 1711438235534573676) (lf 1711438235534573676))) (node (node (lf 48929945346057) (lf 131954482479148) (lf 48929945346057) (lf 48929945346057)) (node (lf 1613893) (lf 8043708243428550230044) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 909801897895477256) (lf 16577781927) (lf 16577781927)) (node (lf 3252619) (lf 1044925282899525644) (lf 3252619) (lf 3252619))) (node (node (lf 8191210140627507527822) (lf 981896882039767116) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15906480269) (lf 13690830892) (lf 15906480269) (lf 15906480269)) (node (lf 16040943823) (lf 122606956347434) (lf 16040943823) (lf 16040943823)) (node (lf 3326259) (lf 9002920916466635718676) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9740061028098481635332) (lf 3244397) (lf 8560262118987189125158) (lf 9740061028098481635332)) (node (lf 1466419) (lf 3489988632) (lf 1466419) (lf 1466419)) (node (lf 53332287348761) (lf 8265060181606887161914) (lf 53332287348761) (lf 53332287348761)) (node (lf 66528305946681) (lf 909834883244310596) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10805715085) (lf 102265520603160) (lf 9003074085033454960744) (lf 10805715085)) (node (lf 11585104751532957909018) (lf 1135020364117164056) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 942181) (lf 8265123241897275113548) (lf 942181) (lf 942181)) (node (lf 1056887) (lf 882795696045457416) (lf 1056887) (lf 1056887))) (node (node (lf 12550643867) (lf 13086916660) (lf 12550643867) (lf 12550643867)) (node (lf 12027736550504384708614) (lf 837765192095219752) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1117024664621465828) (lf 122606553497612) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3375377) (lf 8560172032700990390284) (lf 3375377) (lf 3375377))) (node (node (lf 319523) (lf 131954482479188) (lf 319523) (lf 319523)) (node (lf 15101190289) (lf 1008923970718318636) (lf 15101190289) (lf 15101190289)) (node (lf 16175194345) (lf 122609640702034) (lf 16175194345) (lf 16175194345)) (node (lf 3522881) (lf 1062940782531280934) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 155653) (lf 3260741) (lf 891806195714146346) (lf 155653)) (node (lf 1400995) (lf 1080983770423492698) (lf 1400995) (lf 1400995)) (node (lf 16175079569) (lf 105564793733166) (lf 16175079569) (lf 16175079569)) (node (lf 1974509) (lf 127558315442280) (lf 1974509) (lf 1974509))) (node (node (lf 9664798854) (lf 3375473) (lf 7231925411090868355114) (lf 9664798854)) (node (lf 92487031319405306755432466) (lf 117653515862040) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 66526963769369) (lf 119859653066816) (lf 66526963769369) (lf 66526963769369)) (node (lf 113643749955258445145505848) (lf 1004421477313478724) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1204243) (lf 119859854393368) (lf 1204243) (lf 1204243)) (node (lf 12550758555) (lf 136347495596056) (lf 12550758555) (lf 12550758555)) (node (lf 1876163) (lf 1008919572671791182) (lf 1876163) (lf 1876163)) (node (lf 1007711) (lf 1098968478159634440) (lf 1007711) (lf 1007711))) (node (node (lf 1286173) (lf 131954482479156) (lf 1286173) (lf 1286173)) (node (lf 1035941177349128326) (lf 123151745187880) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449976939) (lf 882782499154460684) (lf 7449976939) (lf 7449976939)) (node (lf 3522833) (lf 8560199054298754662412) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1335443) (lf 3457357) (lf 945857087824085048) (lf 1335443)) (node (lf 31338833174537) (lf 85771570872336) (lf 31338833174537) (lf 31338833174537)) (node (lf 102158438002440724053245970) (lf 12885426228) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880243) (lf 909818390569893926) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624500363) (lf 3187075) (lf 8560172053591711318066) (lf 13624500363)) (node (lf 93696104730989123407757334) (lf 100059182432280) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14698569883) (lf 113263388508236) (lf 14698569883) (lf 14698569883)) (node (lf 141303956054201) (lf 1098987168514957382) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 29139004497941) (lf 1335336) (lf 29139004497941) (lf 29139004497941)) (node (lf 16913006748) (lf 10469343260) (lf 16913006748) (lf 16913006748)) (node (lf 7852630117) (lf 9298167937122211463254) (lf 7852630117) (lf 7852630117)) (node (lf 1958079) (lf 7748515291257270468616) (lf 1958079) (lf 1958079))) (node (node (lf 10537312397) (lf 927848738104918074) (lf 10537312397) (lf 10537312397)) (node (lf 8634058124478226456770) (lf 16107044904) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 62129722712109) (lf 860278798225293332) (lf 62129722712109) (lf 62129722712109)) (node (lf 3408159) (lf 945846091634065428) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221601413) (lf 3211609) (lf 1062960573740580938) (lf 13221601413)) (node (lf 164933992292394) (lf 1080943082922737680) (lf 164933992292394) (lf 164933992292394)) (node (lf 64327403610181) (lf 1080976068271767604) (lf 64327403610181) (lf 64327403610181)) (node (lf 1135043461982863588) (lf 1004411579963850794) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 918820095555379338) (lf 89619861536784) (lf 8707809059874974351416) (lf 918820095555379338)) (node (lf 31339772813353) (lf 1116992771199516696) (lf 31339772813353) (lf 31339772813353)) (node (lf 16980222109) (lf 14630469716) (lf 16980222109) (lf 16980222109)) (node (lf 16980598971) (lf 1062968266563772504) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838675991) (lf 1597484) (lf 5838675991) (lf 5838675991)) (node (lf 2105537) (lf 9150449837458353291292) (lf 2105537) (lf 2105537)) (node (lf 7986815079) (lf 747672311309844488) (lf 7986815079) (lf 7986815079)) (node (lf 17249050817) (lf 7969660049559096819724) (lf 17249050817) (lf 17249050817))) (node (node (lf 1319063) (lf 1335380) (lf 1319063) (lf 1319063)) (node (lf 112713566560397) (lf 105557411659820) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135039063399366860) (lf 1004418175557320724) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3506477) (lf 8707691946493453205524) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13355835527) (lf 3162467) (lf 7969822193439333613606) (lf 13355835527)) (node (lf 131403384971431) (lf 8265123208911926280208) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804116066455) (lf 117659958689846) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130775) (lf 1004410481391730744) (lf 16712130775) (lf 16712130775))) (node (node (lf 9346855575561) (lf 107212048072720) (lf 9003056050843736145988) (lf 9346855575561)) (node (lf 66524816023593) (lf 16107044888) (lf 66524816023593) (lf 66524816023593)) (node (lf 1843297) (lf 136355548954736) (lf 1843297) (lf 1843297)) (node (lf 16980599029) (lf 738671711876186120) (lf 16980599029) (lf 16980599029))) (node (node (lf 48932092846089) (lf 11678277678) (lf 48932092846089) (lf 48932092846089)) (node (lf 125907840311429) (lf 102258474057768) (lf 125907840311429) (lf 125907840311429)) (node (lf 66527500754985) (lf 1004421473286946824) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326211) (lf 8707610877302113878028) (lf 3326211) (lf 3326211))) (node (node (lf 2214797329) (lf 981897979403911246) (lf 2214797329) (lf 2214797329)) (node (lf 13893198023) (lf 15033172012) (lf 13893198023) (lf 13893198023)) (node (lf 8855513644349823500462) (lf 107764958658628) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3359035) (lf 8707836061681529323540) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 828760198977355826) (lf 1106053)) (node (lf 125355399856260) (lf 702640708586242064) (lf 125355399856260) (lf 125355399856260)) (node (lf 1080987069697327248) (lf 131953073193006) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 1990771) (lf 129757338697836) (lf 1990771) (lf 1990771))) (node (node (lf 2885787659) (lf 3482023) (lf 8560118005998136262698) (lf 2885787659)) (node (lf 1089971177395601554) (lf 138546786926616) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 136354476007638) (lf 138551351017536) (lf 136354476007638) (lf 136354476007638)) (node (lf 136905775554745) (lf 1062957277017636932) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5570453523) (lf 89620667007004) (lf 5570453523) (lf 5570453523)) (node (lf 138001260109979) (lf 1117010363385823256) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892547) (lf 9298167932724164952142) (lf 1892547) (lf 1892547)) (node (lf 2105595) (lf 6789167505832317108232) (lf 2105595) (lf 2105595))) (node (node (lf 10477894764999764770828) (lf 837769597188259894) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 50033081294923) (lf 12214255656) (lf 50033081294923) (lf 50033081294923)) (node (lf 7181262891) (lf 909804096918732812) (lf 7181262891) (lf 7181262891)) (node (lf 3293461) (lf 8560262104693537964044) (lf 3293461) (lf 3293461)))) (node (node (node (lf 872488965) (lf 3457359) (lf 1098979475154960440) (lf 872488965)) (node (lf 1400875) (lf 819734300642836496) (lf 1400875) (lf 1400875)) (node (lf 133605092909203) (lf 1080969471201902644) (lf 133605092909203) (lf 133605092909203)) (node (lf 2007157) (lf 1004421475300212774) (lf 2007157) (lf 2007157))) (node (node (lf 42333143932939) (lf 3416479) (lf 9003056040948131495986) (lf 42333143932939)) (node (lf 101717107859607) (lf 5637570584) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003407855771) (lf 123158993305676) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445854497302812229816) (lf 1044957722653294666) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 83417800140907063963435012) (lf 119857706909736) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 516143) (lf 864776894657495068) (lf 516143) (lf 516143)) (node (lf 16443580645) (lf 9298240000213807661152) (lf 16443580645) (lf 16443580645)) (node (lf 8658067569) (lf 8707773004689676255240) (lf 8658067569) (lf 8658067569))) (node (node (lf 270363) (lf 1080971125435793466) (lf 270363) (lf 270363)) (node (lf 8634058124478159274122) (lf 1080976068271767592) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930605) (lf 801722103908155412) (lf 68727060930605) (lf 68727060930605)) (node (lf 3522847) (lf 1098968478964940820) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7231862348606289805445) (lf 3440987) (lf 1098993768806121554) (lf 7231862348606289805445)) (node (lf 25841409253391) (lf 105562780467216) (lf 25841409253391) (lf 25841409253391)) (node (lf 1761367) (lf 1080983764853276724) (lf 1761367) (lf 1761367)) (node (lf 138554908754148) (lf 1099000916034355242) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5301739535) (lf 107212047712272) (lf 9002983986652628320312) (lf 5301739535)) (node (lf 35737953558553) (lf 105558753935384) (lf 35737953558553) (lf 35737953558553)) (node (lf 1135030266031079580) (lf 16912449620) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 9298289549712696230074) (lf 1099005867393450088) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429642899) (lf 10939433004) (lf 14429642899) (lf 14429642899)) (node (lf 581699) (lf 117658213859356) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 828737104602660872) (lf 16040927463) (lf 16040927463)) (node (lf 17248952545) (lf 765702106002046988) (lf 17248952545) (lf 17248952545))) (node (node (lf 1269903) (lf 15033983072) (lf 1269903) (lf 1269903)) (node (lf 15906480325) (lf 12214255660) (lf 15906480325) (lf 15906480325)) (node (lf 7449960495) (lf 1044957719029415956) (lf 7449960495) (lf 7449960495)) (node (lf 3440943) (lf 7969876226739257507860) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1122313) (lf 3309923) (lf 8707745999584586399782) (lf 1122313)) (node (lf 16174817455) (lf 10469212184) (lf 16174817455) (lf 16174817455)) (node (lf 9076798002144061472918) (lf 9150503894947532996662) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577650871) (lf 1004421476508172344) (lf 16577650871) (lf 16577650871))) (node (node (lf 1224996691971784716) (lf 1008913528579162128) (lf 8707908148962381332554) (lf 1224996691971784716)) (node (lf 12886417590) (lf 963882476215304216) (lf 12886417590) (lf 12886417590)) (node (lf 1585337444088922144) (lf 963882476215369804) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 17249050869) (lf 7748299118475156291592) (lf 17249050869) (lf 17249050869))) (node (node (lf 84628054252200188107210760) (lf 107214597963828) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 125357547602052) (lf 5637505064) (lf 125357547602052) (lf 125357547602052)) (node (lf 13282160193960349040680) (lf 1062972116733624328) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3227913) (lf 7453313345080875483148) (lf 3227913) (lf 3227913))) (node (node (lf 6509830161) (lf 1117005968225271886) (lf 6509830161) (lf 6509830161)) (node (lf 13893165199) (lf 112155823800364) (lf 13893165199) (lf 13893165199)) (node (lf 13577380161132323242088) (lf 108862657781830) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3522875) (lf 765703207124287526) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 945853789289201714) (lf 1597573)) (node (lf 56628540137479) (lf 9663873040) (lf 56628540137479) (lf 56628540137479)) (node (lf 50033618231379) (lf 864791188308672564) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986896947) (lf 860285396503117862) (lf 7986896947) (lf 7986896947))) (node (node (lf 2885902347) (lf 3277173) (lf 7231952437086679138354) (lf 2885902347)) (node (lf 64325255864371) (lf 360472) (lf 64325255864371) (lf 64325255864371)) (node (lf 136354476007638) (lf 9298077853035035983936) (lf 136354476007638) (lf 136354476007638)) (node (lf 141303956283625) (lf 1099000917779185732) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14161191059) (lf 107212853379100) (lf 14161191059) (lf 14161191059)) (node (lf 16980123835) (lf 1117015860944044056) (lf 16980123835) (lf 16980123835)) (node (lf 1925283) (lf 1117012562409111636) (lf 1925283) (lf 1925283)) (node (lf 2105535) (lf 9002812823478508863496) (lf 2105535) (lf 2105535))) (node (node (lf 1279039888305586188) (lf 927848737836482614) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 50033081278475) (lf 918839882200645672) (lf 50033081278475) (lf 50033081278475)) (node (lf 15906726059) (lf 1044912086343999500) (lf 15906726059) (lf 15906726059)) (node (lf 3473689) (lf 9003074034455920082956) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4630618117) (lf 3195219) (lf 1062957275205697604) (lf 4630618117)) (node (lf 102816082649227) (lf 79170474704912) (lf 102816082649227) (lf 102816082649227)) (node (lf 1089990970752647314) (lf 688180) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727597867061) (lf 1062940778773078054) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 42334217805837) (lf 3539325) (lf 7969876246530466807864) (lf 42334217805837)) (node (lf 135801968418983) (lf 131948911951896) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980386011) (lf 13825114190) (lf 16980386011) (lf 16980386011)) (node (lf 2056315) (lf 972892974609006674) (lf 2056315) (lf 2056315))) (node (node (lf 85771907383428) (lf 138549404860456) (lf 85771907383428) (lf 85771907383428)) (node (lf 1564847) (lf 1008892084880834588) (lf 1564847) (lf 1564847)) (node (lf 15906676933) (lf 127558314950719) (lf 15906676933) (lf 15906676933)) (node (lf 8658034785) (lf 8707836055084459556872) (lf 8658034785) (lf 8658034785))) (node (node (lf 221207) (lf 927847087293972544) (lf 221207) (lf 221207)) (node (lf 59928551710733) (lf 123151745450024) (lf 59928551710733) (lf 59928551710733)) (node (lf 110016824881924623630630956) (lf 1004403881905946644) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3326247) (lf 7969759133148945661972) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764803079) (lf 3318163) (lf 1062977066414997608) (lf 4764803079)) (node (lf 11142328850567594852390) (lf 9664364560) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 103367511432038939215052822) (lf 102266795671606) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147479) (lf 882803389875388466) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301723143) (lf 878301992559493136) (lf 8560199085085080240196) (lf 5301723143)) (node (lf 66524279136281) (lf 1116998268757737496) (lf 66524279136281) (lf 66524279136281)) (node (lf 794719) (lf 136353804124246) (lf 794719) (lf 794719)) (node (lf 14020102025499227619436) (lf 738667313829609480) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 963870385950048390) (lf 123156241842220) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1630403) (lf 136349911810076) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 1004410478170505224) (lf 16040911047) (lf 16040911047)) (node (lf 3187075) (lf 891802895568650252) (lf 3187075) (lf 3187075))) (node (node (lf 1826967) (lf 112155823800355) (lf 1826967) (lf 1826967)) (node (lf 15906480269) (lf 12885426220) (lf 15906480269) (lf 15906480269)) (node (lf 16175194343) (lf 105014501867558) (lf 16175194343) (lf 16175194343)) (node (lf 3162419) (lf 7748542319452104507412) (lf 3162419) (lf 3162419)))) (node (node (node (lf 79790579942186610048679940) (lf 3309929) (lf 9002920926362240368678) (lf 79790579942186610048679940)) (node (lf 16107700398) (lf 1080949679992307736) (lf 16107700398) (lf 16107700398)) (node (lf 66526426882133) (lf 113262180548666) (lf 66526426882133) (lf 66526426882133)) (node (lf 70926621122665) (lf 891820484734795844) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1187983) (lf 107212852920344) (lf 9003074072938827055186) (lf 1187983)) (node (lf 136352328261814) (lf 1135019264605519896) (lf 136352328261814) (lf 136352328261814)) (node (lf 2105569) (lf 1135019264605585484) (lf 2105569) (lf 2105569)) (node (lf 2072821) (lf 765702105733611528) (lf 2072821) (lf 2072821))) (node (node (lf 3959644179) (lf 112163272884276) (lf 3959644179) (lf 3959644179)) (node (lf 12027736550504854511682) (lf 138546786959400) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136905372803303) (lf 1004384090159480844) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178765) (lf 9002839847275296391180) (lf 3178765) (lf 3178765))) (node (node (lf 15100813469) (lf 119859854393428) (lf 15100813469) (lf 15100813469)) (node (lf 16174932173) (lf 123151745450028) (lf 16174932173) (lf 16174932173)) (node (lf 1657395039200723048) (lf 122609103831114) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3440961) (lf 909818395200405542) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597575) (lf 3260747) (lf 1098976176620077106) (lf 1597575)) (node (lf 1035927981531652258) (lf 1116971880478343184) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 63227757748243) (lf 1116992771199516724) (lf 63227757748243) (lf 63227757748243)) (node (lf 16846332147) (lf 882810541465698342) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476787339) (lf 3424633) (lf 7305793456577180106802) (lf 11476787339)) (node (lf 31339772796967) (lf 123151745122328) (lf 31339772796967) (lf 31339772796967)) (node (lf 12765696389844703002650) (lf 8855446067257749012544) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 136905641238713) (lf 1004421477447696454) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14161240211) (lf 13086588968) (lf 14161240211) (lf 14161240211)) (node (lf 16913006778) (lf 85765396955164) (lf 16913006778) (lf 16913006778)) (node (lf 1876069) (lf 1135039055815114836) (lf 1876069) (lf 1876069)) (node (lf 2023663) (lf 8560117987306438590472) (lf 2023663) (lf 2023663))) (node (node (lf 1286299) (lf 1135014320695902262) (lf 1286299) (lf 1286299)) (node (lf 99740291233316286277107722) (lf 13825065000) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846250155) (lf 1099000914021089292) (lf 16846250155) (lf 16846250155)) (node (lf 3473693) (lf 828752501322219540) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074084997) (lf 3342675) (lf 1062958374717325382) (lf 11074084997)) (node (lf 1053937981793255562) (lf 918813493921480720) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 48933972369429) (lf 16643981364) (lf 48933972369429) (lf 48933972369429)) (node (lf 112434528969722038816768052) (lf 828755794152849450) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 81000834017453136196747268) (lf 3506559) (lf 7969885253729721565240) (lf 81000834017453136196747268)) (node (lf 9076653869361651826838) (lf 918834384642424856) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980336797) (lf 131955220676686) (lf 16980336797) (lf 16980336797)) (node (lf 8255135803) (lf 1062964968028889170) (lf 8255135803) (lf 8255135803))) (node (node (lf 85771907383428) (lf 100066497314860) (lf 85771907383428) (lf 85771907383428)) (node (lf 11806492703664705568800) (lf 105563585773596) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15369543845) (lf 105014367420424) (lf 15369543845) (lf 15369543845)) (node (lf 8657838145) (lf 6789068428839538032652) (lf 8657838145) (lf 8657838145))) (node (node (lf 516119) (lf 13691543628) (lf 516119) (lf 516119)) (node (lf 1679563) (lf 1117024657037197352) (lf 1679563) (lf 1679563)) (node (lf 1135039063399416036) (lf 1004411578487455764) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3326251) (lf 7231952420594004721684) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10134560903) (lf 3473761) (lf 7231925408891845099558) (lf 10134560903)) (node (lf 11745452175) (lf 136349106503696) (lf 11745452175) (lf 11745452175)) (node (lf 135804250415303) (lf 8043645207327418089526) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986667575) (lf 1044957721042681906) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745222795) (lf 13087408144) (lf 9002956971651933814852) (lf 11745222795)) (node (lf 31339638497305) (lf 688152) (lf 31339638497305) (lf 31339638497305)) (node (lf 1843423) (lf 136354072559706) (lf 1843423) (lf 1843423)) (node (lf 1711436586065756268) (lf 7453115184498247565320) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 31337759285257) (lf 136350381572140) (lf 31337759285257) (lf 31337759285257)) (node (lf 11953868503918561476612) (lf 1080949679992766492) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15503777959) (lf 1004413776705437704) (lf 15503777959) (lf 15503777959)) (node (lf 3260675) (lf 1062939681409040396) (lf 3260675) (lf 3260675))) (node (node (lf 2214830105) (lf 1080976073842098252) (lf 2214830105) (lf 2214830105)) (node (lf 1695823) (lf 13825065004) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 105015307173938) (lf 16040943791) (lf 16040943791)) (node (lf 3408183) (lf 7969939277134040809492) (lf 3408183) (lf 3408183)))) (node (node (node (lf 79174032212100) (lf 3309933) (lf 8707836071577133973542) (lf 79174032212100)) (node (lf 32439284441139) (lf 105557411561496) (lf 32439284441139) (lf 32439284441139)) (node (lf 66526426882073) (lf 112163071557696) (lf 66526426882073) (lf 66526426882073)) (node (lf 66527500640313) (lf 1004413780731969604) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10805715085) (lf 1597464) (lf 10805715085) (lf 10805715085)) (node (lf 11585104751532957843482) (lf 117653516222488) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 106994141370981130044981282) (lf 8855446073854818779212) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056879) (lf 909817293809729544) (lf 1056879) (lf 1056879))) (node (node (lf 14698127515) (lf 117660831105076) (lf 14698127515) (lf 14698127515)) (node (lf 98531217821735768159698950) (lf 11677319208) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131957033582820) (lf 1004393985764278284) (lf 131957033582820) (lf 131957033582820)) (node (lf 3408145) (lf 8707745985290935238668) (lf 3408145) (lf 3408145))) (node (node (lf 352291) (lf 981902379597906006) (lf 352291) (lf 352291)) (node (lf 16174932113) (lf 1080987063388209196) (lf 16174932113) (lf 16174932113)) (node (lf 1974511) (lf 118758262431832) (lf 1974511) (lf 1974511)) (node (lf 3547567) (lf 1098969579550310438) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155655) (lf 3293509) (lf 972870989006962730) (lf 155655)) (node (lf 1466531) (lf 1080987066810892384) (lf 1466531) (lf 1466531)) (node (lf 131956429406412) (lf 112161863598126) (lf 131956429406412) (lf 131956429406412)) (node (lf 17248952553) (lf 129753378816063) (lf 17248952553) (lf 17248952553))) (node (node (lf 9664798852) (lf 3408241) (lf 9002812842170206535722) (lf 9664798852)) (node (lf 102816619585683) (lf 123151745089560) (lf 102816619585683) (lf 102816619585683)) (node (lf 12691900407449987498068) (lf 123158187999296) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 113643749955257345633878072) (lf 1044942878508122180) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1543675923) (lf 123156241842200) (lf 1543675923) (lf 1543675923)) (node (lf 16845856939) (lf 138546787287064) (lf 16845856939) (lf 16845856939)) (node (lf 1876131) (lf 1080977167783460942) (lf 1876131) (lf 1876131)) (node (lf 974959) (lf 6789149491433807593480) (lf 974959) (lf 974959))) (node (node (lf 15944730714125) (lf 138546787024931) (lf 15944730714125) (lf 15944730714125)) (node (lf 1035945575395639430) (lf 131948911951912) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315742795) (lf 1004410478438940684) (lf 7315742795) (lf 7315742795)) (node (lf 3178773) (lf 8707773006888699510796) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597587) (lf 3539277) (lf 972878685588357176) (lf 1597587)) (node (lf 57728185999399) (lf 702640712344371216) (lf 57728185999399) (lf 57728185999399)) (node (lf 102158438020455122562727954) (lf 918839882200645684) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315731) (lf 1004413778718703654) (lf 16846315731) (lf 16846315731))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 9002893911361545863218) (lf 7453250302387237781643)) (node (lf 101717107957927) (lf 105557411659800) (lf 101717107957927) (lf 101717107957927)) (node (lf 16846119115) (lf 13690896460) (lf 16846119115) (lf 16846119115)) (node (lf 136904835801273) (lf 1099000917913403462) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 46731190542357) (lf 1597480) (lf 46731190542357) (lf 46731190542357)) (node (lf 532543) (lf 85767544471580) (lf 532543) (lf 532543)) (node (lf 7315693637) (lf 8855446081551400173658) (lf 7315693637) (lf 7315693637)) (node (lf 9445859000902036996286) (lf 8707745983091911983112) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10537312397) (lf 963872585778118714) (lf 10537312397) (lf 10537312397)) (node (lf 8043708269824413548682) (lf 16643981352) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 68726792478797) (lf 747678908379611156) (lf 68726792478797) (lf 68726792478797)) (node (lf 3440927) (lf 972867689398337556) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074183301) (lf 3277145) (lf 1098989370759610442) (lf 11074183301)) (node (lf 1351139264859291660) (lf 1134986279256490000) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 48933972254741) (lf 1080977167783411764) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135043461982863588) (lf 972870984376451114) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 918820095555379332) (lf 107212047581200) (lf 9002956965054864048184) (lf 918820095555379332)) (node (lf 31339772813337) (lf 12482723864) (lf 31339772813337) (lf 31339772813337)) (node (lf 138553499271372) (lf 15033172052) (lf 138553499271372) (lf 138553499271372)) (node (lf 16846315739) (lf 1099000919121363032) (lf 16846315739) (lf 16846315739))) (node (node (lf 3691175955) (lf 112163272884268) (lf 3691175955) (lf 3691175955)) (node (lf 12953526433) (lf 112160655638556) (lf 12953526433) (lf 12953526433)) (node (lf 7047274567) (lf 1004393985495842824) (lf 7047274567) (lf 7047274567)) (node (lf 17249018097) (lf 8707529812508821061644) (lf 17249018097) (lf 17249018097))) (node (node (lf 1319055) (lf 1597524) (lf 1319055) (lf 1319055)) (node (lf 15906480331) (lf 426028) (lf 15906480331) (lf 15906480331)) (node (lf 1957999) (lf 972858889748545556) (lf 1957999) (lf 1957999)) (node (lf 3522861) (lf 9002839851673342902292) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11208417415) (lf 3195235) (lf 8560118003799113007142) (lf 11208417415)) (node (lf 131403384938639) (lf 85764859985944) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798002144061571270) (lf 123157516910646) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130743) (lf 1004411580903374904) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143082815497) (lf 963877532305375248) (lf 9003074065242245660740) (lf 18143082815497)) (node (lf 66524816023577) (lf 16643981336) (lf 66524816023577) (lf 66524816023577)) (node (lf 1585337444088922200) (lf 138554572243056) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 2072827) (lf 6272559592575707807752) (lf 2072827) (lf 2072827))) (node (node (lf 84626873552489231146975240) (lf 13087653934) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 125358017388738) (lf 105557411594280) (lf 125358017388738) (lf 125358017388738)) (node (lf 62129454227497) (lf 1044909887320743944) (lf 62129454227497) (lf 62129454227497)) (node (lf 3350935) (lf 6789203536828359393292) (lf 3350935) (lf 3350935))) (node (node (lf 4362346521) (lf 1008919577168183374) (lf 4362346521) (lf 4362346521)) (node (lf 16040714443) (lf 16107044908) (lf 16040714443) (lf 16040714443)) (node (lf 1974385) (lf 107763146154052) (lf 1974385) (lf 1974385)) (node (lf 3391803) (lf 9002983966861419020308) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 882803394505900082) (lf 1138821)) (node (lf 125355399856260) (lf 79167521751056) (lf 125355399856260) (lf 125355399856260)) (node (lf 131956429406352) (lf 136351119769646) (lf 131956429406352) (lf 131956429406352)) (node (lf 7852679251) (lf 134153237725300) (lf 7852679251) (lf 7852679251))) (node (node (lf 5033271307) (lf 3506545) (lf 9002839863767970807850) (lf 5033271307)) (node (lf 1089973376418857106) (lf 3490021400) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 15034163414) (lf 8265060184905422045248) (lf 15034163414) (lf 15034163414)) (node (lf 136905775456473) (lf 1062957271447494724) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10134659219) (lf 878301993364799516) (lf 10134659219) (lf 10134659219)) (node (lf 138001260044443) (lf 1135024762163740696) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892515) (lf 981902372551442516) (lf 1892515) (lf 1892515)) (node (lf 2105591) (lf 7969759126551875895304) (lf 2105591) (lf 2105591))) (node (node (lf 1279039888305635348) (lf 13087719478) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 58829174317131) (lf 918834384642424872) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040960235) (lf 945832893937762316) (lf 16040960235) (lf 16040960235)) (node (lf 3326229) (lf 8707836057283482812428) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1409359877) (lf 3490127) (lf 909834887874822212) (lf 1409359877)) (node (lf 32438747504683) (lf 864770297587630096) (lf 32438747504683) (lf 32438747504683)) (node (lf 1089990970954113218) (lf 1116998268757737524) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727597867123) (lf 1044940128051331110) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 24740957921293) (lf 3441021) (lf 9003074055346641010738) (lf 24740957921293)) (node (lf 135802102669479) (lf 117653515960344) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003407790235) (lf 131955086458956) (lf 138003407790235) (lf 138003407790235)) (node (lf 9187586568371679461560) (lf 1062960569982378058) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 83418980732527781374738436) (lf 119859854393384) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1581247) (lf 10469408796) (lf 1581247) (lf 1581247)) (node (lf 15638241477) (lf 9298276029010826690656) (lf 15638241477) (lf 15638241477)) (node (lf 8658067553) (lf 9002920909869565952008) (lf 8658067553) (lf 8658067553))) (node (node (lf 270359) (lf 1135014320964337722) (lf 270359) (lf 270359)) (node (lf 1679437) (lf 1117004865827602472) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 1004400583371014164) (lf 62129722466349) (lf 62129722466349)) (node (lf 3162407) (lf 6789149498030877360148) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1105927) (lf 3473755) (lf 1044953871812460632) (lf 1105927)) (node (lf 61026049810471) (lf 8265006115321614434320) (lf 61026049810471) (lf 61026049810471)) (node (lf 48934106587207) (lf 1135026961187029044) (lf 48934106587207) (lf 48934106587207)) (node (lf 138555110105316) (lf 1004403883919212594) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 3154239499) (lf 89619861700624) (lf 8707908139066776682552) (lf 3154239499)) (node (lf 66524816023607) (lf 963875879145439256) (lf 66524816023607) (lf 66524816023607)) (node (lf 138553096503452) (lf 119861129461846) (lf 138553096503452) (lf 138553096503452)) (node (lf 2072701) (lf 1099008059235991647) (lf 2072701) (lf 2072701))) (node (node (lf 12282159239) (lf 13086916652) (lf 12282159239) (lf 12282159239)) (node (lf 614467) (lf 119857237147676) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 1004403881100640264) (lf 16577798375) (lf 16577798375)) (node (lf 17248952513) (lf 801730903021076492) (lf 17248952513) (lf 17248952513))) (node (node (lf 1564827) (lf 16107462768) (lf 1564827) (lf 1564827)) (node (lf 13758931085) (lf 963870381587218476) (lf 13758931085) (lf 13758931085)) (node (lf 7449731119) (lf 1062930883168428052) (lf 7449731119) (lf 7449731119)) (node (lf 3457327) (lf 8707745989688981749780) (lf 3457327) (lf 3457327)))) (node (node (node (lf 22541666164743) (lf 3342691) (lf 9002893904764476096550) (lf 22541666164743)) (node (lf 16174669969) (lf 918820090991050776) (lf 16174669969) (lf 16174669969)) (node (lf 9076798001593970114710) (lf 1116992771199762486) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 1044957721445335096) (lf 2039929) (lf 2039929))) (node (node (lf 1224996691971784712) (lf 1080971122617221136) (lf 9003074068540780544074) (lf 1224996691971784712)) (node (lf 136352328261814) (lf 981896874993221656) (lf 136352328261814) (lf 136352328261814)) (node (lf 12987084341976450662432) (lf 981896874993287244) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105597) (lf 8707529810309797806088) (lf 2105597) (lf 2105597))) (node (node (lf 84628054252200188107194376) (lf 102265520603188) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1026932878448541828) (lf 123151745122344) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13282196222757368004648) (lf 1098953083654496264) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3260681) (lf 7969822179145682452492) (lf 3260681) (lf 3260681))) (node (node (lf 6510092321) (lf 1135020366734786638) (lf 6510092321) (lf 6510092321)) (node (lf 16040714383) (lf 1008918473160097836) (lf 16040714383) (lf 16040714383)) (node (lf 13577380161132323242088) (lf 122608835395654) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3350935) (lf 801732004143317030) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3162443) (lf 972875387053473842) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 79170474541072) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 63228026200147) (lf 12214255668) (lf 63228026200147) (lf 63228026200147)) (node (lf 8255332403) (lf 1004400584578973734) (lf 8255332403) (lf 8255332403))) (node (node (lf 5033517067) (lf 3309941) (lf 7969822200036403380274) (lf 5033517067)) (node (lf 64324987412501) (lf 112155286667288) (lf 64324987412501) (lf 64324987412501)) (node (lf 16644833497) (lf 1116998268757901376) (lf 16644833497) (lf 16644833497)) (node (lf 141303956283609) (lf 945864779774967878) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12013723795) (lf 963877533110681628) (lf 12013723795) (lf 12013723795)) (node (lf 16980074653) (lf 1117024657037197336) (lf 16980074653) (lf 16980074653)) (node (lf 1990851) (lf 1080987063388209236) (lf 1990851) (lf 1990851)) (node (lf 2056439) (lf 7231952413996934955016) (lf 2056439) (lf 2056439))) (node (node (lf 86322065875085) (lf 107214598209590) (lf 86322065875085) (lf 86322065875085)) (node (lf 99740291233317385855918146) (lf 1008911876090232872) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040943819) (lf 1044957718492545036) (lf 16040943819) (lf 16040943819)) (node (lf 3490073) (lf 747687708029403156) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630683653) (lf 3227987) (lf 1098986072224727108) (lf 4630683653)) (node (lf 129204361715851) (lf 783705503489703952) (lf 129204361715851) (lf 129204361715851)) (node (lf 8929206034056095482002) (lf 14362001460) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528305913909) (lf 1098983323579875366) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 80999653353768227677749252) (lf 3359103) (lf 8560172056890246201400) (lf 80999653353768227677749252)) (node (lf 7010591510958326464662) (lf 136347495333912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101288605) (lf 117661569302606) (lf 15101288605) (lf 15101288605)) (node (lf 8389615707) (lf 1004421478253002834) (lf 8389615707) (lf 8389615707))) (node (node (lf 85771907383428) (lf 138551552344104) (lf 85771907383428) (lf 85771907383428)) (node (lf 1581121) (lf 1080949679992504348) (lf 1581121) (lf 1581121)) (node (lf 15906676901) (lf 630578720997998600) (lf 15906676901) (lf 15906676901)) (node (lf 8658034753) (lf 9002983960264349253640) (lf 8658034753) (lf 8658034753))) (node (node (lf 221199) (lf 105558753935395) (lf 221199) (lf 221199)) (node (lf 59928551661581) (lf 1008923970718318632) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016382146554406048989228) (lf 882786897200971796) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3162411) (lf 9002776801278559600660) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2617368583) (lf 3375457) (lf 1099005863434027112) (lf 2617368583)) (node (lf 11142328850567594852366) (lf 117657408552976) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119311441748167) (lf 7527109351664846848054) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147447) (lf 1004410480989077554) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301985295) (lf 837759150552727568) (lf 9002920942854914785348) (lf 5301985295)) (node (lf 35737953542185) (lf 1135012667535654936) (lf 35737953542185) (lf 35737953542185)) (node (lf 778331) (lf 138552827412566) (lf 778331) (lf 778331)) (node (lf 14020102025499227619436) (lf 6124949611188743929864) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 13745439023113) (lf 123158389325868) (lf 13745439023113) (lf 13745439023113)) (node (lf 1663171) (lf 918820091528314908) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 891787499385962504) (lf 16040911015) (lf 16040911015)) (node (lf 3195139) (lf 909817294078165004) (lf 3195139) (lf 3195139))) (node (node (lf 1564815) (lf 112163272949836) (lf 1564815) (lf 1564815)) (node (lf 15906480325) (lf 918839882200645676) (lf 15906480325) (lf 15906480325)) (node (lf 16175194319) (lf 122606687911974) (lf 16175194319) (lf 16175194319)) (node (lf 3277107) (lf 7969903248337021779988) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9739988966106397196292) (lf 3342697) (lf 8560235097389424853030) (lf 9739988966106397196292)) (node (lf 16107552912) (lf 1116978477548142616) (lf 16107552912) (lf 16107552912)) (node (lf 48934106603545) (lf 123157785346106) (lf 48934106603545) (lf 48934106603545)) (node (lf 66528306077785) (lf 1004411581708681284) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 9731940489) (lf 10939105304) (lf 8707908156658962727000) (lf 9731940489)) (node (lf 16644571321) (lf 113255335444504) (lf 16644571321) (lf 16644571321)) (node (lf 1843361) (lf 8265105227498765598796) (lf 1843361) (lf 1843361)) (node (lf 2072813) (lf 801730902752641032) (lf 2072813) (lf 2072813))) (node (node (lf 6107389979) (lf 113260637044788) (lf 6107389979) (lf 6107389979)) (node (lf 12027664488512300269574) (lf 95661001654312) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136905372803301) (lf 105014367453196) (lf 136905372803301) (lf 136905372803301)) (node (lf 3244301) (lf 7453367388276404027404) (lf 3244301) (lf 3244301))) (node (node (lf 12953329809) (lf 123151745450019) (lf 12953329809) (lf 12953329809)) (node (lf 13893214353) (lf 136347495596076) (lf 13893214353) (lf 13893214353)) (node (lf 1657395039200706664) (lf 115461540053074) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3473729) (lf 972868789983707174) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204363) (lf 3293515) (lf 882806693040783416) (lf 1204363)) (node (lf 1035923583015338118) (lf 702640709391581200) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 63228026183699) (lf 12482723892) (lf 63228026183699) (lf 63228026183699)) (node (lf 16443662547) (lf 882796792805621798) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624270987) (lf 3449251) (lf 7453367409167124955186) (lf 13624270987)) (node (lf 31339772796951) (lf 136347495268376) (lf 31339772796951) (lf 31339772796951)) (node (lf 12765696389844702937114) (lf 9150593972437638709312) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 136905641107641) (lf 1044943972181205062) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14161436819) (lf 13086654504) (lf 14161436819) (lf 14161436819)) (node (lf 138551351525532) (lf 10469310492) (lf 138551351525532) (lf 138551351525532)) (node (lf 7315726437) (lf 8265123247394833252438) (lf 7315726437) (lf 7315726437)) (node (lf 2023647) (lf 8707691939896383438856) (lf 2023647) (lf 2023647))) (node (node (lf 10805813397) (lf 864793393975787578) (lf 10805813397) (lf 10805813397)) (node (lf 99740291233317385788735498) (lf 688168) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15772246187) (lf 105014367518740) (lf 15772246187) (lf 15772246187)) (node (lf 3490077) (lf 882795696850763796) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221568645) (lf 3359063) (lf 1098987171736354886) (lf 13221568645)) (node (lf 1053944578863022218) (lf 927820693310439440) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 64327135158341) (lf 16912449588) (lf 64327135158341) (lf 64327135158341)) (node (lf 112434676543674628493180980) (lf 882810541734133802) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 702640716170477700) (lf 3539327) (lf 7969903268128231079992) (lf 702640716170477700)) (node (lf 9076653868811560468630) (lf 963870381587218456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980385997) (lf 136353267253326) (lf 16980385997) (lf 16980385997)) (node (lf 16980599027) (lf 1099000918718709842) (lf 16980599027) (lf 16980599027))) (node (node (lf 10470203524) (lf 107214866432044) (lf 10470203524) (lf 10470203524)) (node (lf 1441222253865320480) (lf 864776895999770652) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 9003074085041038983332) (lf 90169081061384) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 17249050873) (lf 7231790286609372577804) (lf 17249050873) (lf 17249050873))) (node (node (lf 516111) (lf 13691805772) (lf 516111) (lf 516111)) (node (lf 15906480331) (lf 1135039055815114792) (lf 15906480331) (lf 15906480331)) (node (lf 1080994218402152652) (lf 909808494965243924) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3375405) (lf 7748461254658811691028) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11208302727) (lf 3490145) (lf 8560090982201348735014) (lf 11208302727)) (node (lf 16040452267) (lf 138548129792016) (lf 16040452267) (lf 16040452267)) (node (lf 119311441649815) (lf 8265006136212335362102) (lf 119311441649815) (lf 119311441649815)) (node (lf 113038991888536552793096246) (lf 1062972119552196658) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 13892968591) (lf 918841536031588368) (lf 8707836088069808390212) (lf 13892968591)) (node (lf 66524279119913) (lf 14362001432) (lf 66524279119913) (lf 66524279119913)) (node (lf 1827035) (lf 131956428636256) (lf 1827035) (lf 1827035)) (node (lf 1711438235534524524) (lf 7969624018563054534664) (lf 1711438235534524524) (lf 1711438235534524524))) (node (node (lf 48929945329673) (lf 138551552344108) (lf 48929945329673) (lf 48929945329673)) (node (lf 11953940561512599404548) (lf 8265123215508996046876) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9076870068535266164902) (lf 945830694914506760) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3285391) (lf 1098968478428069900) (lf 3285391) (lf 3285391))) (node (node (lf 2214830097) (lf 1135019269370642508) (lf 2214830097) (lf 2214830097)) (node (lf 43435743043599) (lf 688172) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911055) (lf 122607493218354) (lf 16040911055) (lf 16040911055)) (node (lf 3424567) (lf 8707809040083765051412) (lf 3424567) (lf 3424567)))) (node (node (node (lf 79174032212100) (lf 3342701) (lf 8707908129171172032550) (lf 79174032212100)) (node (lf 63225610002451) (lf 327704) (lf 63225610002451) (lf 63225610002451)) (node (lf 66526963769429) (lf 113262583201856) (lf 66526963769429) (lf 66526963769429)) (node (lf 113643749955258445950943288) (lf 945863680263340100) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1187981) (lf 112161125400600) (lf 1187981) (lf 1187981)) (node (lf 12550824107) (lf 119852807913496) (lf 12550824107) (lf 12550824107)) (node (lf 1892581) (lf 9150593979034708475980) (lf 1892581) (lf 1892581)) (node (lf 1056863) (lf 972867688593031176) (lf 1056863) (lf 1056863))) (node (node (lf 12550627475) (lf 119859854393396) (lf 12550627475) (lf 12550627475)) (node (lf 127008023109831) (lf 426024) (lf 127008023109831) (lf 127008023109831)) (node (lf 136355080093924) (lf 1004400582834143244) (lf 136355080093924) (lf 136355080093924)) (node (lf 3440913) (lf 9002893890470824935436) (lf 3440913) (lf 3440913))) (node (node (lf 417827) (lf 1008923977362178134) (lf 417827) (lf 417827)) (node (lf 16175079629) (lf 1117015860944044076) (lf 16175079629) (lf 16175079629)) (node (lf 16175177961) (lf 122610043355224) (lf 16175177961) (lf 16175177961)) (node (lf 3178821) (lf 801734203166572586) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p26884 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7f40468232a33f29445a380af17b545061219140a33b11f423d8ce0943b29dc50e80af153d30be617816502be3cf2617cf6f02ba3d1260ec52306c12ade7868fb302be422a552c2c9154a2adc60a82e718392ade16682d5185d2a961648ab7154a0b3c553519b8e2e1c343585199806a46528cbc1fd012e08ca8cac52706c545061db85270b120d2c0fe808d006a08cc8a08362900f215440351938a76191a3c6c8550f19181e30385fb0e4d08260218208a32314cc3798646a31f1bd4324518d90121e3e3f7878ea317012c88351898a12142c3664ab98aba2ae28c3c12b031d46162e5832d0196095a8c1c72d0d6e16ac36d85f3230322ac4568886a2ff172c2d685f2a2fb1cc419e517b89aa1ce4276517986aa138c2708388a2ef057c2248130a2eb09a404f80df07511f5645287d4980330042d685af1a0130065f785ab180145ce1008047041945be08f843685470cac151516d8ed620028b4c47308f62baa87ec32721f9459e018835e843f080c0358263043d459604d83a6a2b71fc48acc8b90f91455e42c879b915a1e6a866c65721991b0639c84d50b920f8c2fa86bfa24a20a2063c6c10d7e146a062c0c5001e031a8aac203043d2ae61018ab8a2a705cc24f51518b9617d28a7c5cb042609628a5c09b0755452626a81ef21fa13b48a3c7f910bf218442f51438a6244f60219106a2630cac16590fca19b0cac10985cb04b206ec15250c38d7a05dc17d50bf8ba61c9a85ec4df06621b2c393436b80920daa84bc62b023e0a3243dc4fd22d216e2439c2970896042409947b785c60b4462d47af8a9601641bd476b914e1daa29fc53f219214c4813475b81ee01f23acc1130c6114fe29f90268eab03fc022916c8c63010489e453fa2ca3c6c29e90b5212e14fc85f834f0a3a14dc86583b106be200c3ad887b10021d643b587ff0eaa1edc3d785870c6216cc2f3887320ca07ec2a4822900a6085c03c824b01c609da439c507041200348614631a2ca3c6c29e90b5212e14fc85f834f0a3a14dc86583b106be20043ac88730ffe1d54432856122b21abc866913120ca450c00c806b229642f42a391670c5e18c461e51438a3a456486691651e36425c29f90bf0a6e432c29e90b5069e0ec41af87ff0eaa2194400875910e644c483287b7218544c60fd85490452459c317856ea18714dc86585870a0e13fc104821f0022010c125825b22963dbc845808f229208c2359c6c50e4d1abe359870f0d5d425e01890c28a7f425c28285010a7e0d2c1a690b5217a0eec1f283a88a7f14fc861d15b2169202e41f88b90f2114fe8ac90cd2286425c8b28f1b228e1ffc3aa883310160d6c2b085050a02453c24c84a12262430c7e0860f084e04148ab83c7097614fc023813ca29f425c282850122a5450e225843f1f82430c08a9142a28f1474282850106be0d841d7843f22a20eaa84bd1651e364564866851d003e026c7b7802d22b642d41a5909722860d8284bd1470ffe1d54432880b0f6e459478d915b216a0d2c04d8f6f014a422c8a481fd0112007c8ac90cd0b1245bc84b9155229d45c688f87fea2df141c281823305f20a3a8a1c5050a0610fc8a1516d8356031a8b5c50509fe0e128a5c1fd03fe452c845516990f222944325167869e161c27e5165a2ca409a8b1c03922c54596283803d0411452e8a59096a2c703e4061516186be16e48afc80322bb226443d515b8a7a409a8a0d1410f6d456629d9026a2af0ea48aac3dd07ca42f42a3805506f1454e1de83aaa2a31284861475f8ebe225431f514f84f607fc28e85070a0a13fc735861109fa151c2a490bd20ca01ac1c48221229b19b40a982baa297141c28182ff051d45261219147a19614dc8135145820202028a1d0c3094210d240bc817228322943ff513f802e003c040513d834e04da89dc529006e112c1b151398886042c09951378cda054c235513583c644ce0e184eb0f4622e442b51318932128486183510c1e042c213512f8db203bc45588ad0ef91e2e441878aa25b1a2434a872691431e5c43088a0827f14c41054139827e004409c40878402081477a4085810e003404246a18d1e1a84393411186ae167c05283a8821f044408781daa25715bc88ed11d0f5d33fe27185e307e11ed61038cfe8ecf1d9c3da51298f66204e42a8812a24f1c2c2fa88b7224b22e44425123914a205a890c35306dd447e3aa880aa23b22944384825911a2092887c353221d446e45287b686d30d4c1b4511986820bda41cc75f1071445e2a38378a22b1d6443947d78ebe1f5a406c759101920de40d8899106d444e2989106a22316e440b88a510f144361a9910ca21f14e41b7510d879e0daa40fc20104111d8e3b1881ea2170d4c1b65105a20a3d4c2978f5aa21322943d751078402083a882c5310a7a3dea881c0f1218321743c0c88d0f0117160a68151005117062e285010b81318e0a7814b00512b1606580ee957301ac11041bf837e06dc35c82fd0db6193e3f288b911510cfe193833e8c93193c281864885932b1463182e105922ae2631cac518c60b1c56a4ac585b60b0c16c8ac4961b120423f8473161933fe0898621051933e65798cff08f633e2858d10321820edc8585103876a0ecc85c51018e2a1c4c694c06300ce076a690cd2108fe11d468f4d219a5211cc69050ff808204f287ec1ef0679) (q (ReplayFast.packedGroup 6 0x4876414877aa437040404252198b9e09628dec5532379485e07892158f021e72909c839100948468c086daa41f13bc906c6db2417220c42c5209a18203ba8d4c33f0ff2466642f84eca32b201c3d5517f8f7a1eb28bec14502d145de03980af01e1440e0f680b3220613b28bac05b00ba076a8b3c7610f551f1e3e388b4a2c314ac2bd5153a206481a8a4c1c310d944d607685f30f0b1e1444851318a5247b288bc0cd01dd437601e881ea19b3b942218f04a17f047c315828e9a43080c85f4267866a099a60ec1fd1a412c3626a9134958b0d2c8b048bfa3aa2c3245ec35722e922ee16990cc91733f2c86e48b7805e45da456c72d22fd22ae1939148914f0edc8cc48a58062307244fc32d2351226e193917c91330d2c8ca48958696459a446c4d722a521ce1a6911690c31cf48984855806e21ca428c0390eb5095e1968256846707f4119423183fa08c21cfc34f073d1ff60f58ac489db13542764375869a0dd21bdc34d06f50a9619582a4843307ec10c421783f6085a12cc32d04b1094e196825287370d3c1cd4255865a0952142c1ff05090cf6193833c86770c9c19d4339864e0ce21afc34b06bd0d8e1a58362884b0d442124377869a0dda1bcc34d06f10df61a6837c88430d44210442986a210a2211c3510845127e26b849e87c3136c1f047a78ffa1e9a3fdc7fd0ff51fb63fe87ec8fc71ff43f147d38ffa1f4a3e3c7fd0f8d1e163fe8784838721840e1479f90c21e7a417c861105d1fbe43088508f0721843c1479790c21e5a005c7ef00151de63f787788ee71fbc3b947db8fde1f6a3b0c8550ec120ee42a883a91172234445482d911a20b23e7c88d0f9d210644f8840910722b4455484b915a212a411c8ad10451f9e45687e68f8322b43e0486b917221aa3b2c8b90ec9212645c8848907f22e441f4829917220a23f2c8b90fc9197e441865e9103220c44a48479106211a40dc89910351dde44c87768ba3229c2e84845914e2112432c8a510c91d4e452875290672294419470b917e1c2a437c8bb0e1521b645e870a90d722dc385465f9136197a2e8c8810ba113f643584fc90d321a427e486790ce13f2432c86509f91eb643784fc8f5721b427e41c38f56070a3d4c7a903851e9e3d681c28f471e9c0e147658f46070a005c76500151d863b0800a8ebb1d7400547578eae002a3a9c75300150bee19482fa85fb0ca417e449d89ae1272229c4d908a5115626c845487c7136c1f14399869e0e621cec34f07390e5e1a78396884f0d4421344e789aa139a274c4d509d113ae0f784ea86db0d4c1b651bd840646f21b7c35306dd47161ac91c484130804104520783da45ea87ec73d21f9465e2c69196a2cb0d5c8b2516f8c5645ba8a5c357229544ee1a5913aa40b01848b550c38652430a09fc201027d1ebe1a687ae86d70d4c1b55203808a4432900c047103d47fe024836884d30cd4134420b8402082a1f8c4e307e108e61028238847b081411e423b840a08ea1b3c35306cd0eb61ab83ac874f0d5c1d343a586ae0e9215cc33305710af619982bc857f0ccc15f442f86b210ba188c331062108861018220843b080c10e42238406088a11fc205047d0a261038288851b081c146443786b210da218c3590861086e101821a870f0d541c3446f89c211ba236c4e108d911ae270846a856f0ccc15b42bb86660aea148c20705210a2e103828a851f081c1474241840a09021c4c35507110e161aa838487030d541c0438386aa0e0a1d4c35707510eae1ab83aa886b0d6421a446789c2119a234c4e108d112c626f84b0a3cb0d548f251fd8a6e44f28ddc3592375469610291a4a3f714ec8b9513789c244da84bc207212d4536199914ca21f012488751f98a5a191a8fbc1a9027147d60b491f390b61e4e44f8792843f157410f505b9ec241a4121905a8f4b1e940e151f1806e0d828f7c50b0c8d1f7e44f87de841b086c10e800d09fe08328f6c63d06c247ae4038896a3d304248e551e78ab6154c35542678e4e099c0ed51e580d615741c4436186960d828f1c0150a0a441a86cc50d003a4552275c4d50e7a13aa7e5d0d9087611242228fcaa1b34364221843f1f9943667ee844b21b146ce8f191b314fe0b345c651b385c646ca8f1cac918b20b445c9443386b210ca8f0c171031d477e295857ea3bb1cd423f91cf23b7078c431818f0f431ff43d051d983de348a277c4d509dd0db601f836ca3af154c2bf51d5890611fc23a8b0aa3a717542e9851aa3a3216c44ec89f1139473e26a81e309d5473602f803b00f917ee13185fb04e93e261d883b71f11462e29e918aa1bb3f44870843d21b9472e1a58037026246341b044338c5610ca8e4cdd31d7e110474a4433823e10ca8e3cae700e6297285fc741217e46e428d4d2389aa1cf42759147067d34862c4808d09fa08c443787bd8fde1ef21b7c04b06dd2c365868d21082a348a8e2c1150869470e00a801d00f9470600c807ca37f138426e8490a37b017c11051bb89be138421751b98ab6155c393428383fe0a0a8dbc359022a10ca85fc741217d46d61ac8432a3672aec1658ac8a363151c02a91af8ade01ec8d6c8750ee321543b851ab86aa15441c251258406154c10e47c9a24a1f228d4c0cb04b1469e27e82190ece21ba8d2c59f014a08fa107c2010a76083a8d1c5230add0d761a5835ca343) (ReplayFast.packedGroup 6 0x21cc88f880d0ffe219c44a861926b237da13fc589069607fc19883330762025c1af87ff10ca1d4c140827f18ad4d661998335076e35dc250809b086a0eac00c850904454d1660a8333066a4d149abc4ff04394d562c48864a6a7449460a53518b1a0e6a67cc44d19f211e423e8af0a69f14241d45345a68a30529a3c521052e4d1a9a6c83910214d2e26d80d703854d264068756a68f1844997534586660cd4890800d04354d0e19983350aba01ac111512586660cd489253418a12005c111436b8a6a0f341b5533f82ca01ea99ec609080d4cee1f28110a673151c1ba514b8942452a99bc53926514cd6278848ea66701141ec8368a66313c4268532f8cee112431e532d876e0d7a901c53924054cae27884c8a6530f2c1b353218a5a1a6c322850b0afd4c5629783668fa700fc890470b8fa61c2a70ec331066a387271bc331066a1652717c08d0179387604c82389c3319bc1784e158a8e01541bd4dd58a8e468a6d2c3d30189350e30c810d084930566ea929f262e38548c58e1d2652350c199832f1c6e38646d29321006e112c7178c150c220a0c3ec87d50f1a224c098863d05ce4c5298bc33106660a2c144930f8a0600448834e2fa61e0a5c70a4e199c6e0cc4199832f2576011c7178e15220e0a542988e19262e0bba994cdd50a3a082a993c53906d94c96308863ca6470404139532186620ccc08281090512385298fc60904e94c6e297931987960daa6a1cd431ba94c4630f91c49a874c44197931b23f614ec6d29107007a350c98e93191c314c76199832f05d94c6e8c58e1d262238dc7178da5089630d298cc15d14f60b2c5534e2f9c6e0ccc1978047220e14c47179317187a0bbc33c8e18a62f1c541998721065e0bb43555311a6220cc4199832f18e20b0c98ac2ed1c314c4e01e820ea61f0cc4199930ea6230cc4199827d1c2a4c3e14582890a0600448838dd4a61b0ccc19a805f04354bce23e92f2a4b707ac92d442d8a160e14216846e8c4b18a4312530b8d721b6a984c4f108114a1606b92849f9b0edc7e653078d6e1cbc0f19305a41649ea981c1690f26216c27752b78e5e4ada980c7490d594bfe91b833ca5fb05c497dc6b905f54be60f69292a5ef07b427752f58cba052415252f3828a195422952f187aa1702977c85b10ba227444586850e0e17b2974c5c90be51e76445879c98033c7c0af8fc497fb4ba46008bfca5db1c0c2f652eb85aa050c32b82a4a5d3300469685b119f94b9e97390cf0cf643ea973c6770cfa4342972c47d19a14676571919d19a14b5e96b8ae6a44715a491152e38b5a1b7a970c15308dd49ae0f4926aa5bf1adc92552dda5ba33542428adea5bb11e496dc47b15cd2f3e32a8680823b050c0a28bce8233047408c81daa1d343a47c783b321bd4b662408ccaa5af11fc56e52d58e6a07a4242926aa5a70cc40bd81daa5a31ce42d692bea59f456c12b523583de48d28c3c7e505f9160e0b991868b03160427f8582a59b49ec965d0c101d91ea63d480ec82b307b426a80ef0ef61e043b2885d02b213ba90bd217031544ce26a847b028a44ca964c5330c8d4b1e0298218a58b167411f52c3824a07740c752c183c649ea95fc6b70db54abe957818ea57b09f486152bb82260a2295cc15308d94ade277920ba4161b623f1c2a30fc61c2a925c72f24954ad639681df0b5a02bc89a48318f4e20c2959c0ef242a063a958c7a103214abe3cf87eaa4af05c435c9257032148962d69224a4ff49fc1ce52ad81764aae3bc8808a5531d843dd52a7a22a2002952d20b09dd4a8e01f8368a5431e4c3fa833ca53f14ec105529d903e082c00785010479192e296864a831b049c0c6529b9096216294cc1e500e603ba94bc33f03224a563cf87f8a52703340765291907e215c277514f8b96453c3e485f2a51f187c8db528183b60acc13447a98f021ea2415c84b105547ce27791f302dd46162e580cb10ae21748ac87811116461494080eca51b1cc4937528b90520f82944c6690e4d4a1e1c692858b9e0f82312c6250e4d4a0e2e78256a503090c2f9527f8ec61eaa93ec0cb01d949ee39784eca4f305c435c82fc8b2b165411d52778a72442a93ac73124e70cfc36d927191061fca937c1eb0166496a936c22f05f92106417886c88ab210422a5227a44e17ca935c4ef23e605b2934c1b724b5499e86084eea4cb1af41c6849ea4c70cf43cb816ca4c3035c1f147858f0a03b292fc6cb096149760938168a463078c0579207246221740db878101d9496e19f923701d9496644885f28fdf16ac39681730d6e0e3436d87ef093d1e963cd87a4a4af1b6c3d0c7a1116949560bb86bd05f9494e0c89251a42a03b2927c05f22a9493639785b1249748342765249835a0bf2923c53506cd4916398833ea48714dc10552418b920f8291fc55d070d48f60b992398d6e127a3f7c7ef116548c60f19230a44b1cb491c92068bef1ae445685cb045e22148ac87e5244a095a2f8c5f70dfa17c291cc85910ba220c4459238a4771cec19f52398db61c0c2f952378f061fe28d4c1ef235148d639e833ea46700f48835231a40e455c0c851a98e7a46a2917c78101dd48b644585f4a45705c40c848918ff62242914c0b50b5e0922889c03d2225489e90f84ee8f2f1e5c3fc5225836e0bf28bad1750101488e2e485f4a44313b490fc85f111d))) (q (q (ReplayFast.packedGroup 6 0x90c7cc825b047906fe00481ff08523e6c24c81be8833151c4dd886884830ed42c3808f06a2033c1ce83dd082a10641c28fa10a8e01541bd89bb269102b60079105015a3b9479d82411f5506fe27881be8483140428e8fad04823e849ab937b1f45090630783510a8e270c65383b51f460eac1d4849907ba04c4408880d110220e443384210b4e1134227863b199a3e9c33784b5091906fe26384c9062e0a3a069c80d06f1033e047858726b102b628185010a3a00ac008800f001a042c795860f015a3c0c76a80cf107a20cc3c787bd1126034c14b8ef7051e0be417f932b1de9034e30791390c7e4cbc0c286cf26623bfa067c42709320eac9bd8efc815b140c28e84ff0f5a21cc307810b0a02147427f8351037e034c0ff8297019e1e3441d88b72272061481d8055194e02b43b040d38a02034c41a880d194e0ed480983a907ca0f7480881318a8e01541bc40d3884e12641d5937b2025033e44b860f265e18f433780cf0f0e20cc82040cf912e183c31e86710cf219bc0df863f0da21b3c997810b06a244e40988185030e055c3ed8839019e4cc480b40cf8fb207fc1418285019e159427e85a7194d033e17c832b0e561ecc069854900a6085c27e875d0496033c2c485a704822c3480384f119e1034e3dd82a50fba1f843f387cf05fa1624121808d09fa08c43ae854301a609620dfc60f02160d447058e0720360a5c4ea8283050a3fd444b863f265e18f439586b90cde19c4820883d0f1e44e40988189030e055c36d88af11661f7c0e181bf00ae19e41524ff58c1e042c3c6883b116e10949b4905093ab183c08587d90faa1e3441d8893116e18f4337904090e713fc5cf822b045221cc81591a71ff521ce307810b0a06140428e84ff13aa21cc14749d58a060a32439c229045621cc1a88ff50f7620ec2128427089a12641c383ab13a93fd617c932b26ea0a9c8aa825b200121ce02a8ca7076a3fd41d583a909320f74213934d10e53fd681182a71fe9275617c9021207a40e415382ff076a3fcc80289d50a92090c8bf537585f23fec99582ff1fd94cae2c48243234140ee2128427089a12641c3932b20754106307810b0fb71094213844d09320eac249905126f641023d6c7ad06a2183c3ed8c34a34f0a9c1104f4d8a924b1a3edc299051a0a3c7ae8f5105360a9c17f8f4b1e9a07ec2a4822900a616248d347ad8f5a0a5c7a747ad8c1e042c1a88b9f04523d2c7a78f5d044245540ff829b04b60a0c7a687d50fb6162444987ad0aca18f2795cf2b1ebd3cde2a3856e9e5f040c0ed4f2ba0b2003c9ba810b0a02329c1da8f2f07560ea49ab849907ba3cac2a39379089a113c99a8f36a6f34ddc1ba5375801e4dd49bc537b876a329a9bcc10b0a02414c65383b5208e0eac1d4935709320f7481f844f00aa21cc9bbd34d08454dd60858501001e329c1da904707560ea49ab84f109320f7481f854700aa0de44088839084611342475359876a0e6a954c5ab199144167d4935920ae413c015801120aa140c28e910502160d447809375052e0a6480c9029051a0a3c15382f905fe3fe480481fb00a61624121808d255246829bac60f02164da4212883d10661e3c44991390c7e4dce0c286cf26614da62269334a6bb1e3c098535995ba057c78052e18cda4b829abc50109fe0f941c28017075144460478587076a44441cd53538d3e463a9a1c1e1252d4c3607f80c4a32f1bc48a5c5330c9938661d885870b7138260af807a9bd70f248a54ddd8e6e0cf202bc1fb0122015c0054dd98a024d726bbc1ab18a931d63b3880898e3142c281857e98ab004400f80c0982b0d8c8af85b69717484c212489f8dee170a1e6c011003e03fc0604281a23e0de213fc1610261075e60a930d04fe075c70c8d3d005a35da13fce1926d2075c13f9197079e37920ebcb8b04fe38646f283cd06620cd460a8333043a142410d801704822e2c70c8dd904fe013c9a98e01268637ac6f283cf1aee02349ac8ddd03fe0d342a083af0e4a075c704851f0b12090c1dd83f126e6179c20183ff0b6e0a0444f4c03801a442a140c28110f1227e1988333066a0cbc5258b9118e231546018c7718ea173c44f915b10c10a063a9828110c938669ab8c1497174d4c60a8b8b26ae38025c5cc1526ae0cd460a8333043a086c2a0804f0a4609fc1d7930d06be200488a832f1a7a2e2c6f093730bce38642b55373866a0cbc13a4b8b90024454404877306660cbc115936f00f6468c1738b8aa24b187c8da427f982a449413f5197806234f213fcc1526ae09fa8bfc58d22fe465a9b7c22b006220244008773222a01ec16a91a2a6af0ccc19a935706660cd410d9345801a441a9a0c23b268208e213fd34504fe38042918de484ff4d1460a936f04fd4dc63ef87a2a6df0cd4197860504e94db628485baa6d7150410e5369a61a30529b3c5330c8a14442dd48a1914205a29b2c5e70ad94d8e250842ea3d3112c8f4536180aa01ea9afc67918794d76288864684ff0cc4199833504fe37749ae80190522142c10e535d86660cd410d535b80aa057403d535986620ccc19a828b0512142c00c822284ff09fc7004df7811a02ea6f8c4a10755315e403835e84ff09fc9868d3c84ff07fc9a1833106660cd410d821d1bca37ac704804f002e14242858541069600c41208dd90b1209fc6f883a907ba) (ReplayFast.packedGroup 6 0x24e2478ec280af3b3457790391d9a14a4219871309ba1c7c1b187ff100a20cc4408d1500ae183c808810b084a214c31d863d0532049470280e5012611c423d86a91a31039636992431d95024e35b86cf08660d8c3ff8833084a05144048779069634d426e84d309be138c26384cb01ca0f1c0d58ead1b2e024c0478d0513ee02e41c980d10ea621940f287a306e6196c22a43c795fe1fb2072c49b02ee3ab457f83c70792392476591411b2d024e0f484ef10b6215c3c988490eca05b424f809301ca02e2429c4331d9a015c307852906c61ffc4199011021644e4212484da3a21a123f6c3c7079239247658d97048638ba30bc48525c9015e68a8ecd0a520d8c40288810ffe1f5440484331a6a138426984df1d760d648b78e5d162618443c7852906960a5c42a81090c7e18f40ee81730c2e0a14141849d0286213442987df0fda1e9c975805724f13456766852906c64b3c75d8ecd100a2204404878f0a52345436784e109be0d648b78e5d09ba20ec2658dcd030a215268acecd09c2137c1ac916f1cba184426e863b0cde343c2488d14a59f3b342948363100a22043ff88330866183c210842702164cbc967863b227319bc23e9138a65f10cc389871f05821aac997847b22714cbe26e84df1a254b3e21984dd09be344c0a281e908f61cbc98152978a0208fa941c06122f12bbe225843f15de37321ecc4dd09be0f640d584c8a4e714e498c47cf89c2138c3e7475f8ebe2012934c3d1098d40ee1d983629a2b137426f8d130e261c7c76186a908f234521ebc3d70fad3cae37b84ca99f30d041924b1390763732588d35d10112bfe26f84e3014a167c1d647d98c420a3a1dfc3bf0fb12bd61dd8b0693ab1b3c26544338866270e76188bf89ba1384247443395ea3cac21989d515fe2bd431684dd08e21c4c38f88bf0d620b0420a8b0113860d045664aff89ba137c588847315fd2bd623887130e3e49a43548dcd117e2bbe41d8eba94e3137426f84c6886729c457a89d509c2137c5898aef15d6105475d91bb086620ec30f8e5d1b9a3b3414b8aaa9627137426f84c91d962bdc7458b071d5a0ed40d58d96960f137c27183a7074a2c16007850122412bde7d183b11d5929c658384c5160a37341d78af51d96137427183bd07a60f2c7568d971d16161c019808f0a4e3e841b18b0114e22bdc40488030ef2457470c85b32462172481d4b07960a37345838fa107963a2a068c0d101aa1d4a582c9d509be20ec75d8b05162610545834b05898a04e245fc9d509ba138426f84911d8622fc5824afb8e26137438f8cf895eb137c27183d10fb23ab437b8b1315f60e3457a52699d9a275438984dd0e3e3b0c3548449160b2c1423c8b0099f33b0c3548cf8a47f14ec89e522d89c2137c410517f85fe0c6a89cd1bf1d8544168fe8e04a07f035c94149d593aa0f2c745903f1f42373441d8ebb087e3b34866c4dd09be411e0d490418dea132a4eac4e113aa2a6a81fc4e115f940ee39c80b918af078c70784ec90fb315c43e5039806e404670292011b992116244884510013fd606b85cf259d3e8e26f84e322ca1f646cb83b71d953e8622584411d9a3cae4348eba982b305419e4ef78e72481c707d21f0be9381e07f8d9f868209e2586c73b0675275627184e115f2137c5848aed161a27541c68d971d963ab412181111c91305691687f693ab138c2708af909be2c243ec89d4961b138c2708af909be2c248b289d595da0e3475649c383de1cf435b889b137749c436c489780be020a43fc05f10f300ec8a24873854e0bb241dc4e109be20ea434c61f237520ee08a843090430d648b747e38dee06a426547e18cde46fa3eec34105e11f6e6c591e51af91f6626f84e30b260e923ebc4dd09be1bdc26347cf80c20e0a3d8c72f0dbd1eb605881df0e5a49a494b478d89f20d823c3c7310d6e49ca3b1c5271829185e30b86b905091ace035923e8b9b1d1c35845658e821aca279d2a70ad90d96291867d044e15ba0dfc059042d02ee10b82190b9a195c3f140ad9dee0a5c77240ab80560d9a03ac63b0b5615aa022c59f075500ae022803f009601241ad85390a6a0d9429780ad219a00340078011005606fc03a84431ebd01d6006800f002200ac0df843d0886415c085850106a2416482980bb0486402c11f823d05f20bfc125825b203a3ff40ff86190a9208a402982170f661ec43b887610fae02ac142812900e902ee7078e130a02147427f80bb208e0eac1d484a707ba15941158229205a13cc7fe45658a3a4d5c278903f0a8e01540988815223e1dcc43880790ada038c2b240bb8b0e0ed405d87750ef2448c43f80cf0b6e0f742f3875d89e2101a05dc3b5011e02ec05e80e3030a4c2427884d107ba1b3c88845658bce104205dc08f076a02ea0dfcfa91dca140c280851d09fe3cec0df8fad0a0213fc21d8fa31f4e0eac1d484a70ec610ec7d3875d0ac91d8e6d18d9f045608a47ce8f9709e708848aa8263055e1c9c27986a5092d1d761ee8871223e04c41f28fa08acb14749ab84f11f42159479b4671898e05f426845a7898e13440be84b08acb19bc24b44198c161c9c120c4970cca123a0dfcfab06a2161c1da8fad0c1e10ec7d3824110422074891876310361de441c84191f420e1c2268879076a161c0478351037e1eac2a48f970aca16e49b980bc8acb)) (q (ReplayFast.packedGroup 6 0x4d4c3d1851f028e3a423d1cd55005e39948df822b02ba19bc8d8465b8f4614f428191bb0cb51f4e1e583688f47138426f918b0cb610c4008910a8cb737ec21e88bf1bfd1506017935a80970f7c2a085230fa6012c28e910a8a8315841ef80bd0a82462c69a87d28a830f7c8c5856107be02f42a08af70fa6196c6d587a28cb70d2c2a08af7114a200488a8a831c4615841ef80bd005e1c4c26e84e10e3e12443378aef0cb61aac3ed8297162621ce1a088728fb747b44bd87da95df150457b84170cde1a7c8d1822b15dd2a0e1ef8a8322f213fc1054a839b2e0f7e27084e307bd1f4e27084e30fa5225e60183828fdb2a1c5428473150515063e785408fb7138426f860f0c222c1c8b78b1284ff042c21e827e8a8337bc711803d112d105e2b085410a92151c3f68af72506105c05c87e30fb606960d28138882f15242a387ed15ee34542a0841724664c4c281865b05320a5c5778da916251fb62b08d750fda105c05e8dab82be2b726d4ce23054e0a3400c91a69b2f003440f4b1389c2138c5894d758a8e15246ba4d158a8e152468a8d75917e1e8a69ac44b088234d432d4d69806e0d843ff87d502120a0c97591ca9a6b21a45834d33879e443a68acc350fdb151c2a48d150cb621a46998b0708721fb268ac5470a92158421d84491a2a2c1a699c5470a9215844348b07087a02e490187da9a2b20ec3f14b139cb2479470b4b0789c2138c71491e51d312bee27084e307012bde27084e31ab247946a34aef89c2138c73391e51c351f6e27084e30fb529c68848768882f1384271841693ab026411e48418ee6205207bc0f723991f8e05e8da2878b137c27183c522c9024e26e84e307a6024a3ebc1ed22a519d60fe851f26a902f690080bc877f0b649508168817b02e41048d74817302e41df80b900ae19d43eb8aff1b56147c57a8db9006a0edc05e47d78cea02e402b920115fe376c2c482430a3e2bd46f48035076e1f5a2d1c5a30ad51f5e56286cf077a29c205ec35f0b12090c04683b7006a02f23d5d2a723451aee17c91408ceb37449008e0c8ca7007c007813a8b67061426440bd89ba137c05e458b83be4aca05cd1f7017102f640488030ef2457405e85b9030a275229ac1850995085e2a480530452085a275c3cb2545134e0d4813c891b137426f87e2882f15242a383df9bae47946f7439d87660d7a1a7c1ef01cb1cf405dc33d228e13aa05ccdc1017603946dc803500ae148c1d9835f0ffe448c1a783d11ba2033c1ef808f0b0e0e74401915d10121dcc88f8aef1a66137426984df017206140b984cb0d9e38642d980af0bce105c0808d3b00aa01dc1bd81dd028a1e940c740b987a237446dc803500ae148c1af880322ba200488a88090ef22bbc26e84e10172038c20b85e70ad616cc33786cf091a372433b86491ba5105e26e84e3081d0d3e0728db9006a015c29183b306be200c8ae88090ef2023c26e84df09c6132426387d7030a1b3c6e880b90b0e14d42d940e5879603941da87d71ba1039626e84e3080e1024656827101ab46a463e40bb817636e48c58da28177370405d84e309c236f48f28da903f60d3c02b8aef0a4600d41d9835f100e051c6e8858701aa1eac367860d2376371420b80e4828f137426f86f724d10356401915d0ffe448c4038dbd0766148c27184e123ca36a40fd834f15de161c06785b30f561aec06a40e59b8202ec27184e11b7a47946d481fb00ae2bbc1d980350a460d8c403834f0f561aec27184e11b7a47946d481fb15de0ecc01a852306c6201c1a787ab0c1a1ffc891808f0736200c8ae8801222a03542d9856b0c5e19bc6e991931b45035627184e11b7a47946d48aef1a66134c2f485eb01aa08a46d18d3b240a082a06ac801222a1ffc884856f0ca621b441783e301aa035c10b40bb9b7a03946dc805701761f3c69d40bb876600d429184e309c236f48f28da903f6023c1a78aef1a66134c11480530cea0d7c6e987ff100221a488491230ea644546e28219073a051c086856f0ada4dbc2c587330175039627184e123ca36a40fd808f069e015c57784dd09be03941e58dc5098e1f5c37a8dd11ba6147c2c383b50c1e49fa33ac52100a608a4016808f06be1ffc40091092246445410c8217073a0e642b7856d0cae035c2e5858b0cea21041f14aef89c2138c2a485471b5247946de483190620f8220dc41b06e61d4a4e1c0cd03da214e93380ee8fdb138427185490a8e1f4e71091e51ced1e8e27084e31c5a479474e465b89c2138c71c91e51d4d14d607185e7081911562708cc28867448c3ff835e87b300d405e877910120d7a1e3d21f0be50db623e856e86d738bc955889880af015c1b58e8b0a720db498c8dcc86db015c1b58e8b0a7210cc1e38ec302be0db46b443c989ba137c37a83cb098d0f1e1b58e8b00ae10cc26e84e1264e12446b4869f02ba39ba1b5c05709ba137c1b58fa1208e37321c9c0590a960de21b5c43309ba13842478cc3198e11ec761405780ae0ebc1b58e8b1f462bdc7568ecb076644146cb436b80ae0dac1ec8d9686d70ebc21983931d5a0ed4765836b0a6a37343e98d6902be270a1c9c3af160d024e07f840880af015c745809309ba13841e58ced091e2bea072c4e109be10c48dd80190a1645e2049cecd09ba13840728dcd0892024a072cecd09ba138441d8ebb0876) (ReplayFast.packedGroup 6 0xc42993c58f0b794bf60ee84ef10b621643c9879b23af475c0b452afa5fa05c495753198b1e16fa2edc5df0bb54c3e5f48a9509062f7a979d0cb216a0edc7b751f588d6119c0a88384a02f0d641aa84669f9b11fc5fb8a9892af25544ab851a979f0a5c80b4a67890207a409391f5239d1ed624081450f6a2f3c22193028df72c8c5478a990256299a23fc48308fe2a72343cfe51f9a3d12341c6870df61a0a975c72f09cd2a0e54184e8a55711b495584668c6f33a46668637187d4b9636c87a18f42063a971c63918792e0e31a863317054b6e31c86de81cb0b9c07252cf8c6a4b3a96cd2d905ce0b6c54752d995260b845e252d789e21aa293fc0b524fd2286093816e8d03228434052a58e6a13ba625c0b11649038600f801901c12f268fa84e896bb054c15f47b1a54a1ec20a4c14908a52c9e5ae8b27166d2d76092812718952c9e0948b5c96472f245938b22979304940938bc8a3b7476c276501985d61aaa7d4cfa92032415a541d15715053d362b48f4c9083015470a884100f14b3e36b87010d01406614b9018a5730c5414741bfa26606fa959c72f09dd4ac6672848319913d360f48f4ca557053421a52a7816a4a9a0d0c14303414a9e0f1922a98531e5c61452a18e7213ba948c73909cd4a1e3ef82a4a507226c93892bea4ff04940b75277890a322a934c65705aa1a127a6c7391e9a13ba5fbc481090a2fda933c11b03b542c60888f6da1623dcc7b583b11ed94996368886aa4a3152c1be521f87622262902c18102fe10d28f9c153057941ce24586b0a0db446c11841bf8a9606fa7c9d0ed1f260ecc8714f65a0da3d941d99072a3db217c273484b823645da0d7c84b0fe506b608c8434832b05cc95892be83271a9c2c0416f832606b40ca416b82de06bc0b551d7836a063a000c00106bd411681a8f5d076641128e8ccf30b5a33d264ac5ad192947362d685af1965472e0c08310a37701ac8aa510f80ce443a5d8c5ad0b5e2ec288ec549042e44742b640ad815a3c128c9c06908be0e1a8bbc301051d45be71492d6a2cb07a4242865702861cd48b2516d8b5e02d41c68f86a2cb13bc42d87930fbe22740d08169052e1a028a4c657028645228a9c73503d21214277514785b22d9a7f7c2e116c13e5e7cb82971fdd44e61d88894a2671ecc40987aea21f0ab4110510b8fbe4bd2882c305047d03960f380e4a1df04a40b4504782d206d40c540e5890a039281dc1ab018940e68d68078a05f19e487c50118c6a43427d1c119086d2c9e0948b269f2b00c47ca4fa180c246aa7cac0791eaf45b444a4f4d90ba17b644585ec9def201c6e8426584ca1792766cecd205e0ed47a94ecd876e0ec47ab40998132030a5dfd0e721de0ecc7ca4a718062014c10b8a7100f12eb65b88bad0b622efa765c24b042d3b0e0308384850b1844084828489e713cc1af4c759ba231d410b4ebb82120a0a756c01704790a4628184ff054e469c00c82909d3b07a48f94e8b83d244ca737c1df22ed30761218c1c958b149c562439d806a0e7272ec72d25c522f619a88bc9c9311146e047b588f21ed271cc035207538ce29191f08acb0cc42b243658a920d92716c32d269538a624292d89c4f035c9434e2382ee4992106c201041908c612182309c3308a47a64e1783c24912453c34b114d22961a588a49c0b048405e403f807e38ca0bdc31d064a05ec1884dd18a462252118c08d0b1208c26e6c44706c137062948360808f011c269413d821e04f201dc03b027536ae33692b89b5314b434d91d6854715342a787268343195c15140fd87a6007c00880fd034203026c9c069070510b600c814d085936062aa83849afb1c9438e84e102a211b4032c06503b535d66718ccd09022ba26a3c625051d34d627180db03b530a60f38168967f07840f581e714192b3659f8d35185204945664d358256049c5534b3f94d62cb40948b3e9a2b167c05284c5097a0eaa2edc5db0a3522ae39e88aa980716b439685f2971703342e483e296270ef405184a907552c1e2e48ef695ef05cc5414aef83da49ea541c1e3032121fe05787db819a4944915436f8a7a0dba141c61105051ed639a81e925224bca3adc2971bbd196e1e488bf0ac21d6c05e8dff0f6a15843ad87e31076196c2b080bd0fc6012c01f834d10fe377c6fd87db089e1864086843917151f6e6a08dfb087222923dac5610eb61f8c45f80b9007e1ed4153871f0ac21c4c35887db0126364a3edc7db0cfa024c6c047db89ba138466a92db19c11d6e0a384dd09c21d6c3ed897b998611ec66347db917e4a7c6ff475b828e2b7232dc8bf1d0a196c0a3875b1b5635523add3131bd1196e2b080bd1bd1191e3108646879f00e402f875a878b0614820403f807e22fc716403f8096158432d8e21078a051c01f8dab1a8d0f1627084df09c602e43f18d7d10760f147148e27089e32dc667838d079e32a232dc5610fb615844bd8523009613840a38361100a220432d8e29089e330a32dc4e109be196a4bdc0370fb702f46eb47a380020d8232dc35922de21a470b93471c7100fe01f814708e21c4c38f856124ee1aa46658e390cee38b20a3c65b028e1e8c3ed8de90896384a3edc12109c2137c4bd844b0fb647224bdc4e109be3a043edc431261e46ea3d1c14710d24a7c6fd41478cb6012c2208443087a37a474a8e852626)))) (q (q (ReplayFast.packedGroup 6 0x3362001c80f223e206c3ff839900060d7a9fbc4db09ae4fdaa00c43f2801484e9098360a8030d8490993ff89ae13643078420a7fb135c26c843f0c1e22649098420a7f7211c408439789b6135c2c38396a673136c26c9338a7f3211c24453f7811e0e629fac4d709b2042c21153f380aa0dda04ad11b012a08cc0ba8752a6df00b403c52c78a92014c3ff936f22124b1a9e5c0d727954fc632086430bb54fbe19986670e4d4b8e2d6902a808b0294022406b80d64b8a9f6c6650d554fae0098021018534a66948222989702cc62553e9955201cc51d52e38aba0e12236c66b08d94b1618392c4837f113c0df46378c6e189c61a8635199518ce58f807314d9189e31992e28c47189c3118726a7cf154c11053e595b229440398b9a8c37187430d8726a7c71a748c7452f8a5e4ca20c8c1df015e064290cc53b0c99482e36283109cdb1cbc31c86b92416139a735c0d72431202e7368e6b03b5114e093847702d2202c22953e18f361fcc19c40bb8e7607bc05d53df8cc6198428d52ff83d64bfa342c65508fa1a129eec1eb00e64bfe97f80eea5ef1ce497b53db8cca11b21b5c3b706d54f662ac8726a7af080c13453d58026006c04053d3a34a09a29e8c1eb067d1f262e585f30f9209629e5c5cf250a4f2c12c470b89b60cb42e7870b04b14f3e97f80eca4b3172492c49439286251401453cd80c202022bbc59b074915d62c885bc85e719bc17940c78aee15d406353cb905e1f427facff524694f2632d8056a4b31cec92c833aa78f15442be4c578e72315a9e2c10b021242829e1c3e70221373639c872f194532760178dcc873b148c1ce42658b320992020c1a70081288e0f28a2285ab1ccc64e41a185aa0682930c5cf24c110b6334842c9c9300c472451f38cda47ca8ddc55d237520c626d883088370d3420d514f865a453a940c33525013ce62f185d704e931b679c8c6d2786324a636c2cb05ca31b29e1c2d318b54f060a9848e9c1f383c9504d8187d636029d5d3ab27864f0464953c385ca0ba456553c185c62bca5f9c54d0a5e15f254cca9917ea11ec5f94a9b88e6120454d50039ea6090c80153bf8b2e0e922f2c54d0bc93f8645c8fcb088e10e47f0479782da1e5c19c4f599eb241429dbd3b720554a46803938a878f1ce41e39290a77b155c10e52218e7248842f942cf97262e9c1678b8ca7772e4c5d382e714fd2ede23b8bb684cb155c13253b98a6215f29dbd00104863d42803cef5200e4e7a9dacbd511562f92770cb9311562e8a76bcee1044e3b5a5c7ca81172a0b345c74f39975e2e541678b8e9e1741fc79c82271e1541fe115822520fd4ece8158f03044a3fea5e4c1e3024e2f22803c24327593bd677a8ed49eb3401c1218f589deb090c77a538ba7163c0a9add35b24754ec69ad8338a75f07bc0f18b3ca6b722449ad5351812e4d428b3c05922cd4eb67ad82291e95413621c904ca7572a045d782e717294e2e7fd822920a93efe7de8fc7087e3efa780cff91e023bcc1138ef89ff34e2c11582251ff14e2e7f8822920513cc62ab826322a93ca60af8b009e4b00c48984a71845229c2776ceed089611048634eeda176110c8594eeb9e4a3bac776843f1de13c96792844b08823cc2792cf2908863c92020c04127154ea64558ac8a74f14ac2be53a5890232029d1ccd108ee2b8a9d0d065219208a478d539d97260d3c5d151f5974e2e8c2428a7e9afb0e046c091f5273a12946be539fa01208a47f650f59f4e057481350dba1e2437c873843b21b543c68788439088a43d2878d0f9087e43c29cecd8123ea006421a539b806e112c898538f8c564e3a9cccca715b2120c6584e0f8e72383a541c1e315051a0616a868099ab1ce466a53978e7207a491347258e4a1c8c9c2c119086133562d7922688eb11d49c28ccb08ee33528fac71d0aaa47d49bd516f83de079c5714e29a2de38a4571535b8e7617ca12ac22f04a94756714916f15a11e8639c9226831b07740c646178c2e47549ad8b008db71e8436d50eb8b2e0f9c1d24f919f220ed48755395a17e4b8210cc0590431193e3279278918b231c4628c6290ef1e3c43b4a2383ce077451153938b1e16ea9c8c8830da94e3e08f8434a4a30164928407f807201fa823c1dd024a411a43dc58710f538a68b78e290906331a541c171150545de39287230e3a0afc0ed91770e4a1c8c08b9266a16f433c7b883b7216d4e3639d833ca717045409b4fcf87663f3a9c4c6210519327639a873719394e1e6448ce505ce2b929c2c48308fa330a23acadd15be11d457353838c6a30e29c0cdab23394dfe00f828ea6fb1ce497e537b8aaa0e0296ec4ff26f5467696e919c98cb05140a18c64a6f714042f253798b2e0ea29bac11b06020a229b9c59904794da605081daa6bb1104452535b88f22bf2539ca7302562aca714ce2919c14cbe173932e8c9f193c985532f89064cba9acc01707092f262408bc8a3bb166411d4a6794ce06d409391dca6ab120454a534b928a250c28d53318e5e4cc29a4c54d0af94d1e28585110bc9475e09281dd23ae0cf2997c12703ce226c8ebc7f50ff21e4c3cf91d68d03050c32b86809f9b0b6461e4d218e4a1c64391871d23a63484102820717ed2ffe15d82b9029e45525fbd32f057d11fe23f8a9f17ee2ffa23fc47f1f9a2fd2998c1e9090204a4981532f8396) (q (ReplayFast.packedGroup 6 0x15242a3905d00ee42721d0c4f1091e0edc01580590a3e0ed484f81a1014a42140fe8589005a13c400f8017075e11343ab909d069a38541d08815101a08a43de886720ba183424c92890b451d5e1db802b09e20ed484f81a1013e028c14e8e57075e0f9422f8f2f08110e8670a8841223e038c4389365082106fe8d6856e834300ac1db921b1e2601641d0905d04520ed484f8757210a05d61218b6881cf0edc01590a106a208a4029802d011a07ec28f8e511caa42740df8e151082093440a911f01ce1ef43b38773001621c49958e1926c205d40d08f368eaf0ebc088933b07ba4274069824b0eae04c489482168b474b8410d43a180560edc1da909f00ee427410883af016e016414e8e57074214248dc8b13075213d430583dd07d2104407181030202076c8808f1300aa04c42d188150f761dcc24c936f043608ac15690948743016401583b7076a427c03b909d04220e843dd85a30eaf486c78945b39626076a2d1c8130a8e0d3428f83b700560ed484f83af005a01540988e1507ba4f2c08883a7210a12840fe808d183a428420e8760874308441da83b70056427c24c9155043a493c02780191e260df41d080d321090e8601583b7076a427c03b909d00b204c4406802d0a8e0d34101851f075e07f404685890eae219c807860d0b460e8421a841fa1424b8420e841f199d0e86306835709420e84850851b0c1e14ec85345a3874e128485092e1083a32da1bec3b5076e00ac84f83af07ba4f2c088837c893300ac1db824b04b60df6118908480b30edc01590a500b241742a986090afa14c48074379876a0edc015909f002e02948aa9085049608c205bc59b094e0eaa03bc3e500d5016601583b7076a427c1d7805907d24c7407a840a80b300ac1db91f71f7242941da909f075e168c84e854b00b201dc1ee83e7016e42142cf80a5008a37c424c84a7278a42843048379082213c4851844f087a4ddc1be4379a1423ee49e2829d1cae040478985810d4244b485188b92025034e052859f047902de1db802b214a18241d783b7005647dc7dc80330b46427403b83dd011a0ed484f80d3048602da069c0590a960d340fd80d30ead02de1f393c509424f14082829d1cae02dc20884f50503188c21a4107a7f2204205bc3dd00b2152c01980e307f616cc05b82810ee901de01583b70b46427402c854b069a07ec8fb8fb9006639441da909f075e04448428243011a162498b84f121464c7420580e302023c4c0af80770ed21db488d911f012a1d4c3bb823106f2041c05b824d049e0624418531d80560edc30490a4a62f00ac1db83af267a42922d1c02b076e429414e8e57076a427c1d783e52356005c03483a70952076c27b85a2a243027c1f483a68b470ebc99e4577894e15da03ac6090b0100262278547069a19dc21d860f00ea0024003837b1022447c406888110e2219c2d1863aa02b4d5c1f29121001a003c9a7838480eb183c2a38525089e19dc2128835106644544498074a0270154227940b084500ae1d7802b00220da2015d317076a404c1d78367075e0dbc1b4802b2029404e1d7836f2512404a98bc3af0a060d9a94dc61f2513128421a5237a46e03aa0d0c14326e20682933d395229912760f1917b25361272711c5010a221932141c3cb23fd08563ea81fb0c2204244328753042a0a0a427c115008d20b6270928883630e3435e81771c46127c42781b1105a0f82078c26122a903ae07581b101e11e9e19581430f4d423e39881732685127e276929b093d40d605a85b10491400e458888b18052e0611c823b003e2e027dfd3ed091e1aba776c4ff0a161932756c21d043614247564e8d8486423a743c6050b8106b606f862303590bce14d82f2813b08e404e93689cf30bac731c6670d61394e39c918525ed38fe7e28441217138de7768fbe97031424288828f17fd24064808c3d05d22e02480c2dd05c22eba47fd38f25c100a648088ff0051170e28a85070b85387638b846e9bcb149c291852921f5360e2d785b11a3915ee28785070af5354628985050b7531b628485010af12e2610293d696f736ac8dd91f296f30ccc0a592670cce0aea5bbd00320690a766f2832f066a1c5498b8e5303ae4c74731829d16ee0cc419987211c3a09cc13a931f17122d8c1178e3f1c6e4a7c74684030d56360c6364b7796ee4c5c7294b7796ee43746a84b7783ae0cc419a832f16ee39e45bd4b7796f2075c19a832f04fa09d43048e8704522dda5bcc1d706660cd41978b791cf308a413a86091d0d38760eb8225044e35448898e869b070cc48d28e1d1cf20ed46c14a1b83ce07ac50d45b98b1216e2a12c09b22c5508e0fe808d0ea5459e0fd9166a83313842719418a84314ac30085bc8f631cbc3d844278c1e109aa0fc26d081506fe84e81bf21414bb697686d6a83b1994233541b8c121ac22f0c3350bc21c9aa0cc5510701505e04f83a8a82b2d4457181251871504e29985ba916b22d43fd833ea8233af42208e8ea81f02146a9540d80e62e82954c53906cd20de26b84d91cf639fc6c2810d085220dc9fb525f999a4aa465346c98302497a363c6c70d92146aa05d34d06ed50062949400a813096c8dd400389b6135c001458d806a10cc9fb439f897a33ea04bc4db09ae025c2c6839ea80f14242df54058e8e500e33286a88733135c26a84bb0982) (ReplayFast.packedGroup 6 0x7b496584ec88df123c120846e8183030413589b2818320c44d98479018209b4489856712f22614309888f130a25e42e4893b180612744c54613819a217c41792072482260c26084b7156a25d22b3c5170a0a008c1a9801506ae441c30984c1098619346a880c30ace1ddc4ee89df13ae16b431c90588acf35441a9835912be256c4a7856709e2436a309c831081d159e2d685ab128d1276261849c8ac70c6447a449d898a10320cac3411df103064d980c1128a09b40ca41b186ae0d644d086c91395065628285130b7a11e405781850046005405f81df10620d5c1ac91e3032a27ac06680ed0efa1e6c0c8922b02e626b43648a04832b11e405781df106206c40ca849d13e21f6c4d7449d815e077c39685ad24ae22344d241b19252223449b419586b20d5c3648479015e077c1a083450362262c4bf872d0b5a06520d8c5170a0a14347a88f5d058a0b7c2d6899d1416199c326857d0d5503064d9826d018211e441886cf062a21340d884b9081906c60d8895b140a27ac05792f9242a2bda0d8c4d503be0d2439c9231240e23044a58953127e247442b80cd0b922c1c0b986bd065221ac91081b10ace158c415849d0c2621ea426c1df0a2e1414289850d12ae27a443f89aa90831ce40b981250ed919561aa8359028605144cd92e113fd10764ec87a725c22642060c18508f220c4011801504da12fc06084b5097e1414289835306ae0d642df841d1296254c4a78947071a02c432a441d896a12fc1a9835706b202bc20e8a0513d627744fd838d0cab13c4420441d815e12d425f81df083a16bc4ed89d302e60334929441d86a60d647be865513ae13c420e465586a63df41ab8f8706b213c420e89f5071a278223cc8310a0a008c289801506ae238c23c88ed04da23bc4688655119202fc42684bf096a237c2df916d11d1213646888ef0b92141428988f30b7a1cb42d688e5109a237c25988e920064afa426c35306b213c405a841d1ef919562e484c1098612dc46f88f3230623a223cc47904da23ba23cc4791192078c39c84ed10b21e6c44188d10caa23641ac83570d9223a4968831511e519560f18171031e239409388c688f309b423c88d5119a234c1628505002a441c41888e311de172439c8655098a0c5c25e88df11b206c4474465591e623bc282851311a216f41a092e288f3145c01385050046144c00a88cd08f223c4175866711a6441c1368319062623bc46885bd11e60a3c97182bb05ba231223cc8d306aa0d6497088e70caa11e439a88cd05be09b44778569109a139a48bc5c91e99243e48792e1122d2d763be87c104912c4e2e487a0956b0e344bf488d819a172495a482ba48220ac4464a8983da13a453ac85d0f024be24f9c12b0c724b92433c6650916405a420cf811f0610e47bb48318bc60d541ab80df07e120561aa83570bae0fc2409c35506ae171c2e483f113c11ec61aa8357019603343d847b986aa0d640a181450f711eee06f8cfe8f73265c97089f28f63278467f8968829f0bac333833305760ae40ea814f1e621c9a3d5c6670572479c5ff47779d9a41123bacc39090a2aa23b6c1e323b51da60f1924a8ecf1cfc24786b08ec30eec80a458f8b1e164439347578c7212043d845b3964e29d40958ab48b4716cc544446588ca168c16682c718591b56819904908823e9a320c71d0e221ac2317c6410c86146a306d04f0cf2414a2f7d02f21ed16d63a58e788b672ef41708b868b472ad41618ad2893342cc21d90ba88cb306c56182d918c1113637a9218883f107c7f284451fd5107e223844b21f110767c784391f150e864538035255900ee08a803a86fb00dc1af43798a46152427940ab81560da21b6c1e309d90a762d79220849f07b4952424d8daa46042f7420f96d228cc0398a94834319b45ae40e78f56374204fd0d11d1a3dd2005c0530015025608c84a1270a4a2422d85110b65016612d80d2805701541a8911f0ea6107470a400b844a4cfa004c3b700560ed484f83af00b2147c0d0800f014a42140fe82430b12113400484f7001642741a68103081210441ee85e7012a3c4c098880f223e20348ae887110ce16d42b5900f0c5e083c85340958012040c89f81a08113312c519400b89ee0f940818408801300ac1db83b5213e068404f80a3002e0a7472b83af03b6002484e83e51b02168c1c284650a120e94253872709ea182c203400980560edc004905d0c1a3c4c1da909f0342028c04f829d1cae076c0a083a121460294842801f00b239441b8800b0cee429c94d90a1089e039a005c34d0452014c0168589048607f428f91b11e6e058c438911b223e02541188131049a093c418400980560edc1d090a300b2183478983b5213e0684051809f053a395c0ed801f001e147c03b909d201e002c1159095041e443c853850b00124a24850400b80560edc3068f13076a427c03b909d00aa0e848518059005a113428f800b0f761ee44098771222a38541b6807a80170edc0158059076a427c0d080a5210a18347898077213a01541a68211005a028c04f829d1cae076c226858903fa007c00b80890a3e0df424c837902622e7410d850b102a20341d18153086e002c20f88668c1b00ac1db83b5213e0684051829d1cae003c08091748b470f946c943a1876e00ac1da909f00b211340d08017001e0e848a28f12889b))) (q (q (ReplayFast.packedGroup 6 0xc421abc2291fed0d5612d827486a71a2c34b8726869317e4301861a86771c7438886a8865b3f2c45c849d0fb5095e61c88ab184906c639889bb067505a62a5916682931b2c18f413783c607840ef8a4e8183081c10286cb0621020e25886c309a101c624b8daa805709c417a4029967e0ce2013c73b1829008e29585ba803b4514780401592e600ac26988f100e2242439c84e711e201c4484801503c6134c4a2832d069e26cc01580c111f2217444588ad0ac6242a00ac071005623c448484d3128a0cb41a780c111f224a44638739127e009c00e8023002a4a849138cd510ae21642d6802922b21e6c48583f7098a12e448188f5120a40fc1218af680e323c44a2802b065a134c03880c1010607a4950885b10ae216442e88630f2645643cd888b0e7204dc0dd81b5037a050c0a288ef11da22b412b922719aa184c121841d208e1314487413783d2134c1969303025249ac01592a110b61e4c0b4806d03d203d407f90d909a600ac950885d111625140118513047a141400a910712d224ac4099151244e1584803408391e22732038c02b065a134c39d834f03ce19541df812913f100ae4e8802b124e020c038832d129e263c46e83fd04de27044b380d70b9e084c12c87cd22b21f7c3f892f510c2272443389cc80e326cc13888dc8057020c015898e80df1e9488b402b89a6005400e80e301021b54493802b01061434110832d129e01c4783821312ce030403791e30f6101c62698015003a038c04086d50a1a08844a785050d3e01bc06089670426441c779406f89a6005400e80e301020cb44a7802706a60d643b281eb139a219c47e89c9138e31940b6865d1dd61e4409b883f096e05244e5402b8106126c01589d1003a1434110826f065a249c4c789670426478c7f8402b8936134c36a801d01061434110894f06aa1a7c35389d1124e23f44c7826f00e201bc4b382130056478c7f9402b93a209bc4b383fd138200ac20189be8057020c4c7821311860d4c01581b120d614841a441b18106263c109894f0cde145c013835706b214a41a4907720e2183c21f838d226206c413e828d20bd0d26109832d129e19bc2a3856b10e239ac88f87cd22160dea015c94f0cde0d241a9835706b241d483c908120de0e3c1c885470a4615ac438802b10c9126e3dc88fc8107253c04182eb06aa0d6497084d30daa1a9c47e89d10a0a005488389b30f2a0ff413787970046144c11e90d903ce0cb4013801d002a0d5c1ac89271392250c4b389c1273e0514117833903621fe43f88e2d22b239ac114904b0936410a3cbc1e7065a134c4e481450f2d1e564d981e7065a134c3ca87f50f261ee40b6814513911ee646e8073124d1e564d981e70f291e963c087f7067105a619684d302da05a4094892b00e623923cac32d0671020e4e887a50106253c3dc839b21b220c41aa835925c2249c47e89c9028a1e523dcc14103a6205449388fd0f2b079c3ca807311b91e5619684d302da1e543c089c1222e2372041c94f0cce1d1c47480830c121aaa041c015003a020c8f1894f0d3609bc86c8f01124d1e964a789b30e9603043338517004e141428688c917fe4ae43d286090c9a1aaa3d2d1e321b2141428689330afa3c023b2c8dd03d6134c39e84ef0eca21744e0878110621ff44b3432d865a23f2364c0b301d90cb619682c10a2e009c14787a50d92253c333850d01822ffa3d8c69b1e011e963d2891f058e24823d2c2dd05a225b23b2c0cd10a51b6e77a8f02865b0cb4364c2e305b2247a1cdc66705790cb64d98313073624541ac83570d920d544d982c112be0c4c1cd88cd25c223cc0ee87a505ba049436d892f03ba05cc96187990f720cb447287b10ec91b6e1388937125e24cc48e86b702e61cb436d47a583ba0d641ab86c906aa4b844798505002a26cc883895f0182144c4c5897f12c2235449d897d02e605143d288d304e2436448f89850b7a16b408093b28f4b032c3d28190919b265c16882c7123d0e6e4af835906ae1b242698027002a04dc1cd84f1099521ee018887a865b0c9c19688cc92bf0c544d9495b977e3e2486b83b51efd243e26a835506b23a2c3d3890e883b13541aa83591d1610724a7c8f1129d255e066926e92a7079c9c64149882a0522477c5c90b9623bc41888ec929f134c24b86d49297074c1f849478a4638cc2a39194927f172c2e488f91062240a494c1ed1ca51b6e2d686da92270b741748c3c91e7136426b89fc91e313c447448ef86aa0d644ca92e113c5184e1aa8359028a050c30948ed86aa0d644b192e112d503a606580e891d3134c36a48e7a722216224cc499088a10e486348e38e624bfa3d8c0c90f61237e0b9876c91b31adc39886d891ab0c9c19680c112c1134e4e3802706a600541ac88d509a6127246ac5170a0a2312468c1d10e4d0ae633382b8919b03044b448c98202470a415ca7525ed10a626c84d708510e6e28b85050c9a20aa1b9d0e91192434c1da8f7886bb04341ae87ff224620cc3a9839b06e6350a464c3b1076e3e0a36ad1e306a60d6446486d5138d2326013801509a5231637a864c9183149c89c488da2e20d8243fc527048616dc8af889490f73d5c03d486b8e2e1c3435642198a960862426c33704f120ae1a983591f9643843edcfe7088243ca309c99d25c228022b3c5cb19a912762388fe088f3) (ReplayFast.packedGroup 6 0x192076c0ed0dfa4a2c3bd457187f20fec13c45558b9216bc9ad451b87aa026228cc1bb02d9127e39885b1250505ce0b981e3093d14562338dab0cd20a32287d26700d647ca14ec1e30539141e38e87110d55134e09482d908ee05146148338862344cc10c42b78aa615f214fc57309f215c2103c02f1c1108162aa93d8802b00543174203802a1b1a063c015018d04d600a93de818300549f840bf802a176a043c01523a501f600a8c62804b00542e24021802a146a00ec48121dd004e01280130275006e00d801d0102092c49c82c5004209d41398941053e0c6c48680c103c2254419c80870ff1008600d801d12720d04010401b826a0074103801b0406004c49e89390a320adc15c88f705ba081405f88cf00fa01cc7834205803a257409a80810496080c4ac82750af615a41a09066832b18242838794826b0204109801d040e006c10085070406143c009893d0a320ae415b88f7122604d405f807d0afe3c0205fc29f017d04d60408213127a080c10382b912ba08044ac857b0ad240a205fc01d11ee244c4ae8939004a004c09a831b121a09c409289590af615a47e140878f3e158c4a64021810208041018213058a3fc200ec7970a320074040824b00360804010801304e601f413b8601062202fc1898087045e145446b88fb00e60b740ca40878402080c10280871fd90c461008203276608142698311044a1ec67a582431fd91e5e00e808104964c7c1388507003a1e56287857c8f2308bc80042b78102092c10382030a1e081415b4087840208148008225010d1466040824b068209cc040824b0682146414f82748a330054040824b068209d428c82070a0e080c3c882f706360c943338d21057e07542b2401d8102092c00e834104e603fc00e808104960d0413a8201040608143ca90070c0a4e2a3cac08104960d04991479186820bb200ec20300360804009801c8623080410293b6856f0adc5ff81cb0e2e0c423b2c1d71c02089c6f046df839e23420a7c74b029d16361d9858c850f0894963417f82fe0a1a36ec1ef14351b561ed903a8d931cf46e6465d8656452232ac5551af9184e39592ce8b8707a43da45bb8e6a299a2c1c2d923ad158e0f0858289370b848b2429f81fe126c14f82010406081420185c30c120404948449b893609c48d48940893710144aa42fba50e1fd214fc081053e0bec11783e085f70bec1fe8405040e0c5c18c80810406267c4d489a303de173c06b849b042626340d089a71a4611ec47d42fb86320bea28ac08112de08bc49c429f86320204125827306320c5c20283fd0a2a158c04089a91372279c16b903f0f9645643f387f1053e0ce437c92488ac70c648d489b08a2b02044c089711fea25da17dc2fb0101143605985af2269126e91a915b04b10cfe0f1917a85f7092c139429f867e48d42dd418185f60ea2064c0351c5d020614f8965093603244f38081137209ac47580cd12aa24c426d820704060d042868319062a24644c089a9015e05c40ef832903021ea44cc8141056d1436064829f010226e41a0896504d62554498826d140e006c10085070a2a080c0098a090b7a16b403e93b281030a7c4b2849b0192279c00d82010406004c2b1826f0c1223ac49880cd03d6143405480ed0f0202043fb8f0105820ce2286c613053e032410189650ac609bc49886090a1a006c1008205002602048034613853e032410189650ac609bc49886090c0a006c100801301024e2a2b1c29f0192281c426810101fe24c42b185bb83ce241a2b1c73b053e259424d80c913ce172428682010406081491d935b0fee401c44585628a1b0a7c4aa80c98a32141c28a850f269603244b2826b1362259406492350fee222c39e81ef124a03645c485c701fe0404137850d0bea273a286c5c70402080c1028561200e4d6c4e740c9819226c44b2826d0a1915ae7d582932035158e2b085f4819303242b1450d89360a7c20740c9a46a1fe43c181ef12ca080c10285d90c0a182413480c90ad616ec077850d124916ee00d80131196233c286808109a515ae101820512ca176413480c90e7a02a492d88da8a1b01b42864563853e259424d840e8a97482c18d4505819a4bfa14fc29f08021412289c1e705c6009a282c29f09820a7c9ea83ff0a0e143c2be8013004202fc28c85070a2a143c46d8911124a4d2c057854a89a7080410286da87c3146428385150a1e4d2a193c1eb27190bee25983ac853f259424d8203040a26f428984d304da176413480c9039a236c14f93eb0036004c17d8941124602cc30480810a950bee0f582fb123602cc94680ed126a1dec3c084b510521fdc496838d27a21bf41f042fba7d6006c00980810a32080428385150406143c10286050c12141214fc207040608144708949136a07ac05986c9064e4a343bd878113de1f943fb84b5241627944d184d702ee1af49e887a905f61cdc19c829f13da0b0415c89928a970804101852ba75a3b52269c51309a5145e066928c8a2709bc07f85150a0e16fc28781010afa2494286c2010a32141c28a82030a1e0814282d38b200e4d2a269c49b081512c617193dc8937037c2f18b88883b17240f7935a877f0494039816a87231cb42d686d6830309f40c0438f83ca01cc0b34181840e0804162900c81830604060437b83d2120427743598dbe1be436e4287850e)) (q (ReplayFast.packedGroup 6 0x490c1ae404b80960d7415d81210682082c40f918b04120c6c27f800d05f245e472c8ea31cee362c8bf91411c89012e1ae804b027e015a025c2f3072614840254393840e3b4409082071cc20d7415d834122fe462c104831b1c9a3a5435d8d9c80970d7402590dd04310bce26e84df1e550866090839305760d743fb848d0ac2138426f918b0f2e38cc3ff88012212445410c803f0416207c27f8503001a00448d384371cb50866114821905e637521c9c4e109be35244108d608523447c0fd8393072a106a025c60f06ba1fdc246804b1c66201444087e10c761b3c67c82ba8097183c15d835d0fee123408584170242012c26e84df09c60a441b79309099a395c37b8e91068203fc8bf8d87276a090c7214291869a0aec1ae87f7091a04841e583d307a20ef472b8d871d2239f4019808f0b0e05a471082a7041a092c60e8e4305fe0a4410543c9879602aa1aec8bf06b90e2627084e315f613fc44b435d840e0e246ff835d23ee0f240278e131bde35041ef8da3005e057ca0c8057082e1ed41148677235d0f261ae84e109c60e0c6f7435d9bfe0d741038e1310c637ec227843b08aa204441c842502160f2222acdff06ba37ec0908ddf0576231c4398dd687130e241e4d1f71b450e261ae84e31bf637fc1c48fa10792113c6f743c986ba37ec21e845487131c4c103871f0d52015c15d8e131bfe0d0433b820706ba37ec709844309ba325c8d48d18840f0aec43493530dea0e241e485350c8e015c9e4929f1bf637fc6f48441006e148c1b087ff1012447c3b988c71bde1f3c41f8d410f72081a29ac121253e377a1c4c6f5219a0aec09087e30c8e36ba0dfc0570f72105c26e84e10fc6081c30b81be86bb104c434883b11850aee0258de3027e0aec38f87130d56012c27081d903aa13740e481d1233a124440542bb8096378c15d835d00ad0aee02581211c9e14b431088c4824322a414b827b009607640ea81c903a21c7c09082bb1ce6378c434853b1cd20e2402b8813101610f429a8e1b268a4f9a29ac04b10d239a429a88cf1ccd14d629d934511a10e2602582971ce6378c1aec65b0a761bd426e84df231e131c33783af2466105c0258d4f0452039c097d18b1cc904864548109024209ec26e84df0db2015c1ae875b26a621a437a93c91bfe37ec21e88cf0712350441f802f00a6057c103876f0f1614d409743898f9e37ba1aed0dd11524a7c14b8d71005e0a5c090827b03fe138426f84e3231608249218e951b3a1f341a583b70416207c27f85010a0600340078011075a10dc1c48eb323923afc753808f0b0e0d7236cc13f024209ec36c48a984f6012c8fb8db50fc6123436cd3e30eb5123609f87e28097123409f804a8a7300348aa404b891a015c70280bd053214e49e4814723163a5471988090ee6437416088d7009635c229cc48d017a0a4c14c8e0500ae138426f85391cc220848c591c91d2a437436c8d708a73123405e82930a711b6614388a48a7314ec02b822709ba137c8c7866f0a721bd426383af082e441c8c5803d1cae039c6a445398c421132246c48d0a721b6402b822727911b6629c88131bfe14e443486d9091a21342718227044a015c6fd8d41089e3e846f746d9891a0b1416e82c103aa138438f86d904220af455f46d98a7218b424682d705ba137427084df09c61bd45858b0915f22b3c58786b70e5e1b6445988a910be45645778e6b143209ac551484d9bf6113c1ef448d891a14e68fb88d2891b12349e4881305821c7c0ea85390576188437a88dc8a7312349e4886909c2138c8668dd723ca46f429c8dc91b8a36f469d844f02ca2a1229cc48d2792375c8de82c110d213846ff8dfb07be21342278a84891b0b0438f81d504220af4246853911a61bd46d182931bbe188446ec7130e3e19242bd86b08a73234c37a886909ba137c8c7869b09961f8c0c281ab052635ec6fd8ddf00661884326914b051614e470682ff1bd2376c220836b84860daa469ce130532368a246c2c10e3e075410882bd0e26433446e86ab26364334469883b1bf6384c6ef8de902264aec21f863105f20bfc2468d7b1bb6450470648dda37e0b0438f90cd0e2637fc35684dd09c2467246dc29723d1012e115802f00f6150402548d79ce6374c0ae8d7091ab235401b80311a7523566dc802f1aa9234627084e311a1234e14a8e1291a315441c448cf889e231c9a68d42919b0b1c62f48cb91960b7416b8ac8919729fc16c8b9290a707640ea81c903a2214a464c31904f1231e22787ae9187137c270875b104237ea45cc44f19a11ff626e84e10ff9218e307861110c637ea433c5870b1237d457f8dda90c748b46ef4861a27600dc5884853901635940ae8dc88d3b1374270919d0d3a21346da81651a7521360af81611a9d20fe1148d4090630a1c6e848158d5a4672409c69b237d1ff635384908fef45cc2988e048097014c02547dba2d22bb42408cec8f9b397c14b8ed08eb7368c3ad8e128f73014c02a804a8f6b148470947979d0248b472b4795851e0afa363c36906ce00348b541ad8bc6138c19a81ac8cd346ec6d545158a2a053423446478a5a1a74323462f815e4b322edc6650d59171612190588037006c49243118286051418841918f3606422bfc4f11dbd15ee296864c8ae730dc61c8473186901a654c8a9b153a11dc5fd406580d2) (ReplayFast.packedGroup 6 0x31f41a78cac8d431bbc35040a18142441240ac44b10c1204e39a872b1a59202e1968adc900f16b496f47fd8e3a1c4435646078c0e02723fbc6f30a661fb61ef85bc8f9b16743e647e38d96472a30bc0170c2d1f860ea82b1856207623e7d14d0d651f36183823a8b672c9c2d98b0288371d2c20d47b9807e0e1a3dac06704350d760fd835c8d4b1b9c35247afa05a403414b8f9c8f2f0c5440f820b001e4a5a3cac73f05f115ce40f820b001a15ca3c5ca0f059a28b23c4c47127011dd60fd82208edf0abc0ec4515a12e14523b5cc2b119a2b42010c82d0cd600823adcfa7179e414a3abc4970e4f4fb4247472383d21d5a04cc04301311c7e00a85068e2715b477781611e6917be97385ee8ddf30bc76981611dbd1b661c486bb823246d2352c6ef03b11a866178ed88d3b3dbc33b8f708cb73f3c7ec46479e7e3d1c1d88f408c7b07a4926463b840a0e12312c59b03b1188e399873519bd186e346869903b1185e00f81548c0f0c140ea412f825e321a2f0c6930d4a07622c7c9d50a0244f22c3d1f3092915d605a80b3144915ce27f82208adb05940ae8fe48107020c26445658e2e1c343554563857642f426344f38a8e148c279454f8a9e158c508812b1419158e09381291441153e50b8a41024a289a29ac7d90516052c29a453d8eea30f229ac39b057a153c2bc451da7f6121a285c847090d09fe13f828c895b12b436f41838d86060a271c31b05760c92270cf55207a090c80242558b96095226fc1f104cd137623084a3094a076401f8d8080cf019c03181d4899b14f4886407b80aa08ac0ae802f00f50c2e18581d4891b14a48f84455852e3aea213c44b10aa46346e04197832e0752025c3350666012c0eb44258906497220dc6672031106620c8be717b616ac5f54419a39a32bc2d88ce6882f14cc3798601284215d499381db18d901960328415882a05940af8f9c882b3be40b08ee480cb43d477f403f807e0192102c03f04090d2601f834886a700fc1a943df807e163a140c03f05010f5e01f86a0813b00fc04e4095807e02521e2c03f0bc10eb601f8b78872b00fc9c24393807e351a1c4c03f0c450d9601f861a86bb00fc69442f9807e4fba09ec03f02790a8e01f82a285e700fc30342bb807e1592148c03f083109fe01f862484cf00fc9694119807e046210cc03f2501081e01f826683f700fc8dc41db807e44b2087c03f021d076601f872683ab00fc0ed41d183c24f842b14147807e188c7d1412d8fda04b45da847b176504b62408bb681271bdc0494123807e01941c2410b8e92122ca0140b998720d3c612403fa43600fa049c3d10b81023e10993ca80af142c281857c8097319c1098c0a807f012c01f8da3219a012c45f8dff00ae0b0438984dd09c21c7c40a403f8096350401788bf1bfe015c0b282c1007e13840968dfb087a09fc3c4876b0016213457e405783a246fc025810b03a207546f487fd00ae0e246f780931af6350405c83d71c1a147c4338af51bea023c1a6802d08e219bc34f8e1310c60d040ec8147107e05a409191b083b30d3420b803f09ba18f4449886513ee0d3c4db41d58126012c6bd8d4103a2042c01f81d50cde1a9c34f80b91c26218c2258f2483ab46fc0e8c1d1009637fa0e8c03f09ba13842b941c9a74606fe239848115bd04be641847b159104b638984dd09c21c7c43488148217012c6f140bd8a52236a025c7f709ba1384247804b017a00fc38984dd09c21c7c356919d1d8e37244298aad0896462c74240bd821602f402b804b03b207540e481d1025e202c09691fb0d3904be05e881300ad042e05e80571026042c434804b1d6e04bc8fd8852825f00fc27084df155a2ac420a8aae8217042c0b2812d807e13742708aad156611cc557410ba3f621a46b080bd00ae00fc34e8d3b087a2ab205ec04b0ac202f470281bf025e012c2b08e05017a06fc0fd88690216462c740410b8ac202f4085815d0cb608a43dc802f007e137426f807b0ede1e2c1e2812c83f7012c2b080bd1c0a06fc8c58d54837f196c43484dd09c206fc24781fa837f148c01b84170ac2137427087b9045206fc10384910cde468c43a8771100e01ec452815d088239a2103c1d903aa07240e8880b1d6e0a1c9ae41fb806e00fc6a78d611aca0d9443b827e809722fc09f804b024319bc88c404b807e1c4c38f8c3d253e1aa201fc03f05760d7410387130e3e0d0409f86a905ed00fe1ae924306ba082c01f835d09fe365c8bc403f86ba43741ae83950a62015c20b85030a3a13fc1c982f305f2012c0d582bb0fee1234103812109c2137c40f800d002210dc10c803f234e455473087cd1afe092c12d860f183a38ea01fc35d0a62015c28184df09c2207c00884370432138c280800f075a1fdc46a803f03f6106c114835d0a6200fc3fb848d0216138c26f8501103e003c1d6851d040e0a441ef441b85e60d743fb848d040e35c46ac8d6d1aaa35743078587128d0f7e1ae82bb103e00441a0853100ae105c281851d0e4607640ea871f0ade15b433785e705de09d43ca82bf05fe09a2148c87110ea447c419880706c239dc74a8e7d0f5e0a44213421984323a621cac20b06b90bce1a5834d1ced012e179804b05f30be41c9d18b06b90be61ae87f7040e048427084df05f2398441091c885f30d743fb848d0242110c225879685e7))))) (q (q (q (ReplayFast.packedGroup 6 0xaa418081d4921b40dc819843b206121de0d1819d03a91c8614793470725045e08b88768b7f16fc2e047158e421c54358490b8e92398a484c2f705da1d24483c6670d5124164808a808dc32dfc1708a7e8cb72da45f4856917cd191e323865b076a0edc7e445bd8a660f7c37085bc895b165c1d2434d895a2152145cbc5151e0b8c5b0411ba712188408d8117069a0a2a481cc3d16fe15a461d48fd8b2e0eaa16bc2dd05ae2a4a060c0c1067523ee5b98fef14f123e639f86aa8e8b2b7461a8125169509c63a282708c4b4d1c1b245978b2e189247bc97b15b923d6092816a91e7165c2cd85e091e32274441861291df451c53c476b8ed6232c44b8c2491db1e5417648eb85f21dd23edc7db195923a63c9838e91cf0be417648e585ba2b72470c4ff26d911f65f08a9508fa2fa246ec70324e9236e3a492d6905b0ba41688c6e884b109441648d78a1214042be447395ba11cc56f4425884a2f2c1688a9291ab1c5c38686a881cb2fc454b8bd701ca2fba165c2cb171d234e2e593968dd32e6c6588569195d0ff61fe93ba8b7f14cc37483df0b7d234627f9406919f00448e0459f8e62141200ec1e90039114e1db8452828b07740a24427806e109a1b5c03506d502962cf80a48ecb18a43b248138e66204a1e1c4a1078614041d5801f119b140c21a48c785fe140c280937f047d07ee10881fa918b156c0ec424d8e5a093243fc73325dd114e2c4887e828b051422945c38e6a170a3dbc73324450606114911c814b02940c042cb8f6e0b2a461c171258522a64548ad118560b745cb48bf85ae0b7456b48a991520b6416b8a8691532acc1718b84912f0b8c5544893802e45523b5c8cb16fd0b367c890f885871dac1668ab305862b02166c2cd05b2306243bc11b03a90b2e56582cb1579012e308804a90e73c5c1db8f1e885b0a24216828a90d34a540b7486783d22b2a335c0d70cd5218e4318edd07623b8a431c3b707663cb2109cc0f042631a2430d3071909215608c8280907f1cbc90692ea89db1cbc47384ec90774b6454f8fcd17b1008601081d88ecb0c0c145472781460e9a385c06722a9137e19284df063919ae35c870a8c97128c263442585c60b2c548440597be4d545f2435786e24982184c3650c950b9616b82e5187909c636181d884df077421241799dfe0d5c827402b8c12182c08185fd01ea0404202866b04e209bc0158b6902f220fc23f864482f32154184866705f21aac372861d064a0c7485e817886131c9c3b28f0110761ed410e85650dca0c248c4817d06411c9e94f872690ab1abc2e6919b253e199c41d454b8a960c92426c1d71bc2089469e40878c42021a41fc83f17b20b8c54f483f85ca0ba4549482d96ce29e41668b628fc32f548ec8be48ddf084410e81fb83ae07ea0bcc333091e054c0ea817910960a040d091bb25c119ae202802b04e219a616093b48c8b2f941a78bd48c7b129c26346178cd20682269c1e709a5167683182291e2d158e53f8ba9171a2dfc5d18b9f02864cc22afc72f241d14ee85e84ca8a730d94322402b8c0a00aa1fec91307fa0b5c16f8ad487fb0ff461e44038cd6157a1fec2e905ca2a9a1a6c33103a90b3e105881f09fe14e211dc4ff23dd05a62ce823a81ab42e47b582432111023e9db86db044a1ec49d9404b869a05a2015c0ff011e1824015804b0cce1d1c2028403020203d413885fd02060be4167820b0a761aa4355847105821bbc35a86e701aa2b24643863d191903561a780d522de49d4671430f9872476461242cf8e8e0be436d8333059e11c442a92910b0e4edc15681d50612067418d42cf8cce1ac435482c10dca3b8418e832525220ab4133408f809600ac3a3826f0bfa1f3417c404b81fe09c430b8471061e082c40f826f07fa100c00785010752462c0158747080a0b3c16086930dde17f42b18855063a0c6c35284bd0096476463f8c0518b232141c6808e859f11c48d982ce8c2f0c3c105853b0c1200ac357827105d9035606a88ab0b62338a187c30f0202182413886db0c2e0bb49db46178b0e2dfc5c982c317190c3e0158747080a0ff411681010c1209bc13881030c2e0bb4187461797262e8c5ce8ff516f9161e1158385a0aa3d6c1219008856308e430b809c8057101420183fd01fe09bc13882b1231600ac105881f09fe1404006800f070a45541d487e105ee161a3f0c78906e64eac37742cf9eda1bba015c2cf04e203fc202802b092e2a9471482efa116432c1218f6e859f0ac4137929c8563040c30585fd04e2182407a810104de03fc202840307fa0b3c15882ef092e3d62177c78923ea01ac94842b185de0ac419987cd060a1f82185c1a100d636aa158c333047602742ce82b085df0bbc41f830b092a4674813882110590c2e199830a905b409c8ff806514f629f416d8a8a9043413c1158efe85df044419982ef10420c2e0a9830b2299208624a919d06e64eac81342ef82220ccc410823b047202743c48509002e054c8aa84951e020dcc41642cf84e20b3c177884c90ab2e4c8ec8ba290a72eac8ec8b94909b03fc55293b6859f040c30582710c120404137840505de0c3c16782ef23ea125c813430f9e021d9441d9341061e1ed241fc23b160a08e206ac0d5195920ee780876503f60872416ca8117562ebc0728b94904308ec11c850926b1055633281548ddf) (q (ReplayFast.packedGroup 6 0x130425984bf04ee0f041aa86a11172202c130826310a90f0631b809e86ab09f450e867b0bde19f4121909284fb09f40b0816504863b9a169caf305a62af2143c5a3231601d41c08355050e09cc125825b07fa249a143c3550b46462c03a83810f2e213494e824b04b6249c492828686ab168c8c58381010e18344a483c104f20d541fd811112550f064a8808700ea168c8c5929f240218341c0894906861d443cb929d04d6097412f825b04960cd4205847523e61ecc4aa83c10f7612840d647b388321eca4aad1f30782215423084a303b125268c5808707f20444426827304b624ae23a91f3154a2522426c26d253918362d19201253e462c19a808708020ffc13c827706861d443cb825f04ba12cc42a880b065a4ac413e85ad1999168e03a83810b46031c4a88f588b47213481383fd070201d44268087204e24844ae860d12aa257c1b985a3008a034c7c784b704d624aa4afc921150247dc032495592420fe408889550c1b24848ff92a90c19257620083ff04ee092c12d84bf07960a1e1438959974a16b45d4460d80ca1834545495586e62e6a426c84d12a32e7c53f8483174d168e2d785a2909b01d4780884d08e91fbe5d487ef17411c2e0fd870a8f673dcc85c90cf20d21ecc78f494f88c61aea15ec06b0579253608b828c92933db49cc49479e02096c06349458b5a4882306c60d204d250e37a84d092830d143e681d8927f1ff42969348846f08dc134493d8bc61eec06f93d2926f196c864459da16e113c2ce8873076e24d61149068869b0d340ea49318b0e3ef422490ba870306ac23d42bda3e60e046c98559057924ae05a80b3143d1ece10b8a710f6602cc77b492984f24bc418c8436850f43dc79a90df1f1e41f42918287016629c2143c2871129249e78d90c925e642d463a9064924b4e8449389251e1123be2f188ee8adb15b41778a7f15ce08ac2f78f8d04864242493c227044a3cca492c22b044a41ea2b6cc2f0ada05741218fb492473cd476f82431e1d2486410902691df037c134444f889e22e676b822b044a3d8a416c82d15b9213612d8b7b0e29031e06393b687830cb4416880a81870f04061471584b63ab220fd07f083e3c9a389cb1705a62b0a091c3f70206048a34ac531056d17167af85c52015190601880371dd1161e22284471f8d142e572856915cd11ee07f8da488e73f147d982431e79113e7b88ed904523d8221bc3d52619043e57285ad15d103ee64a8c9081e703cc07d810e872309e41c88272882f16b4671440588922c021c8c0f504d10bce40286770a150b1607f903a84fb1c4c60041bf956e090c600415b84be4dca063c5870db5021e0438b69010e2f1c0638087152a0b7448940c7880a021e04386e1125e021e063876b0e9604b42da8667010e1ab2096c8ef1242249a043c15b018e1dac197862d025a24945bf8a7f17460b1c0f48b8d037e021c3718930837f0cbc1c8412d8c5a056c09f80c70ed60cbc49b812d00362aa44778c39010e07a435a86e3256e30fa0adc0c70ed61d2c0ad886b0ffa1ab417c8665124623ba0adc92b125204b60638417003618b43b5832f058a0b7455d8ae3142a0bcc0f680870d6a1b8c574872f2609031e4898929018e04b4571815b0e961ab4332847282b74ea4571412d818e1abc09f91f70829031e94f80c71e0247dc096862d00ca09f4572874b0e7e2b24574916f271a49c472e40c7a53e031c0df412d8b9a1994328919b0c821d1c17c802b025a3c0448f8211025e3be413e86dd067201cc0ad87f5250e292213ecaa90e2a466c32086b106ca0be447581fb0cca2aec10e8ab900322b7c12d90212712113c806902504fa10dc3f18ac6837f4a7c81386890d2a14b402b857d0aa224f44268935054611ec5718ae50b5a2ba43618add255606fa23dc5512042105449f928f08f622e4812493f8aa214b4a0e93110c9a12f409c447b890211ec661493da53e24a4813493b8cca173219ac32f066a09ca48fc7471e02466c2da826d0ddd031e00d80c68c3b2f1c29ac2dd15290bce296929f109a4d2402b857d126a2b940ed85530b5a0ae457486c50a69031e179861d018e15ea179c689109a0bca20bd29f109a00ac3b5874b127214b43449349082e076448f8bc692733c048cd8932882f1dac135874b00564a7c426852d0d124d242be841703b2154c3e680ff011d24de77f822b044a413c7fb852d056d24d6426852d0d2a1a249a4857d03b2154c2de93b292671d2c2da826b0ddd24c64988ba8810f14b40ed8087029d24c635a92b6872314b42b0862d2692015c2be8ba503b6154c35a82b9072214d43628ba8872316b41c891810be1247e296802b0afa154c02b891f05720c0c29a492f9c52244a236cb7b043646ec10e815108d9244e29f820b204d1b8648986e0925b172c3d04913922624b455448fb91f6244c54f82df151d24b648982df15cd1b863708ba685af1d2c16b492b98722aa42408c34925329fc5d18481173d249e53f82c71719248e096892185ba0b1455d42d185161d2c17c82d1123f247c16e82c51521247e53c82c716c50b465478b6105a22f0a477cc1715520b445bf42d78e8e09e2147c117051d0a2e14582d711dd24765d88bac84eb4e3419e82d51a5509ce139802b04e9246e64585691911246666388ab19012456183831c922304ac0948a6e921f) (ReplayFast.packedGroup 6 0x310a173c2e718790f7e9b394130d2e1a2c1ef437f8bbe0dfa1cdc4e50805064e304819284e31d241cd4237865e09c206ec0dd046d158e0968562842b0a5c10a40a78396074c053415b82b607623b1d14d09211d460588a34861b111482640df8bc6037c186443f9e423c5c21f8f1885cf2cb41738a688e3f1cec19e84b10fea06ec474469d95721eec34e434d8eca4dd41ae433188b611641a6428986620a22389c0611b011ade9988ac88abf1c0c2af442f885e0cb2329c7330be50b4627a87ec81e743fc07982d08277072c18082be80fb194c09d807d02260afa186c30d0dbe075234ed1bb04364ef403183f08807204c39787391a610dfe1bf84028d13412421f90528cf742ac1d98f68833f122c17b419b833e066c0ea40a7814e0092186c1d5061a0a3a320c389236d16762ce938c8c6f2b745cf807314a9174e38785d28c5f15a42f8460d83d22c4a2f7c56910fd174e38b871d004116de782905704523ff22d1c0b101d5167644885f08b0f23bc55c87ba83af3b541158f5a83070ecc1db90ec803321f42db4017843a07ec362821103ae087410d87b503f6005c00c81828aeb2f7c6408ca714aa333428b8cb48a7f07b4317446d84e617f413440898112467a1cdc66520e50ae62788064811315d4044414b80ca13c415c8609010e1d1c0a542b9825a1824043874708da052e15c839b0cce052c35587d9060617f417c447d8ae20aea236c46d253e11f2236c6050c12021c032853f0ae20cd4236857b8dca0d4a29fc57b0c123c04177939d04da14fc7b680d3276e2dbc5b18a7916c22dd40a1933116d914fe1d7802b018a0c4c29f8b688af7021c33786091e0240a480f8ef901ce15247f845718036174c2ea871e8adb21dc268453f97522e8c1908b9088fb1824043846d8e8e3efa212c78b145d107e0f692b287c30edc1f0441590e63b621f0c0350ec5021e24b808686cb0f8420a836515a1105617082d9193d0b7e480890515560b7c57943e1987a30ac1738ab286cb0b6c58a43218b621ae441f42fb9c7e4312177c47100c902de00b80b685a3315487f41c99e3e41a411490ce837f0e24217411d86ca47e2052c1c911ed019613e811d014a019499b86ae80cb01945b4811d23160294032930f124104760df80a500ca021c168827906420bbc3a4890b0d6203fc21286510cca2f6c20f90b716d22f9c54a8bd5179a08a408e82fb12a50c86200808685a306fc052806507020c84168826b082a1abc8cd8933253e1bd41f0441580ca2da403288fb037e0294032893708fa11b42ce8bda85a302940df83210702019413b820f0816107c2f182ef23360b42177c0a5037e0bba190c0870ea201942008bdf041e0bbc35786b1253e19941908f1b10422da2190ca9508ee2f82177c065261e23ec49b41bf810e02940158065041e0bbc0df890b0b9a10943328f1b152a2f8423b8bde837f019401581be85df01940158087014a083c1c083ff083e0bbc357929f123e2da2177c06511f50296052931507960296043807500ca0c84177860911ae09e449f83fb01fe02941458f6d17b502963a48335014a0ea41d28391002e129c47542ef86420bba1f0cb6908324eca1e0cb7107c22dd2190c06500ea0c84304893f078221ac16843e18b562daa190c08700ea182420a856d00ae235c1a1806507c20cd424c93010cca04d435d8320893318241e0c6f507810c861908bde883f3b644398bda882b021c30480650ac212fc1f984b307824c04328866717d62f8c5f38bdd179a135c35b872d0b920cac8934321893214fa0dfc20f10764c3c78d40a18de21702032c27d037e02843579337037e0284357929f01420e041908273128e47dc032432186420e048fb8065014206fc4a3893904ed0c861c081bf010e028448583ff07f20c8413991b3128e4edc8588b9a864300ac48f91f714fe2e6c51880b30d410b4e37a8324814314bc19a8087037e0b4c139824b010218241c08279127e235c02b8571080203d41909301026a14c404381bf2602199c8d98335010e06fc980827903f2409c9db80a1022207547b6894f23ee0cb420a8aea864314b40ed86f50afa154c1348307231212dc19042ef810e1824200827885a704fc043860906860cd40df82d3083e0bbc2b6c0f504ee037ca0f441f837e182449f8381066a1a2429681db23ee15f42a98551083e023c032c06514fd107e1838941234a09ac3dd941e85a7021c3048057037e12fc25983c12602199421782d28783015c2bd435586aa02d40598a2686ab2d5c0578a6085df4c0433286610d760b4e8fb806510150a1e015903a837f06fc13ec605012506fe1c08287037e09f41fe82ee84fb06fc139824b050e168c900929f231601d41c083fd013e03542c386411b82332c56e87ff25ce1a748368ab6837f0a1c2d19201253e01d41c081bf05de15b449141bf92a211d41c085a323164a7c9008287037e0f0403a85ef06aa09ac2368b7b089e20b413e871305a616bc20f435588ea0e042d1918b253e480414381bf0782021c3a8834300ea0cd413b840b06aa037c2f186a110160e240d68119251213743dd45efa31648040df802b04da0d5423688b886ab021c900918b04fa0d5440584b7103e082c00888cc837f03542c38add037e1a821e0c0870ea20d0c14385a324024a7c8c5807507020cd420083ff12a2))) (q (q (ReplayFast.packedGroup 6 0x39b20dec1bd25a903f607e8bc684a71ccc3968ce8844b07740ef81e11425062e176806481d303a40158bdb24860892074c0e918e6062c2e08bdb14a20d04300826d180e1654065822f17362f6c2d092432012091480087bf044e456412940e99736062c2e08bdb14a216841899243168e031404481df11d21f141a0860104da1e0c7a88f5b180e08ac074418b94a21bcc18c8315168e03140448c7302e2077c6188bdb0b42490c47487c51ebe1e7c1a0818b05323d42112c5c118620c5456c8b9b05ba31cc1a0826b180e16543c8418180561d2c3fb86aa82eb11c4931411982321cd439b8c868233338439e8c8a81fb28ec0578b2e803337ac2508511224210d407e811880173eb410481811f62235c7e880191fce437477881750b1e3fac2938f49076e0d7c3ff880922121dcc0058fc7027e1ecc7658fe883030d747db90dd00320194104858f1fd6162446b8fd102ea149c7a483b70486023456283d90d9e061467c417591ae3f44018846c8033235c7e8858f1fd600641d783b7058a3d22073c3e50eb9026e02180ff013500667d6801901ce0d747d840e791ae3f442c78feb08e2486c77880e71fd204fc7d640199f5a486c778847111ae3f442c78feb1f6e00647d880e71fd214c48a1822502ea3d22073c0530062149c6e882290a921ffc1bc8f9510f6039c88485eb03ca1a0470c4019a4363bc446b8fd103023eb434a8fe91ba21ffc891821100323f4c104806b07ba3d2200cc8d71fa2163c7f58527112a200c8ae87ff223e446c2c4834b0a8e04c470a8675041219647a48019048608c48d085eb0cd616e215bc3e51d8508960c082b703263ec41128fc68b1f060404943dd91ae3f441ee83e51fb60ecc9a8446d9de243747d6418183023edc2c7846d1e91163e3028feb08123bc446b8fd10bce114a236c2091f5906067d688d71fa2102477886091fd218147f58527006211b42f3835d1f6206041bc824b076e163c7a4492b87760dba46bd18b1f5911b623684091de208a47d68fb10c0a3fac2048ef10bce462c1ae8fd11f6e114c1048f48807300e49e6446d8c123fa200cc5891e9224ac121801886ff175c1484363876a3f5a061c37f0041026e04d80c2832f05c40c5413388da09e203fc2292256386202ec037026646341b1405b919e01fc24b90ff00ba016c0fa8196913f33a467285ad17d1043e015810f152920c60fc88d68aeb0fe42ba46079dda479a2f2c25f0bc9073e0e581cf0c0d1f660ee81e115251bde1d7836e860f199c5c0830705fe053a36ac41b0cce0eb477687d917fd19ee37a88f88ba719bc03a45938e3a1c5c387800d00220552157c7170e1e07ec15745418ba6119a29bd18b02951236225848c8a3700e428d42698cce23e2004c009203905762a98601274d002600482091ed1002609f85372316429c004909b215a148c86e8f150456480436a8dd11f7620240ae877310f6150402790a92812157455c91bb01e2453413445378152462c85383af076e19ec85785370b26227a36ac0092136462c853806d20c2052c41883b7012642ba28fc531278d0f6e36a83db0dee00ac2e0420d841a052a004d243001204fc8564009a15e08247b4800921ba3c5428f918b214e1ecc44a824b0ffe446c8848231042e421c1ae9060885b42fc970842c925700dc01a8f48924f23f400f8280864f48dc1934925a3e646ec9334923a436052a48fc5cb1c1d247636e833c885f4aac21746bb8d7607523a8c75117d924360ef80af242d24162e485cb18252406080806491ff0d0403248fb8b9622b43298d2e91ef3f047f38fe30d5e4d7a474c0af0491055617c815491af128c42a440980560212203c409080d233637a86ae837b21740dd922e82b34b5474e81bb036a06f40ac415ba58a056a08ec1db0239219e4338c8f03ce2bc2433c1ef10cd1afe35f9284918b430407548b9810a0192448c119253521ce52e80af16a91d76278875d081300ac2044285852e0a121aec25b2539071e3dd83f1039a071c0e98e1d06b90dfe1bf8202855f0abc10e40fb81f616c4439487f9976035c60543c1923a0f02132c2af04c921f66c191d090e716bc651486b89e20cb235dc45b0d75218e1b9851502be191a2b7d0390add1c0618c82728d1330fc61d85ab18610c361868689121916de380867e815b02b47d482291f2e16da186c30d1219213620c938a905b0cb448c451590c61452410ccdd0ad2336a36fc3e7095f028c25786de8f8f2c7c5aa856916a50e9e47f914c86b32c7c5ce8ba517262da41d38b9a848f0d643e382468dc71bac37186de90274b749a4480b81460ea22c0c69b0b0112be25783aa8fdf329c5ef85af19911fb62d792588edf098c3b7478b822e1e2a132c26503b114866f2852121ca149487145218a3e1484873478b929a4d1c13f475f8f162e8a14ecb7d163e2e945d1829d16d11c9e25487268307060c1da90d484d31acc13488ef26f51c36294875e8b7b1c5c38685bc8f670d04139478b99c215a466f404b8212012a14ec5cb053915565ce8ba5163e1fbc5cd43a783c215521d2c5e924c90cce5dc8bab0b562eea06ec333095a0e9c1d282af01b91a5e25583a68a2b3c9c79183b51db50a266d5851484ff0a2413f45df8c0a367a155c7e3055642f21e2cb3f14d5005600a81350789139610e93bd23122312201cc271156) (ReplayFast.packedGroup 6 0x3fc135809d09e21d74247875707960ef40ca813f009a029a074c07106820404032874b02aa09ac015832f0c4a193471192dd06a603a419186cd09761d72074c34100560404032858100e24a7c07a815501ae09ac776821d1e020cbc3a586250c9a4b7434583bf03ee1e2c18987e30ac610042aa40d78e9609ac0fb802b065e199c1d680e90c4a160406b86d50c9a3bb496e8bff06060be2074c74b065e106c33387ab10260764181872081af1d2c95c814e80e3043c038840102aa09ac015822f01d2196c37483570b5e1724370816916fa29fc5d380d70e66194c3e48889111e1e4c4179261062209bc5cf41698dc2055408780e906ae01c4200802b0dd2196c117826b0ad2142c60781dd187a049491487c30f8a1efc3c9879f22b2063c73581b50452059a074c10f00e203fc080840100ea055413581690dc203a20b4c169194a2f6c5cd8c0719621edc12a888482d3060c2d7838b17d22f745b48bc10d7e1eda074c22f021e03fc07a8071080201d40aa826b03ee0cbc2f88889111e22143ef889d105e4564074816917d22f7454a8b6917821ccc34288bb1c4e49847358be1179a2f8c1b8821102a64b8421581a103aa481421640e981d20962117c071080201d4015822f0dd22d1c07484c30dc20a3a117c10f00e20554135822f09862d245928b5516522c7c2d7862f111e20bc71384b5169d08be038840100ea00ac2e08419045e2d543e38a6d163e0ba412c422f821e094c0158071080210642e0807502aa09ac370825906ae17242f9888f105e08bc607856916f908be71384b7045d0d5e65f8569173908be4108ba0821f03fc038840100ea00ac6578ba515ca3394174810f045e2d4c26185c1051f106412cc341219d08be0158be702d302d41a08f70821f09ac08080ff00e21004087802b02aa32f406b85cf15ca2f9c5d28caf02d208a412c93cb0f960e343e08cdb096e2d4c81a84b519cd05a66728ba505d22f9c657816916a6130c2e0841904270d0478f4169816a4ac42bf410f80563032038c15504d6084c0b4810f00e2303c65f8ce115ce241406b873903d217cc8a7892d111e0f1c634410f973a29fc8fa860d174501c6015862302d2084c13581550c5e222444788850fbe22744179159021e15a465d8ae318160ba434288bb24c23344633837100e1043e10981690c5e223c42f802b0c4609ac0878155051e454c8e7831914d905a61358169021e05540158ae5197a337c6068ce522a6215c8ac903f045e0c5463c421384d605a403a815501fe04040158213174a2b9465e8cdf181a33948a9885704ab4564288416988fe05a2109c10f02aa01d407f810104d6095439c8417181e32fc5d38ae7120a035c10982590fa2217c1bd8cca84272b9c0f48c0f0422084c236903f0fa2217c41783572541105e20b8b9d16fa29fc8a9885722b240fc11783151721105e2b4841718122b6c2e581e9090a383a20bc7390f6e222444788850fbe217c417915922a62a8445d926115760dc43c491ec84ab0554135802b19761d7c5d18ce115c6302c3db82e90c46222444287df113a456445d86851cd6319c6688211068247ca087c02b04aa043c5f283dd882e337a087c02b04aa227c087807502aa03fc080826b22a6121442b885d02d24564445895907ba32f460685119cd640fc108846d84860d0422743dd8b5a1edc660425582aa09ac015825519ca3384573890503d2488212ac15504d600ac311825523ea11fc1478cbb19be302c43f88fb229e223c63383c7905e0d5e1ab8788851f00ac311848515422b6c572850b01ae1b048a783710f122aea12ac155005609545d48cc119ce338c48b8ae884ab09ac12a83c70dc20a3c14e8889111e221c44e885f1106184c8a98aa8851f00ac5d28ae5051e454a1e3c26b04aa00ac3af8ba315c6337c60588fb05d2222444e93830d050a7631788ad16f90a3e42d88590bde22744418ce70c2630ea0b4c02b17ca2a545f38bc10cb607a448f415582aa0fdc1fd810104d600ac1a088ff08e20a3c380829d02d2490c46893a70de63c0410e8269092d05a61fd83f702aa040447f8471051e05a424b428f84d600ac20c8255051e2b8c5508ae50b960f1a147c28f19ce337c19092eb18f22164189879b16a649fc61d428f851e302c67188ad0bee223c63b879f06262d4493f8c38851f07a42b387a10abe304212ac02b17ca2a545f388d3178105a608088ff068a0d040aa83fb04d600ac3808315053a09540b48be517a22a545e38be7164a05c409287390ed9095609f929f0ead05a61358315068207dc04e834501ea03fc080802b065e4edc063812d00ae0a3c0a7415587ee30c408088ff08e2055413583fb07ee2f6c0158cad15b232bc60381e905ba172c707892d2542106442d88570e020c543c99159168e31cc12a822911e905561fb8b9a829f053c37287aa829b04fc94f88f8813b1d2c1978169013a0c1c8ee82b1029a05440aa83be87871be42db41cf87a613c40d58942834f0f0c99440f3834e03ca0c1c1cf03060ec41da83811ef5073e0c183b5039e462c7ad418387023e142d081830dee410a1ecc4f50dd6134213ac4d104821a920e7c3af0ea907360e681ce81f316642f240e7877a039a078c0f90a35018e03180f08147028c34b407da1fa09d2009c01300f90efe197894086f30b741df435f8902)) (q (ReplayFast.packedGroup 6 0x66c2c68dbe87df0edc278854307de152426285468a931354656454789b6135c26a83bd07ee12e47548a6516be02bc88843ef89e20fba22dc4d709b2135467b8d250972347a1d6c4db09b249420cdc54109e2150c99a83ad08b6066c09c454389b6135c26a84071a1a12e468543ef89aa338a1d6c4f1092e13541f783ad0e7e338a2a0c04309e218e426a8c388a77136426a8cd08a730ed41db8e7a8a63030c298841323160f2c27884d50a220ed465645318086462c14183c9088637e228ece151d2d0f261e48dc2818709f40618e8f04fa462c705451b89b2135433b851d2671030e13e80430a5200d428d8ec5088a030c75785390a623a8229cc27d008611146e087ff223e137490d8d6a8a63136c1f28cb48a3709f401a80430a521634a008eaf1d7a135c26a84f109423362288cdf3034e37e2285c4d709aa128427883bd19f5129626d8cea83ef12940fb43ad845e0eb48e2845909460762277c4f1198d0bce2fc9318838f136426a82f281870ecc9fb88171c71008601080c3094e080c251855d038d13b68b8933885e70bcc6e044cd89161d242ed409b8e12135c0d981c10dfe135426184bd1a4e44d45324043808609f476740438086133475887611d26384404d8d9b076e0f9426d84d709aa32e465d8ca5096a0ffc6608cbd0b5a2f72266ce11099a3a4c293858d0412366a266d18b1c21010e75280431ade437470840439c22136c26c805506ee203c40d84ed1b36010c1cb809b1d61010e70884ed1b36010c2668e9289db136c26c805506ee447c3ff880f1036384401680cf1d6213944958e9289cb149c99644dd89b613649f9439787620e5a0e3d2e1038d10c6026876a874b2ba41718c8c84a717ac95791e10c221e6443285450749038612981bf07de102c2ec872501c210c2256c1eb279d0e0e01f838283df2e7c0158cc9085a12b40f784dd09c907be0f781e71601139621684ad198e4e343fc885f22f512b621684ad09bb0b8c56e44ad87f612b426e81e715b9137665a85c9005610043f793b0895b00ac664446d89861314203445fa402490c7e2445580ce0a92216c04d190110ae37281d8866b3cec1218f98844f41541138ffa829b0cd40a640f3866a03ca074c33501d109d619a827480330cd400c4419866a20c2061c33501850dfe19a837e80b70cd402d4417866a150208ec3350239056e19a815a869b0cd41a643df866a243a1ebc3351121071e19a81c684cb0cd413243c7866a1dba158c33505610f1619a83de81bf0cd406f43c3866a1392198c33506610eb619a864085a30cd4168439b866a15b20cdc33503350e5619a857a837f0cd40df4393866a1c2a091c33502450e3619a88fc822f0cd408b4389866a21da1bdc33511e50d5e19a85bc86ab0cd42cb4353866a12b21a4c33511d50cbe19a85be86570cd442a4021866a0082188c3350a710c2619a86a485fb0cd43dc42e9866a18ea152c3350ee90a8e19a861a853b0cd42f04291866a1ed2147c33509b9019e19a8066828f0cd40a3403f866a00fa102c33504090a0619a834884ef0cd41a9413d866a04f2137c3350501095619a83d6812b0cd404a4253866a0e52128c335072508be19a8388844b0cd469a4215866a0a8a108c3350521076e19a81da83b30cd40ec41d5866a07520ffc3350db107de19a86ba80c3018442841cd98e247e20e1c75f17522e945d381c3146207b48bd885d16d2222c4ac8c030e062e0c27641c38ebe29fc0f491f503862e9c5d28ba90736196c4ac84ef10ba222c135829c83872e4c8d4875e83430cd49a38388832b246c5c9401386820bdc19a834102aa1a44351815b001e004c176418f830a063c57589111555063e09281271881063624d8c5a830f1114223800a82d30cd41844155866a096c3e6827306860d140e6870a828709cc02682768053061416c812510d200a2087c3c30dad022e1aa8751164901fe2a4807e8107089451183c480a7014c01885230a9215ba028c4f1091e1d741f683eb01ce13c422b845f08ba014404188770e361bd42d340518dc619c2017c5250c2200bc0aa848d27361b4c36887ff101220043c7805080bb112c01b834b0c2204241db810f114e205402e86d30da21ffc40281dd030e1f544408455050a4c940a192790cae1fa43f587e70fbe070c43782a50116161410a40d1806e112c0aa409189420112028c427017a07743ea828502e21154308810903fe112c01b834b116e034417e858910ca01440b485430cb9014602880910ea5034632b832b028604240ff803706961fa43f587e70fbe22740e1886f1ad249a406885430bd2161412885d0830305c498592570c9e22cca118051038505a63d388a324d105563868dc0829f18cc512414d89420ef48758926821f149431f91eb114d03a615687b481af06d442c879b031902768ee83be80e3300c2d6872d242101360388341020201943a5832f009a02742bd80d70d1e1a9206bc065014f13c43ab409d84d60d0403881f7009a0c5404e874b0e0203d40aa810100ca035c00b80ff00560cbc38e8813029a06047808b69025a4eda026c34100e20554135802b01d201344098506809b0134053819d0645029e038874b068204040538064809b01c41a0810100ca1d2c02680a7862613c4120853a809b03d419781f703aa03a48fb807106820404032874b02aa) (ReplayFast.packedGroup 6 0xe740c28447087202846e1852d0c12128c08e939305d1061601180330766008401a80250c5a1c2438284db008e33ac67a824d07f233ca067c021017e12d425984f10066008c26d81b9019e3abc1db8ceb07f2497a067c02109e206e426d8cb5004202fc25a84b307f2170205fc02109e200cc011802509b6135c26c80bf019e06141d983b71d5e14cc3788d0f1a060c449b3866505a1061606784d719dd033e01084db09ae033a05fc02109e2008c01984d7017e06140dc83b3195506e68fb8033051236fa0c2c02109b6135c1f984c116b502fe010802509b6135c0c286f5099e0fcc65c4021850602fc01081cd09aa331c05f84b90e0a06e40d986ff09aa338c4f98c3885d347dc01980231b7e373c293858c8503128c23083d903b102fe0108943004900861cc8020814347dc0198dcb088e3b02010c02506a21bc4263802506a214cc174853b0142180c14085d70c020c4400d80210b2202fa188c6f10a6600ac30185d70c020c442ef893a86a313541418cad23ee00cc1ad802309aa0ecc1db8eaf1b9e1284a088cc685d3135c26a84db1a160ade25d84068513111c755428389ae135466c42758e4e15dc27b84f5007f00fc174422f8dca0a8a05fc6f104ee4b22019c02309b6135c26c84d50066333c6688cb707e60fec6548a57016212dc5a64033845e06ac0218db70046136c26b827509e213dc27a8e83050602fc019828907e612cc65c42899b6e2d1c0958c3085070fec65a8b49024e2b6a05fc4db09ae006c14180b116922d3c05f8b4a8507006c26d84d714b2295452980bf887a02fc1478e7e84eb08bc26a8043035650546db422f8356010c6db84d5045e331c26a8ae3025230e205fc02508e210f473f861f094214e47478533232202fc4a593da845f136c26b84f1096e3a0c65c8ae107f6057ca074201882e50746ec41cd89b613545a483f316a106ae012927323f6379a027c4db09b213741bb8d53009e21e201ed33909ba359a011c0230079051e210842309f600141b0410d8c32043421441138a460d82073c52324264fd2011c02500464cdc6c24023804600942208037088e363c6c880e71b2a1bd499040e78a46039c1d783d1077a36646c68433072d039e27880250c3e01446c49339101e206c0738d99072e363494d84a126c6007c26384590dd60e32073c4f10c3e1bc41e291910c9617e413b4023804a010c6c2803701ce34dc0a381131b1206ac6cc86f10046071c6ca40238a6617fc9c98022838f13b471941ab828e136c26b84d5196a331466383f9096a497a0a3c3d1077a36640238d8c8227361438984db09aa044c6cc80471b1a0adc1f285591a0a15dc27a81d8822700943788e86804717fc0e680230b22076a073c0431b0a00dc26c84d5022636240738d9102be12244238805193a22942938d791b2a36642ff851e81cf009407380511b1a0f440238d988227135408384ef1b21010e99b8025804a010c089918b1af1044e9998042820f136426a815f020e1372021c043035611ec02140c39a72373c6df84dd0762000a051c031006e34e204acd67228634fa025c0191d55010e01280431b0a47dc6b980370896012c6c881c71b2a025469b91131af1025622584d909aa39240af88448097009413e8d99006e010c22580471b1a13c402594011b1d012e26b84d50942344a023c397102e487a01ed1f71ae50096023802501860edc019c4db09aa329c66383f31969009601283cb0066009404a836f08261442019c025012a00cc1e5836f1be500ce0128095008e010c1dd87610066136498a92a301563ae428e8d5e80670dbc408883927fe1442012c095008e010c061852509ae136426a8e7b006639fc1a8860f27fe20f441a88390f7a20341de804b080e0f9473a83ad1c3e00940228a031a3e39049708589046213f4125936a804b025473d804b0086030c0198e7f077a101c1f28e7507ce0fa402393ff106a20346f384d909aa12a41d180a3097a34449708025038a09d42344025875a387c10084d900ce07549f380251d1200f470a8d52814713546788d1b0b622fd2025c0c3008e025473d83bd014612d402540a3808e135c662404b89b612dc65381131a122d642d580b11a0e00ac5314033812a39ec02384d709aa128468980951cf60ef40488e41011a030c2c484a121d644846f380470086149427a84f109ee08bc7418147238a36dc01980a307ca0fe473a851b1d120a2434a8e550096387a051c0a306a6118c0ea4095808e030c1da84d709aa02542528cef19e2044e25b83fb0115025602380c309b6135c04a84b3019f0fcc681409589b6135c26a8d051a260fd425c8d171a3616b45fa4047812a030c02180cf008e044c141811508ad044e02381130892066e6db918b1b41044e741918b1bf9011e222844b1b8e04540238dfc819f044c0678035088a3ad41db93fc82270f2c8ff80ab0792112475a40cf9d0610ec73f40958086030c29280a90a62150427885430336025473f860f088636dc06783ef106e39540898457808e379a1f7c4f10a86135c26a83bd07ce340467d84bd04e9033e06184f10a860ebc29c83e7035209d204ac4f1019e0ebc29c84a107d213240d18094819f13c426d845b0a16115c73d8e75019e444440c8243101a39046f383ad06ba387a0cdc5410086030c2928035076e4ff422583ef0a16)))) (q (q (q (ReplayFast.packedGroup 6 0x9ca01ec25f23b900060008252805f0004017403b8002060201cc00100b900de00087a88067000443640258dda10aa011c1db02d10086103839280330f1c17a40078aca0d22002c4951171000e1fa8b488003008c0008ded0046000c6fe8021004a0f4c0284003800e000c0218447006e008426c84d5000a057c2448847100a0d8429380191d9247f470140198086000c01b8447000a136426a815f0912211c40283610a4e00848a183db1c1500160038005012a0082003c0050006010c223803709b213540898007100a057c0b088471a9a048424340078006010c223803709b213544228112800b00140308020800b0004002921b1aad001600080030086111c01084d909aa057c2448ded108e201445291431d3d000e01080250006001c0d580038006010401080ff003238a40028d39006600046dd800309b6135c01c8cb909ee13d41474039800236ec01083e507f236fc4948dcf1182205c1cb40338e12136c0d981c10dfe136426a8cd1196e295c1fc83f319a632a42868be08033001400c8033007200046dd802509b6135c26a8cbb19b20fac01d82a2807300940008dbb0006008426d84d709b200e401e8ccf196e12dc1f98c55224900f600280190066009434c80011b76000c26d84d7007a32e427b828e807b001469c8019006600046dd802509ae0fac151803b281a296201dc4a3000500e601284db09ae13645708adf15b612dc1f583f3050100ce6e58d3909b213546d981650cfa2b7c571827115cd00660028d39003600046dd802509b6135c26a852d0aa200646d9816515c22b8c56d820307d60fe40ed803280334f8c0124005800236ec01c80208007000401080031b76026c01c80031b8610e426c84d5014600646e580050ba6121a00cc0031a72028c6e18439003200ec0b28db28077009426b84d9114a1ffc8848833084604340828dad27120a6c153803e806714b42a885788033136426a84390912001626b84d91086211c4198805007a1082001c1a50041000601280050066000475a80471b8647ec6fc4001804a187c01980430076465c00180470096000476240038082009430f91970006006401d80431b96148c02d40478032010c0018447020e071c6b34041822a18c40104019808e00140108019034a370a00cc01900770f4c0104019804a187c0218047007600648cb8001004201046e740478086000c01980050042011c75a8ec12672203c40d83d30096000404b8ec501e2391a023c0430006009422381c72626380a021c0430042009491f8de6800700841e980250006180429682f311a20d5c0ed91608007011c001809b0132013c6b5409b81fe008204cc4dd101e206c0108d7701363abc04b8e4b0132382a04dd29b0049011e0018005008d000e001804f820244fc8b180208033008400c8dbe800716842b08033000a0084001804f0762149c05084dd223e1ffc04d8eb5193a03cc6e1409b800a026c050c0211abe00646ad409b89ba447c3ff80330096327402dc02100320104061404b80960082027c0431bce450c0104003804202a438484db0366070437f84d5195a32941fc83fb195e29443c285f48003136c26c852707620e5c001912306ee1ffc0004047804203fc0548ebd07aa10dc302809b0b81008e012923f00410016010804f004600140198e82804700140108025004610f40cd8047021a34cc3ac8e54804700140108023106a20341d68047008636dc70f8107079e354a027d2030049011e41a880d000a00840128d33009d008e00284d709b24fd42118105004500fe70c8da680470084318819a800f480c6db400589b6135c26c8023087200fc2118421000a001a01fc4db09b220d441c880d100a0dd41bb84f90f45008e0108023088200cc0d28dc6806700840e78024804700cc3ff911f106613741d693f5004500ce26b84d90066051a01ec4fb06c100ce41a880d09ba0eb4019802380464ce41d68021004a00f401f869b1b52040402d8da6807f00846e580f71c6100f61d684dd1a8a00f46d48024806720d440683ad09ba00940e380230066359c6d48d44806700dc0e38835101a0eb40108033079e38c2019c3ad00420f3c0198e35008e226471283af284900ce012869b004217fc8ef83d50de62382011c0211ac60f3c7154021804600cc8fb802109e200fc06780a1017e371c22093f5038e20d441c8ec1101a20141d688a71c56057476240bf814200fc0678023006600d426d84d709b210e405f84230842001e00384fb111a0dda05fc033007e033c0508439004600d426d84d9106a20e440688050f1a0dd2050c03f019e0094050802109ee047427891f70066370c75a8447038e02fc75c403f8142008427b83bd09ea0f943938577007d033e01280a1004213dc08e84f123ee008c01980351b763a6c0678e97088e039c74f411d877a128489083d6819f00cc8fb8dbb088e009405fc52d09ae331401084f10142009426c84b5094227141008cc2814300848fb8033004613c405f80a11b8e3aac1d993f7103a20e40678eb508824fd2067c02300660ecc9fb91230ffe008427884b3096a13d4251811d1d821824067411d804213c48fb8dc70066148c1be40cf804600cc1d993f722461ffc01a80250a5a04749c984e51d89028601080bf096a12cc27a84f123ee00cc0118025019e0ecc9fb91230ffe) (ReplayFast.packedGroup 6 0x61c7cf8449206d06ce1db83a0835f3d8483483b720c506b62b5902a80c70b641638b3a80870b9c02182e100c5049e539812702522cd20d0c0ff1ed9028e9f180a2832f172439985f4830b0dac78640a38c12028a062c0c5199a06141f98cb519922b7452a8bdf0b5a079439680cd25d2223c3c1863701dd061666480c50b8206840428637186a2e7c4728212818b12fc65384c302723324062808b030a153c51a85af04fa3d1a0c2c4bf194e2b742618315011606140ee86370b461df43cd81ad1646065c5e941ad897e329c2d1877d0f8216bc4744185944e2c942d78b2100e606120d5c1390b66000204dc7490cca122c04d841903b106965b48b9b172628c45d485171739068e5e08be5152a28cc5f580cb03d24824959401987220d2400c419f893a07ba0cec8c902f705ec2fe8663061105ee26184c5080e17f4184873f062e1c5c33386650e0206740d1845505fa24f209ac1bb096104b63a58134813b2e943028193174a02740278ba4813b02741a0826d03220c4c18c817b0056057445c848f022604b20bdcb6f14f22d845b68b7506be2d9204ec31303e609b404e817b0cca0ac2049c19f0125057e3a593ec824b00ac5698b43024a30b2004c7af02be00220d0c87d17f216ac5f64135826a1ac20cdc04d1171064e90d84f111fd06468c590dd059e052a0c7ce17035e48f20c2cb5d01d506062b0802f03023c7c1ae893483034edc0aa8168802b1cfc00a416f85c605ba029c22900a503a60e580e882fb0d54257417b85d60c1a06ed3bf01b905be0f3871e80fb0cdc03e4169844e40aa0b2c3550dbd058e19881fe818709fc15a80c282bf0a5414c8f9a8013002c00482930f5d05761a093b682af23749ad41518a7e4b040db819110b1051e90e92f882574a9c8ab833e824307b492640d79792035c274411da7d22dfa08ac1e30b5a2514381876881ab2d1c09c80d482132e6c951924706de4c54780836906ce4ccc00684ff22aa096c0638bda81ab063c00040d1a62a034495480d508e232b43ab874b23b231f206ac4f101a34c5405ed2a90d5d027e1f28275080d018e53b82d9168900563218014806324c4489402d80623bec0168f5280c317642ea85d711264de201dc1a1086900be13e802e806b040c112402f806a00bc08a8f6a805f00d49db802f21ba3b62017d3b700764edc0318035013e3dcc225848d0ffe442401780611ecd00be14b802e813f00d49db813f1ee100d69db803500c74a7c04f4035806a045406a4035a76e018c22f8063276e00d409f8121219e3c7c24687ff2212018603093b680c74edc01a813f02420edc1218f0d211a37443ff910900c3082c40f84ff0a060044425828d0536386482d82cf00c60ad4131821901860d0c081860b04f100d69db80350076090c8418529052e047201ac121213239c478f93b7006a00ee9008472806b184401a834b052e0424068848d084e018405e87ff03121cac0ab87d500760a12090d0dd276d04761218e3d0072420a08ad18b276d044e13683131249043e0158142821b0af41d341078e6222d446c4105868205ea07cc1390002017602e874481ef125c49740f382722b3400040f1a75e04dc5a040ed82721bec41d800081cf486c03240cf83d60334076925a81930cd47d540c383b20c0c12840bf8d8e0d9c27f8369001a0e1c22e919307da0fac2788309073502d647682f681430a440be83c2813711ac23381512355024e6d59137051e4e3c30b81ad061501b68159023076a3d42000c0011f7a462c7ce400180023f1404980010c0a3f12000c09b017e3f0c1db80350152149c2d0835b069636c40618dd101421ffc40488030016446c884877922ba3e74036835d1f6611cc0fe8589011a114c11980c91bee16e40ef800080db01b405a40c3a4363ba205fc13f1f3902d67d7814b0132085a051c58100c9028694f8f9c81370e0479e40998496050a012c025047500c601a80311da9018630882972735017602e806114d9025e18c876a812b1cb404a889d021e19fc45887070bd902563968889115e4bb2047cc0323023972030c12702562aa202ec12702522cba020c1fb221d009e02680271e720102013c0271201010601580f9009a17ec07a81030e320bb402b91770552072c0bd846d0a95009e020802708020172020c3f701fe0fec1f3802b08e201342a693b90b8e15849d38bf30eee00ac43388530082323c67e851315e10176026805d032600ac23880ff0a9a4ee41fb80f90ed64edc322405d8a9a00ac9d340419c1e47646484027880e009c0f7802b0e321c440208bf300ae040c3ae871d096e19548fb842e804f00ac38c8711008201d402685c70ac201740308b250fb21d743fe82c1004e2f52030c05d005615349d380f9009a17ec07f93b90b8e040403082c1011e0d62030c0ff02021b6c026856100564edc0c98f5906b2018456c8ac90fda2b6a030c51302be2cf463e80b50b5e05bc3ce85f080bb00ac2a693a701f2013407f93b90202017436d80950582018457240958eba0192030d3b703263d640af816316a632bc64480b510d20ce202ec02b17cd016e5e38c3f0b5a30ea028c8c5049d013e1e9828680971aac2b286670ddd011e2fe81d8807f3e9c2259052803f00f4128801f007e045a021ca7714d60b6c53440418a5a08542be403f84ba08e200cc3910032)) (q (ReplayFast.packedGroup 6 0x682009c013003a036c009801d02020102009c3f70032013400a801300761cfc480848f048200f401381d90d8a143c16184c5008704e4a0a8000807b1bd400c403b86ca03da009c04d05ee006437a80190e7e0fdc0268035002a00ac17684b90cce00ec01e81cb038a054c1c1848f01361aa402b839103de004c217403d80760134176866700321cfc25c8015057e4e3c262803d016a026c18d846f02760814091403b809a0bb400c873f09720fdc00a802b055a01ac262803d016a099404d831b02fe11bc1e3803a807b1b9c00c401d809a0054643801d009a2b2200ec01d009a309200ec1e90032018c01e809701ea45ec42d879303de01fc00e403d811e018c39c803d0086199c05d81e90032013404886c30f2a2b342e38cd51c1e158425c867b168e0b0497e4091811e07a4031803d0086199c00c804d002a410418485c71c1e158447c82c1159a4df459e408f890210b203fc1410711018e015804d1911010e00c804d0056010c9c38ca100c6326c25e8b430b763322031c04d0056010c650915310b622749c3803d0176018c64c85c31991018e00c8015009a00ac65082d500c603d40f8938704fa054c03f826707ee324417b80d880ff013418b82f70a1d018e026802b1686049446f4043809a00548ea81e925422174445804d0056010c1fb8c8b18fe06540cb404383d24a8442c879b017600640268043009a31f417b80908087025c9d5927f008500f605d81e9009a00ac01e82f10592018c047809100fe0fdc63f85c9032a383a048d2a110ba222c13e80350202038c2d785671e3e42e42f88a7101fe06840d78059005d023e650849b18c101fe0c68c9280c7013493b403d809a040401e8471031500f602682ed01760064026827d005600f4489809708ca018c09c8acd1fca16bc25c82ca807b02ec02691b300321cfc026803501e607c437a831701fe03d4017803d02c606a471b81ee80c701340158097058e018c232884118b90066218801880830bbc8ec401980fe03d402684df00320504020804d002a22ac48c86b71919010600a802b07ba010200cc02b00b6023c00c804d002a100a047c04d002a00ac1fb8c39184a30ec20e8c328033013400a80190862095a00cc019075e013413e803501f6023c08785b101fe0684192802f0352024417d81ee821f0134646808f002a00ac0878d2d036e0d3a087c0fb011e00642d78b0d0fe603fc3e0802f020b08b4122408f809a023c45f810505b22a32082c04d117e2e62047c04d002a22a404780fb0b621c8c0f7408f81f616c400c804d002a0404015810515a22b4c047870305de20fa047c08f0c722b72082c04d002a46a445440fb809a0a2c03fc04d00fd006600c804d058201fe00a93b480a708d40ad401980560ebc00a801917fa0106026801500562b8c6438ce302ae337a00cc0db00560ebc02680fb021e047c026802b0d92139c42c882301fe00541d7867103e2071c337804d04fa00d408080f503aa01041b985150d3e1a9c17680190a420a6c156807f1ec9010600a83af0ce207c407a81d5098e071c337827d0202038c1c584a1094e0ee408286990d3e12640208f3520fa014c87b4105809a09f401582ed02860aa40f790f1053a097c082411f809a036c00a812f021e0ebc00a867103e2013407a81d502a60bb2087c04d0649036e16088aa81b300d407f81a1234a00ba068c679174d02ee0268bd4814b3c7c78b81851db1009e01385068137009c19d4035879600d2024c481194d00d69548015080e036c01a804d01360bb498a80d911aa0cec05a80bb014a012205dc15309bd012601a804d262a026c06c88d5067602d413e82c1002a00ac0248ba506de02ec0689050809300d402693150136040417682c1002a101c06d836f02f20ab41538103044a02e43ad8049033204f205dcbab01762e5206cc1c7006903465d285ab066622ac5cc409b806a02fc0268015080e036c17681030fa64ca40088503091e4b840fb8434806b04040328015091e4aa405f8471002a101c06d836f262a0d6c015803504d61eec2f1838b092e09043ab836906ce034447c8729001a003c27f85010756026c1e083b9104e20943fd885d09ce2a1c5cb8bbb03ce491204dc1011e02040c12d8221229a4b842558218806b00d49549315002a00ac24b836906ce141c0af800d001e13fc280823d04460e4201ad2a9017e005420380db262a45340a992e1023e18ac24b84350a0e0fc425580348103242c3338499260100660c18f92802b043c08082b9038e005408080ff009a0fec20084f100ca006404081ef01360c3411781b08137040400a84f103f20364032874903fe1064151809a836309f4160830d05461ad42bb830d0c5a1ddc65981b118f9020694f813f121100660fc84f1266e100498a88d5020203640328749002a013401583690102003400c409b802a03641fd809b021502063a4931506ce0da43548501001e164c11f830503a9005608080ff0496100401580e30e3a009c131825f03820cbc040929f002a0e1436d8b7714e203b63d88ffa810310049544015809a1c642ee81c1039a092c04084c3002a0bdc07641cd820210040e0802716d200ac38e832f04c621320e0c4f10381071e02682f683830404013804d121201920dcc475122506de58c8d1d090234b20abc1e702ad00e614b8038830f) (ReplayFast.packedGroup 6 0x2da2028c041058201445d486e10cce182423e826d124a1d9a028c013008202140288a1514da2a5405782c1009e1824136819103ad014602082dd00260b0445c86e1187e1824134857107290106020801d0026014c5c98a4d190e2f540268ac900e60144645817b191a1cbc8818c7d07ea31fc9d289c280a7014c020801306820016089800480a70104009817b05d601ac089826d041e01a40d14041808200c4009806b1466014c592406b85d6013c01780638cce018a029c03100820bac333804f0026014c107802f00c709b42fe83be80a700c402082eb002622e423880850cce013c76c826d0bfa182404480af03460fd43b3823702190106020801315c62e8c52d807316a2077c048877f0f262f940098a5b15c601cc5a89415071e06d4486404180822d540098a2503da053c5368051837a454a020c0130082285452e9153090a216c3c980510b7618da028c01311ea28ea020ce29008202bc0f1803100a2014c573824f10ba1e0493e826d1541014e0398ba722a621743c0927d04da2df2028c0af03c6014457380d7199501060098a3308fe2a545f4820f0e6a0562018c013003a03c459e8a4d17262b2403980310b46445c01fcc7d07ea31fa018c01d15922cf46438013149a2e4c3bf8793184a4e941bc401d80260cdc8d48041058200fc041801d1746296c57180730f4a024200ec03107f20ffc19b8013007e020c02082c100a60ce43fc878300c600749f240638b4601f2029c3370026020c0a7806f169100c619b8013007e020c0208a2500620bdc50a82c10cce28ec19c87f90f3e17f415d88c3149500c61ff8a51142a28943a68a5f1c2e1fe4018879f14b2014c3338a3b1186292c2fe90bc80a7289452f8a1500a62972024c0b1169500fe02082c123520cdc009803f1746296c5718073009232b41fa8cbb019a1414471811902f6338a024d1a9007e2e8c0098a5b15c601cc36e804105820cdc17b817b19c6226c3fc878301d602cc5f2403f8082018c02082c107fe0fe42618049007e004c9f28ca50b3e32ca01fc4c307f200fc5748731011d00fe0f584c307f201ac37e87311752330461f8ccd00e6033409491170efe1dec3c9882902ce05ac01f83e3028211c466b837127b501ae0f584c307f20ffc19b8013067a1fd43c9806b010204a40d28135071d0206009811d0a0a30ca035c01300d5012626183ff00820b040098a1514be079c398833d0fe6220c51d8a5500924b6a031c33705ed01068d483370c0a004c031866f0e6e0ff4040840901360ffc2618041146228540f38ddd0fe61f043048a330092433c0c080a904910106009873707fe0cdc33783fd00824bfc9f28737066e19bc1fe92ff002612b4059820e80830cdc33783fd03d637743fa879309860fe41ff81bb019a2b6c5ce807302da120c020409b80262e8c52d86dd15c6247403984b10fea06ec3c9816d08e222e2048d11716a232ec2d183f51959020619b80630cde0ff48d48013010637743fc878300fe2e8c52d8ae316a239bc5f2407f89e2039a03ed1171949007600e8adb00e62e72031d1a90026018c52e808114b5018e03e91a903d6018c03f8ba319c22b8c0bd82e300e6182467188e30b9a1cc40dd817480ff018c1fc84c300fe0206278808080ff0cdc1fe807e80c707ac8d4833701220ff467083ff07f21e94031409180fa46a404d809109e230e204dc337119603e2048c7472835023e56d8957152901fe0098ba714ba33a48e3859f197d01f619b866707fa19b424986670cda06e2035ccb50c6e141202bc05714bd018e5aa8cb1003a32fa02bcba903d60cdc57483a500e612c419e850503761fd4660879307f235d40b64053a65e2952026c1e5159101265288a330b62297a020c02b0ae900fe23b917c807b33245728c3b025200f401f80410352000201fc03d187600fc0d54043893209c2020cc3b007f2b9416e8ba4807b0b0401e8cdf068222ac644403d85822f9c1a08c89007a130c5728ce703ce130425b8caf093e336a01ecb53068232241608cc918760c940e884b519b500ee261819d092d00d6009841080630784847818f076a1e1a013cba323522e4a00fc2ff003d00760589292803302cc544400b887a10ec0054015830e00fc8194013809a004c218802700620bdc06a80130862009c00a803b005600740268867006201f43f887e501ca0bdc00c831701fe31ec017822d24aa0e7a018c0130862009c56c801d006201241a7403188620074009802715b200ac00a8cfd12a61fc43f28c43003200c418b80f518f612f46538cfb09a64af467b8c6b02a60e22018c431003a004c0138ad90056005467e8c430e76006439f804d168e160c02187db05da199407a810300a6050a013c019009a09f401a8015008207bc07f803d0062049c013804d007a09f400a8019002601040f78031024e0c5c06c82ed0cce0c2479c84068063005401a827d0032004c8fb810301ea03fc018804d00021a1c32382ed05ee0dec39f866700ae4f040ea405782ca202a01ec01500620134322403180ae11c48fb8041007a09f401a8015020203fc031800100623ca420a4063807a0064026803505da0bdc39f8667029a067a02bd1f7008200f413e8035002a040407f84710c8e256c431840480a70c6c373805307be0f1c5fb40419156007201dd1a90039009e17b802f1a2a))) (q (q (ReplayFast.packedGroup 6 0xec35786a9280a0b043308015103e480408340158c121d1c354866100561abc16094050076246400a91b7061900ae1e5801880270b0401d804d0056004c455886116790116003814a804f009c01dc3ff003300641a08019005b000c17640198032486c01680f900fe00ec203402d8032013c302802d1eda0dbc036402d803200b490d814b00ca1d7401dc0030d3900b60168019262a0114023822b00764cdc0278605059a1abc068404786de4c5400c860503064152022c0bf00321d741fc85d707e2074c2378211092e029c325402da436006402786050a2a0dbc016403b8cfa02f45d3402d809e18140528f0280331824023921b05de011c90d803b029600643a7826d01be02da00cc02d07f200643f0403b80322da4022802d06de0fe4023921b00762482022c047005a0dbc1fc921b00aa01147808921017e069c268836925c21d04373800d05490156023802d07f2486c08040478682006401683f90cd100b600c802d2436101c0c98038808b00645b44039851602d401c402d822200b41a087b30bb222f42cd80470e1e00be47382f6805b0184016874f068e09b415780bb06aa05f407d402d80c2044413982f705da1d1c06b4019a43601640228605009e021c139824b0c120e1406d866f01a600bc1c585e700ca1b6c0638471053e21c443a911f22121dc410b80ed00ee138402a813100f603248ff802d16ee13cc03c80190166033c06540db81a60164022804f07fa00ba06bc0dd05f20aac361831c81a7000c02c82ec810f0164022820b103e140400783a907d2000c2b980da80b309b43d98609002e011402786050326016490d8065018e11c45d4805317362e8c190831317210166136918b2436037c106404581a609b40438111234a011436583f92786182c3048059008e035c08182f70546241c17641038d26125a06bd21b0a6e3c0477040878206044490d91a5008a1b2c1fc93c301a60b04032826d010e1d1c12a82f900b214dc07c8f010166035a043d21b0582021a081c111234a0114365810324360b0403283f906fd040e08181112436469402286cb07f24f0c069804f04da182402c8047089e14ac8c59201253e001440f829d0cca1984083c011236a20b2081c0d304da04441fc8ee0816f1bbc05b821a80273234671873d0025032e2788b96814b3b541da8efc81473d141b18fe4807700ec203863d06fd026690d8038811b05a45d3403980723c5c8c58ef8807300e413e8f1e807300e49008ef880730d6c77c8039253e3c8201ccef900023c5c6a580991db2023411680391e22231c105409984123be2046cf1701323c84081808d08823c6430f844d1df102360818f171db23c34121858901323c840518f1d011a149c2d08415114e0f848a080a503661ffc40185eb0312446c8ae82310b72032c35c912e8207000404c8f2123f63be204cc0990002041c0818ef8820f02647868f171db2023412185a1114e450405281b30ffe05c488d82310196162a04cced91e1a162412185a1082a3c5c225913b07c21ffc2f3911b013208c2081c62d109e10fa06fc193000600d2010d14d02a619b401083030c52143c06f8924804345340a9866d03b2008410f830124cd0406247806481ff125c07340fd8dce33e207dd41703a903e6084814a81ef051c5c540a78dea1cfc30480a681d71bd439f832d037e12d401a40e988e20c3c238831501de307c0758b2f150630e2072c4bf06cd010e05484bf0085027e1de809e8177071407440078e8e001a01cc5250071011e3058046809b02ec9d7804d01c9030e13180c280a7014c5d440d981b22fa2039cba900e60212060cfff04863d3a026c1eb0099015e0278e068027004c02b403b802600ea00dc01b018103d6009811c818b004c06240f38026068a078c01b025903be009819c81d7004c07e40e5802603c2070c01301c1038e00982d68117004c0454029802600a206dc01302650366009887281af004c21240bb802604da05ac013041d02be0098d9e8153004c207409d802628e204dc013148d025e0098a3a8123004c515408f802628da044c01314a902160098a5e8107004c518407d80262852037c013147d01ae0098a4480d3004c52e4063802628f2028c013144101360098a288087004c20540418026103201fc013148500c602184cc8057338c643810719b100760098278802f1bd4304826d006200743d98193002e12443a0804b1245005e13687b306320d0c01883150e82249400b8922803b09b400e8605062a013c3a0802b0f660c6447f81930322233c89f82390082002401f40418bfa094201fc6af0a7a23dc7ac86fa806300c427588fe806309b43d981930e821d5a00ec26d0e0204e2002c7dd0007000c0c98013003a000c1ff808507f231fc5c98a4d159201cc066804d01de1df43cd8c7d000a32345ea8605016616c477182091e05001656484c3167a320405888a080070104160801d002622e4238800317262934643803117aa2b2404b8073191a1cbc4e19103007d000e0098041058222e423880850c0a179c0018609012e00141368063013a013c0c880c7041e068a001c04100a2014c30e80510026010416088b908e201a45a88a25029e1cbc88189c300062d1a034c05100a601040098069142a0b7451d406980a2014c020815115c60b7461c4053802628c458f8ba302a2) (ReplayFast.packedGroup 6 0xc03a8014803300441c082c104fa004c12d800e802f0044005838104fa05542e2800d0002000c3244011801600d427880168017003400391f702aa09f41c08341068a0d0c0058573001e03241498299003617141a682610235002e00c8343068a0d04005929f027e004c20d80110ec5002e1a18341000e47dc0aa827d0702003c06482930532006c2e286210566212c00581d480330d0c1a0800723ee055413e8381002e003c7ac80c902c20a4c14c85c5003212641c2867d0036188437a884b007a01f403382210b6a2c549128b1a803703040d6401989fe14242a985570ab603c40124017a1ba019200ac0c701a20e12004c009000d004613081170185003e0ae800c801709840094007986a001c0058c250006003c313800104fa192403a8039008a43ea007c0070002013a005cb7f007a003c04b8007000207ac005803905ca011c2ce400b812e001c000889701ea0c9c00a80b10016004459c400b800e07d419b889700160bb407a80970e921cec5548c350126010c23b8c36802b003c6184011812e1eb4597400f912e003c01e80970e760202007c3f3000d002e07a8098800f2f1c61c8007007a045400592310135002e008800b001e003418a800b013a00f4003812b18710046008800d062a30e401e8739000e48c41a283430682027401f81710d7a0db40b9885707161f949369255011e08b43dd88ef0b0e00843594011801a00f40038341187200442e492310122315c2b08569187a03a44664011a46201ba007c4b900c5002e61c8007246200f2003c00d1872003c00e802d06320c4c00c802b0d72048400b84bb0026003c00e8c39001a0d04016831900320c4c015800b002a05dc0038471083e215c3f2884925f6495491c827b045a0e2c47785870f9e1eea003c0070019003e007800d165e0c64027400f987248940078c390b5a00340288313013a1ae4925400f987207b404b400b801a002c00e806f00a2172418c83130136027435c8070801730e40f6800b056e00b459887390b9203342868b470972251459c400b987207b4006800b001e0c64008802b004e005400c86b902ee0334397927b25be215c23c8243230d004661c8011244a3122008c5c90036223c0088c03189d006e61c873903da4662008c0cd0b9230e439c81ed0fd6223c60192e90bea261c4c48c230b52169419481770d7a49548618033048618542a2805901ee00dc27e867308a20a8432f400f987200340f6800b06820c8c0168b3116662cac39c85c90d7a0ca458e800f111e00cc2fa87b70ca2158433d8c3c801f03343c1929914d1002e1898315005a2ccc4038b388007000c003c34101cd000e1a080312669000602f86f50016018401a8001000e12fc001852f09e209f43a1886b0d5a0534007864703364eaa007c4c308f5002e01a800700c212fc001852f04fa12d427b874309861c5c38e802310d606fc195826f099a44841e6864700b5001e00583410016000c25f827d00c2329c17b852f0d22015c18480070c8d002e25f921b09e2130c56e82c501161a82001c4c300ba13c413e806b00ae12fc01d8003001611d40078647013e36ac3ee400f896a12fc07280ab06d21404281800f00220eac21a8fd51e860ed47ef400b8d0e028c05581a71fb9000e01d84f104fa01ac02b84b509ee12fc3a186f502160384001868701563f72001c4f10dea042c001801b0076130c0058add009630d40248c8100522d2a005c4bf09ee1d0c25a80e10dea13c4026800b23163e9201dc06b0582000c27884bf09862d1c6538ad900761bd446d801b0216194402680ab028a32a201dc4bf09e24e6401d8fe280d7018400084f1119a0ff4278819a80c3130c02e405f898604e2024c0490111016e26182df01a9016600c809b18a220ac6244055809e16b401e404f95d2013c61f82dd1751013e5d48055191a021401e8c3f009e05ba02ac34100e60262027c1291999010e0f3833d0fea1e4c28c92fe8007000c021404d800603aa01ec0030079012e00180c4808f000c34440458006016a020c003038500ee00186e88073000c4814035800602ba017c003015100b60018b368057000c61040278006311a00ec00300d500660018c52802f000c622401580063132009c00302850036001801c800f000c1de83e721d612d40204005806a000e0028003007603fa002c0050007001c1a08609000e09b490d87470006462c0a5929f0095000e0098007002e00ec029921b009e001c136800d002e00ec3028015018e000c38a401580ca11c405a80f280271d1c003826d001a486c032801700760c4c0f980a10226123a006c01924360f2c0a54007801a001c90d80ef004e18242fe8747009e181400a8013005a031a00ac155122a00bc7804013a43600b401c400da43618242fe918b253e207c006802d0089001e2fe8015000e15cc192831b0cce0aea003c2d3008e182401580150bfa096c0098471004e00ec0278605000e017c06387e0808f004c2fe869309c500ae00a86090e8e00ac016804a8057005400987470dea1a7c00186070439005600980270c1217f401d80030056005490d8f01053a3c041608471017204e43b280ac805717f400990dd2316052c07e829c802b004c2fe803b0dea132c13b86f50291004e00a921b00ca1a3437a862d0bfa1d1c18f90bd0025005601586090e8e)) (q (ReplayFast.packedGroup 4 0x3403a800b000a0154000800f006a486c004400f801a001402a80011746020c01e831924622c7a002c00d000a0d0423880e6800b000c337800d00ea00f413e800f000a15a412c4005801a00f40058083002200040178005174623bc97b822d10ae1f9425c8315174249545c84011801e001c001803d0e6619bc0278635012a01040088b9d25d2222447888868023020c00588ef07e608b45cd80b3048d003e001866f0dc1002600b8f0080070044004800d000600d4000805500ea003c5d34011801200d400680030002015413e800b21ba01d40464009802a002490d80ef001a00440278055007a006c04192251745002600a800b001a004c00e8017001a00741a086f50686038c009800b0272002400f8018803b486c0298055001a006c008c035027e004200dc27d00160d049d9401991de00ba00ac01500ea006401a801080333384006806903da00f439c9207230a303c0058017805e1e5c4774015802a33840068075068201a401e800b063203645d38ff90fad00566708069007a48940274011a1ba0154007805521ba00f4005801300ca11c4041801117464bdc0f6885916261f045ce810511dd0046006804f00aa09f4001929f174e000c00386e12021003e13e800b1e160722005c27d02aa00441c0800f2436005c00c800b001a) (ReplayFast.packedGroup 0 0x40068341000e2da405a85350131000600980030cde))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26884 : (runProg 6 (evenMask 217) (s26884,get4 s26884 0) p26884).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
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
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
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
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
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
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6485 := (m.poolC false [27, 53] [30] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h36 h76 h84 h86 h88 h90 h94 h100 h104 h106 h110
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26884 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,(R Z7190 u18 18),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4692,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 Z2071 104),(R Z5414 u86 86),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u88 Z2898 88),(R Z6222 u18 18),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3820,Z7396,(R (R Z190 u84 84) u100 100)⟩,⟨Z1254,(R (R Z4928 u76 76) u84 84),Z1254,Z1254⟩,⟨Z2255,(R (R (R Z5710 u36 36) u100 100) u106 106),Z2255,Z2255⟩,⟨Z3094,Z6548,Z3094,Z3094⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4088 u76 76),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u94 Z1479 94),(R (R Z5038 u76 76) u106 106),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2526 113),Z5813,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3237 63),(R Z6761 u18 18),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4406 u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1812 u100 100),(R (R Z5226 u84 84) u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6056,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3395,Z7010,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3670,(R Z7229 u18 18),(R u65 Z29 65)⟩,⟨(R Z967 u84 84),(R Z4754 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2104,(R Z5529 u90 90),Z2104,Z2104⟩,⟨(R u113 Z2947 113),Z6256,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3863,Z7591,(R u65 Z237 65)⟩,⟨Z1357,(R (R (R Z4956 u36 36) u76 76) u100 100),Z1357,Z1357⟩,⟨(R u110 Z2326 110),Z5750,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3114,Z6595,Z3114,Z3114⟩⟩,⟨⟨Z459,(R Z4204 u84 84),Z459,Z459⟩,⟨(R u94 (R Z1550 u86 86) 94),(R (R Z5066 u84 84) u106 106),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u49 Z2543 49),Z5855,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3259 127),Z6828,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u110 Z712 110),(R (R Z4476 u36 36) u100 100),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1911,(R (R (R Z5272 u36 36) u84 84) u100 100),Z1911,Z1911⟩,⟨Z2753,(R Z6103 u18 18),Z2753,Z2753⟩,⟨Z3458,(R Z7044 u18 18),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3719,(R Z7267 u18 18),(R u65 Z66 65)⟩,⟨Z1075,(R (R Z4819 u90 90) u106 106),Z1075,Z1075⟩,⟨Z2145,(R (R Z5552 u90 90) u106 106),Z2145,Z2145⟩,⟨Z2992,Z6311,Z2992,Z2992⟩⟩,⟨⟨Z295,(R Z3910 u86 86),Z7665,Z295⟩,⟨Z1394,(R Z4987 u76 76),Z1394,Z1394⟩,⟨(R u110 Z2389 110),(R (R Z5767 u36 36) u100 100),(R u110 Z2389 110),(R u110 Z2389 110)⟩,⟨(R u127 Z3152 127),Z6679,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z512,(R Z4270 u86 86),Z512,Z512⟩,⟨(R u94 (R u88 Z1643 88) 94),Z5144,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨Z2594,(R Z5964 u18 18),Z2594,Z2594⟩,⟨(R u127 Z3292 127),Z6893,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4560 u36 36) u100 100),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 Z1954 104),(R (R (R Z5317 u36 36) u86 86) u100 100),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R Z2803 u86 86),Z6140,(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3528,Z7113,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,Z7331,(R u65 Z118 65)⟩,⟨(R u88 Z1161 88),(R Z4869 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2229,Z5605,Z2229,Z2229⟩,⟨(R u127 Z3045 127),Z6448,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z349,Z4018,Z7762,Z349⟩,⟨Z1410,(R (R (R Z5016 u36 36) u76 76) u100 100),Z1410,Z1410⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5784 u36 36) u100 100),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3208,Z6728,Z3208,Z3208⟩⟩,⟨⟨Z581,(R Z4316 u90 90),Z581,Z581⟩,⟨(R Z1736 u36 36),(R (R (R Z5194 u84 84) u86 86) u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2647,Z6008,Z2647,Z2647⟩,⟨Z3325,Z6920,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z761 15),(R Z4624 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2001 u40 40),(R (R (R Z5376 u36 36) u86 86) u100 100),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2850 127),(R Z6186 u18 18),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3577,Z7162,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3641,(R Z7199 u18 18),(R u1 Z15 1)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),Z4718,(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R u104 (R Z2078 u100 100) 104),(R (R Z5465 u36 36) u100 100),(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6226 u18 18),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z194,Z3828,Z7424,Z194⟩,⟨(R Z1282 u90 90),(R (R Z4934 u76 76) u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2264 u36 36),(R (R Z5714 u36 36) u100 100),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3099,Z6559,Z3099,Z3099⟩⟩,⟨⟨(R u1 Z414 1),(R Z4108 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 Z1483 94),(R Z5042 u76 76),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2530 113),(R Z5822 u106 106),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3244 63),Z6774,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z682,(R Z4419 u90 90),Z682,Z682⟩,⟨Z1817,(R Z5235 u84 84),Z1817,Z1817⟩,⟨(R u49 Z2707 49),Z6067,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3413,Z7015,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3680,(R Z7235 u18 18),(R u65 Z34 65)⟩,⟨Z980,Z4764,Z980,Z980⟩,⟨Z2109,(R (R Z5535 u90 90) u106 106),Z2109,Z2109⟩,⟨(R u113 Z2956 113),Z6272,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z247,Z3873,Z7604,Z247⟩,⟨Z1370,(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),Z1370,Z1370⟩,⟨(R u110 Z2330 110),(R (R Z5755 u36 36) u100 100),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3118,Z6607,Z3118,Z3118⟩⟩,⟨⟨Z475,(R Z4224 u84 84),Z475,Z475⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5092 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),Z5864,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3264,Z6847,Z3264,Z3264⟩⟩,⟨⟨(R u110 (R u94 Z716 94) 110),Z4498,(R u110 (R u94 Z716 94) 110),(R u110 (R u94 Z716 94) 110)⟩,⟨Z1920,(R (R (R Z5276 u36 36) u84 84) u100 100),Z1920,Z1920⟩,⟨Z2766,Z6108,Z2766,Z2766⟩,⟨Z3464,(R Z7050 u18 18),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,(R Z7278 u18 18),(R u65 Z70 65)⟩,⟨(R (R (R Z1102 u18 18) u24 24) u30 30),(R (R Z4828 u36 36) u100 100),(R (R (R Z1102 u18 18) u24 24) u30 30),(R (R (R Z1102 u18 18) u24 24) u30 30)⟩,⟨Z2152,(R Z5565 u90 90),Z2152,Z2152⟩,⟨(R (R Z3014 u90 90) u106 106),Z6340,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z300,Z3980,Z7679,Z300⟩,⟨Z1398,(R (R (R Z5002 u36 36) u76 76) u100 100),Z1398,Z1398⟩,⟨(R u110 (R Z2396 u106 106) 110),(R (R (R Z5771 u36 36) u100 100) u106 106),(R u110 (R Z2396 u106 106) 110),(R u110 (R Z2396 u106 106) 110)⟩,⟨(R u127 Z3164 127),Z6703,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4282 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1659,(R (R Z5149 u36 36) u100 100),Z1659,Z1659⟩,⟨(R u49 Z2598 49),Z5980,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3296 127),Z6900,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4568 u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u110 Z1959 110),(R (R (R Z5333 u86 86) u90 90) u106 106),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u63 Z2814 63),Z6152,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3536,Z7129,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3769,Z7341,(R u65 Z129 65)⟩,⟨Z1181,(R (R Z4907 u76 76) u90 90),Z1181,Z1181⟩,⟨Z2237,(R (R Z5615 u36 36) u100 100),Z2237,Z2237⟩,⟨(R u127 Z3056 127),Z6472,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4032,Z7810,(R Z374 u24 24)⟩,⟨Z1414,(R (R (R Z5020 u36 36) u76 76) u100 100),Z1414,Z1414⟩,⟨(R (R Z2476 u40 40) u46 46),(R (R Z5788 u36 36) u100 100),(R (R Z2476 u40 40) u46 46),(R (R Z2476 u40 40) u46 46)⟩,⟨Z3214,Z6736,Z3214,Z3214⟩⟩,⟨⟨Z588,(R Z4344 u106 106),Z588,Z588⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R (R (R Z5198 u36 36) u84 84) u86 86) u100 100),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2665,Z6020,Z2665,Z2665⟩,⟨Z3351,Z6970,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z765 15),Z4636,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z2007 104),(R (R (R Z5380 u36 36) u86 86) u100 100),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2860,(R Z6196 u18 18),Z2860,Z2860⟩,⟨Z3593,Z7171,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,(R Z7218 u18 18),(R u65 Z21 65)⟩,⟨Z917,(R (R Z4737 u76 76) u90 90),Z917,Z917⟩,⟨(R u104 (R Z2082 u100 100) 104),(R (R Z5472 u36 36) u100 100),(R u104 (R Z2082 u100 100) 104),(R u104 (R Z2082 u100 100) 104)⟩,⟨(R u49 Z2921 49),(R Z6231 u18 18),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3832,Z7480,(R u1 Z206 1)⟩,⟨Z1287,(R (R Z4939 u76 76) u86 86),Z1287,Z1287⟩,⟨(R (R Z2291 u76 76) u106 106),Z5722,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3106,Z6564,Z3106,Z3106⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4150 u36 36) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1499,(R Z5047 u76 76),Z1499,Z1499⟩,⟨(R u113 Z2534 113),(R Z5839 u106 106),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3250 127),Z6806,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z695 u30 30) u46 46),Z4436,(R (R Z695 u30 30) u46 46),(R (R Z695 u30 30) u46 46)⟩,⟨Z1875,(R (R (R Z5248 u36 36) u84 84) u100 100),Z1875,Z1875⟩,⟨(R u113 Z2731 113),Z6083,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3432,Z7030,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3688,(R Z7251 u18 18),(R u1 Z39 1)⟩,⟨Z1046,(R (R (R Z4774 u36 36) u84 84) u100 100),Z1046,Z1046⟩,⟨(R Z2131 u106 106),(R (R (R Z5542 u36 36) u90 90) u100 100),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2972,Z6283,Z2972,Z2972⟩⟩,⟨⟨Z262,Z3877,Z7644,Z262⟩,⟨Z1377,(R (R Z4974 u76 76) u90 90),Z1377,Z1377⟩,⟨Z2347,(R (R Z5759 u36 36) u100 100),Z2347,Z2347⟩,⟨Z3122,Z6627,Z3122,Z3122⟩⟩,⟨⟨Z483,(R Z4238 u84 84),Z483,Z483⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5107 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2571 113),Z5872,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u63 Z3268 63),Z6873,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4514 u36 36) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1930,(R Z5284 u84 84),Z1930,Z1930⟩,⟨Z2773,Z6121,Z2773,Z2773⟩,⟨Z3503,Z7067,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3739,(R Z7285 u18 18),(R u1 Z89 1)⟩,⟨Z1148,(R (R Z4859 u36 36) u100 100),Z1148,Z1148⟩,⟨Z2197,(R Z5583 u90 90),Z2197,Z2197⟩,⟨Z3018,Z6409,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z315 15),(R Z3988 u86 86),Z7687,(R u15 Z315 15)⟩,⟨Z1402,(R Z5008 u76 76),Z1402,Z1402⟩,⟨(R u110 (R Z2400 u106 106) 110),(R (R Z5775 u36 36) u100 100),(R u110 (R Z2400 u106 106) 110),(R u110 (R Z2400 u106 106) 110)⟩,⟨Z3182,Z6712,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z556 79),(R Z4294 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5153 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2623 113),Z5990,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3300 127),(R Z6905 u18 18),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4580 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u110 (R u104 Z1964 104) 110),(R (R (R Z5353 u36 36) u86 86) u100 100),(R u110 (R u104 Z1964 104) 110),(R u110 (R u104 Z1964 104) 110)⟩,⟨Z2829,Z6164,Z2829,Z2829⟩,⟨Z3542,Z7136,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z155,Z3793,Z7374,Z155⟩,⟨(R u88 Z1228 88),(R (R Z4914 u76 76) u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2242,(R (R Z5653 u36 36) u100 100),Z2242,Z2242⟩,⟨Z3073,Z6485,Z3073,Z3073⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4044,Z7835,(R (R Z379 u24 24) u40 40)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5025 u76 76),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u110 (R u104 Z2491 104) 110),(R Z5798 u106 106),(R u110 (R u104 Z2491 104) 110),(R u110 (R u104 Z2491 104) 110)⟩,⟨(R u110 Z3220 110),Z6747,(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4378 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1765,(R (R Z5205 u84 84) u86 86),Z1765,Z1765⟩,⟨(R Z2672 u36 36),Z6028,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3357,Z6979,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z786 79),Z4648,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2029,(R Z5388 u86 86),Z2029,Z2029⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6202 u18 18),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3614,(R Z7176 u18 18),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3663,(R Z7224 u18 18),(R u65 Z25 65)⟩,⟨Z941,(R Z4745 u76 76),Z941,Z941⟩,⟨Z2090,(R Z5517 u90 90),Z2090,Z2090⟩,⟨(R u49 Z2932 49),Z6246,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3854,Z7576,(R u65 Z226 65)⟩,⟨Z1304,(R (R (R Z4945 u76 76) u86 86) u106 106),Z1304,Z1304⟩,⟨Z2295,Z5740,Z2295,Z2295⟩,⟨Z3110,Z6580,Z3110,Z3110⟩⟩,⟨⟨(R u65 Z447 65),Z4174,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 Z1542 94),(R Z5055 u76 76),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2538 113),(R Z5848 u106 106),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3254 127),Z6823,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u94 Z703 94),Z4454,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1893,(R Z5267 u84 84),Z1893,Z1893⟩,⟨(R u113 Z2739 113),Z6095,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3451,(R Z7038 u18 18),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3703,(R Z7257 u18 18),(R u65 Z62 65)⟩,⟨(R Z1070 u86 86),(R Z4814 u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2138,(R (R (R Z5547 u36 36) u90 90) u100 100),Z2138,Z2138⟩,⟨Z2984,Z6292,Z2984,Z2984⟩⟩,⟨⟨Z269,Z3881,Z7650,Z269⟩,⟨Z1389,(R Z4980 u76 76),Z1389,Z1389⟩,⟨(R u110 Z2382 110),(R (R Z5763 u36 36) u100 100),(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨(R u63 Z3128 63),Z6663,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R (R Z4258 u86 86) u90 90),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5114 u90 90),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2575 113),Z5959,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3272 63),Z6881,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4538,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z5307 u84 84),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨Z2778,Z6132,Z2778,Z2778⟩,⟨Z3519,Z7097,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3759,(R Z7292 u18 18),(R u1 Z104 1)⟩,⟨(R Z1154 u24 24),(R (R Z4863 u36 36) u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2218,(R (R Z5598 u36 36) u100 100),Z2218,Z2218⟩,⟨(R u63 Z3030 63),Z6416,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4004,Z7754,(R u79 Z334 79)⟩,⟨Z1406,(R (R (R Z5012 u36 36) u76 76) u100 100),Z1406,Z1406⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5779 u36 36) u100 100),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R (R Z3200 u30 30) u46 46),Z6719,(R (R Z3200 u30 30) u46 46),(R (R Z3200 u30 30) u46 46)⟩⟩,⟨⟨Z569,(R Z4302 u86 86),Z569,Z569⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5165 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2634 113),Z5996,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3320,(R Z6912 u18 18),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z755 79),Z4600,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u110 Z1968 110),(R Z5371 u86 86),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u127 Z2841 127),(R Z6174 u18 18),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3560,Z7150,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3810,Z7387,(R Z164 u36 36)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R (R Z4921 u76 76) u84 84) u86 86),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2248,(R (R Z5669 u36 36) u100 100),Z2248,Z2248⟩,⟨Z3086,Z6538,Z3086,Z3086⟩⟩,⟨⟨(R u104 Z392 104),(R Z4064 u76 76),Z7848,(R u104 Z392 104)⟩,⟨Z1447,(R Z5030 u76 76),Z1447,Z1447⟩,⟨(R u49 Z2509 49),Z5805,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3232 63),(R Z6752 u18 18),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4392 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1788 u36 36),(R Z5209 u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2694 u100 100),(R Z6035 u18 18),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3380,Z6996,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z793 79),(R Z4660 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 Z2064 104),(R (R Z5402 u86 86) u106 106),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u104 Z2888 104),(R Z6211 u18 18),(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3618,(R Z7185 u18 18),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,(R Z7192 u18 18),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4693,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2072 104),(R (R Z5444 u36 36) u100 100),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u104 Z2899 104),(R Z6223 u18 18),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3823,Z7411,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1259,(R (R (R Z4930 u76 76) u84 84) u106 106),Z1259,Z1259⟩,⟨Z2258,(R (R Z5711 u36 36) u100 100),Z2258,Z2258⟩,⟨Z3095,Z6551,Z3095,Z3095⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4092 u76 76),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u94 Z1480 94),(R (R Z5039 u76 76) u106 106),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2527 113),(R Z5818 u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3238 63),(R Z6762 u18 18),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z669,(R Z4408 u90 90),Z669,Z669⟩,⟨(R Z1813 u100 100),(R (R (R Z5228 u84 84) u90 90) u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6062,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3397,Z7011,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3672,(R Z7230 u18 18),(R u65 Z30 65)⟩,⟨Z969,Z4757,Z969,Z969⟩,⟨Z2105,(R Z5531 u90 90),Z2105,Z2105⟩,⟨(R u113 Z2952 113),Z6260,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3864,Z7592,(R u65 Z238 65)⟩,⟨Z1364,(R Z4960 u76 76),Z1364,Z1364⟩,⟨(R u110 Z2327 110),Z5751,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨Z3115,Z6596,Z3115,Z3115⟩⟩,⟨⟨Z463,(R Z4210 u84 84),Z463,Z463⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R (R Z5074 u86 86) u90 90),(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u49 Z2544 49),Z5858,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3260 127),Z6840,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u110 (R u94 Z713 94) 110),Z4482,(R u110 (R u94 Z713 94) 110),(R u110 (R u94 Z713 94) 110)⟩,⟨Z1912,(R (R (R Z5273 u36 36) u84 84) u100 100),Z1912,Z1912⟩,⟨Z2755,(R Z6104 u18 18),Z2755,Z2755⟩,⟨Z3460,(R Z7045 u18 18),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3725,(R Z7269 u18 18),(R u65 Z67 65)⟩,⟨Z1086,(R Z4821 u90 90),Z1086,Z1086⟩,⟨Z2146,(R Z5555 u90 90),Z2146,Z2146⟩,⟨Z3002,Z6312,Z3002,Z3002⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z3934 u36 36) u100 100),Z7673,(R Z296 u86 86)⟩,⟨Z1395,(R Z4988 u76 76),Z1395,Z1395⟩,⟨(R u110 Z2390 110),(R (R (R Z5768 u36 36) u100 100) u106 106),(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u127 Z3153 127),Z6680,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4274 u36 36) u86 86) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z5145,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u49 Z2595 49),Z5966,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3293 127),Z6895,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4561 u36 36) u100 100) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u110 Z1955 110),(R (R Z5327 u86 86) u90 90),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R Z2804 u86 86),Z6147,(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3530,Z7115,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,Z7333,(R u65 Z126 65)⟩,⟨(R u88 Z1162 88),(R Z4876 u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2231,Z5606,Z2231,Z2231⟩,⟨(R u127 Z3049 127),Z6454,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z353,Z4020,Z7766,Z353⟩,⟨Z1411,(R (R (R Z5017 u36 36) u76 76) u100 100),Z1411,Z1411⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5785 u36 36) u100 100),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u110 Z3209 110),Z6729,(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨Z583,Z4320,Z583,Z583⟩,⟨Z1737,(R (R Z5195 u84 84) u86 86),Z1737,Z1737⟩,⟨Z2654,Z6011,Z2654,Z2654⟩,⟨Z3326,Z6929,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z762 15),Z4628,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2002 u40 40),(R (R (R Z5377 u36 36) u86 86) u100 100),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2852 127),(R Z6188 u18 18),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3579,Z7164,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,(R Z7201 u18 18),(R u1 Z18 1)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),Z4732,(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R u104 (R Z2079 u100 100) 104),(R (R Z5469 u36 36) u100 100),(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6227 u18 18),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u1 Z195 1),Z3829,Z7429,(R u1 Z195 1)⟩,⟨(R Z1283 u90 90),(R (R Z4935 u76 76) u84 84),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2274,(R (R Z5715 u36 36) u100 100),Z2274,Z2274⟩,⟨Z3100,Z6560,Z3100,Z3100⟩⟩,⟨⟨(R u1 Z415 1),(R Z4120 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1490,(R Z5043 u76 76),Z1490,Z1490⟩,⟨(R u113 Z2531 113),Z5828,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3247 63),Z6777,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4420 u90 90),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1871,(R Z5236 u84 84),Z1871,Z1871⟩,⟨(R u49 Z2717 49),Z6068,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3417,Z7025,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z35,Z3682,(R Z7236 u18 18),Z35⟩,⟨Z990,(R (R Z4770 u84 84) u90 90),Z990,Z990⟩,⟨Z2121,(R Z5538 u90 90),Z2121,Z2121⟩,⟨(R u113 Z2958 113),Z6275,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z250,Z3874,Z7611,Z250⟩,⟨Z1371,(R (R Z4970 u76 76) u90 90),Z1371,Z1371⟩,⟨Z2339,(R (R Z5756 u36 36) u100 100),Z2339,Z2339⟩,⟨Z3119,Z6611,Z3119,Z3119⟩⟩,⟨⟨Z478,(R (R Z4228 u84 84) u106 106),Z478,Z478⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5103 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2568 113),Z5869,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3265 63),Z6855,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u110 (R u94 Z717 94) 110),Z4500,(R u110 (R u94 Z717 94) 110),(R u110 (R u94 Z717 94) 110)⟩,⟨Z1922,(R Z5281 u84 84),Z1922,Z1922⟩,⟨Z2767,Z6112,Z2767,Z2767⟩,⟨Z3465,(R Z7051 u18 18),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,(R Z7280 u18 18),(R u65 Z71 65)⟩,⟨Z1129,(R (R Z4839 u36 36) u100 100),Z1129,Z1129⟩,⟨Z2156,(R (R Z5569 u90 90) u106 106),Z2156,Z2156⟩,⟨(R (R Z3015 u90 90) u106 106),Z6343,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z308 15),(R Z3982 u84 84),Z7680,(R u15 Z308 15)⟩,⟨Z1399,(R Z5003 u76 76),Z1399,Z1399⟩,⟨(R u110 (R Z2397 u106 106) 110),(R (R (R Z5772 u36 36) u100 100) u106 106),(R u110 (R Z2397 u106 106) 110),(R u110 (R Z2397 u106 106) 110)⟩,⟨(R u127 Z3166 127),Z6704,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4284 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5150 u36 36) u100 100) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2610 49),Z5981,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3297 127),(R Z6901 u18 18),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4572 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u110 (R u104 Z1961 104) 110),(R Z5341 u86 86),(R u110 (R u104 Z1961 104) 110),(R u110 (R u104 Z1961 104) 110)⟩,⟨(R u63 Z2815 63),Z6159,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3538,Z7131,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3771,Z7359,(R u65 Z130 65)⟩,⟨(R u88 Z1216 88),(R Z4910 u76 76),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2238,Z5621,Z2238,Z2238⟩,⟨(R u127 Z3061 127),Z6474,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4034,Z7811,(R (R Z376 u24 24) u40 40)⟩,⟨Z1427,(R (R Z5022 u76 76) u106 106),Z1427,Z1427⟩,⟨(R Z2477 u46 46),(R Z5789 u106 106),(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨(R u110 Z3215 110),Z6738,(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨Z589,Z4348,Z589,Z589⟩,⟨(R Z1761 u100 100),(R (R Z5199 u84 84) u86 86),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2668 u36 36),Z6023,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3352,Z6972,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z766 15),Z4640,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z2009 104),(R (R (R Z5381 u36 36) u86 86) u100 100),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2870,(R Z6198 u18 18),Z2870,Z2870⟩,⟨Z3595,Z7172,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3649,(R Z7219 u18 18),(R u65 Z22 65)⟩,⟨Z922,(R Z4740 u76 76),Z922,Z922⟩,⟨Z2083,Z5486,Z2083,Z2083⟩,⟨(R u49 Z2926 49),(R Z6232 u18 18),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3842,Z7487,(R u1 Z207 1)⟩,⟨Z1291,(R (R Z4941 u76 76) u86 86),Z1291,Z1291⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),Z5723,(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨Z3107,Z6567,Z3107,Z3107⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4152 u36 36) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 Z1529 94),(R Z5050 u76 76),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2535 113),(R Z5843 u106 106),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3251 127),Z6808,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z696 u30 30) u46 46),Z4438,(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,⟨Z1885,(R (R (R Z5258 u36 36) u84 84) u100 100),Z1885,Z1885⟩,⟨(R u113 Z2732 113),Z6084,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3434,Z7034,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3697,(R Z7252 u18 18),(R u1 Z40 1)⟩,⟨Z1048,(R (R (R Z4789 u36 36) u86 86) u100 100),Z1048,Z1048⟩,⟨(R Z2133 u106 106),(R (R (R Z5543 u36 36) u90 90) u100 100),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2977,Z6284,Z2977,Z2977⟩⟩,⟨⟨Z263,Z3878,Z7646,Z263⟩,⟨Z1381,(R (R Z4975 u76 76) u90 90),Z1381,Z1381⟩,⟨(R u110 Z2376 110),(R (R Z5760 u36 36) u100 100),(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨Z3123,Z6628,Z3123,Z3123⟩⟩,⟨⟨Z484,(R Z4244 u84 84),Z484,Z484⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5110 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2572 113),Z5882,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3269 63),Z6875,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4516 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1931,(R (R Z5292 u84 84) u106 106),Z1931,Z1931⟩,⟨Z2774,Z6123,Z2774,Z2774⟩,⟨Z3505,Z7070,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3741,(R Z7286 u18 18),(R u1 Z91 1)⟩,⟨(R Z1150 u24 24),(R (R Z4860 u36 36) u100 100),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2212,(R Z5585 u90 90),Z2212,Z2212⟩,⟨(R u63 Z3019 63),Z6410,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z317 15),(R Z3996 u90 90),Z7743,(R u15 Z317 15)⟩,⟨Z1403,(R Z5009 u76 76),Z1403,Z1403⟩,⟨Z2401,(R (R Z5776 u36 36) u100 100),Z2401,Z2401⟩,⟨Z3188,Z6713,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z557 79),(R Z4296 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5154 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2624 113),Z5991,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3317,(R Z6907 u18 18),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z751 79),Z4592,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u110 (R u104 Z1965 104) 110),(R (R Z5356 u86 86) u106 106),(R u110 (R u104 Z1965 104) 110),(R u110 (R u104 Z1965 104) 110)⟩,⟨(R u127 Z2834 127),Z6168,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3543,Z7144,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z158,Z3794,Z7375,Z158⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z4917 u76 76),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2243,(R (R Z5663 u36 36) u100 100),Z2243,Z2243⟩,⟨Z3079,Z6492,Z3079,Z3079⟩⟩,⟨⟨(R u88 Z382 88),Z4048,Z7836,(R u88 Z382 88)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5027 u76 76),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u110 Z2492 110),(R Z5799 u106 106),(R u110 Z2492 110),(R u110 Z2492 110)⟩,⟨(R u94 Z3221 94),(R Z6748 u18 18),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4384 u36 36) u90 90) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1783,(R (R Z5206 u84 84) u86 86),Z1783,Z1783⟩,⟨(R Z2673 u36 36),Z6031,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3359,Z6980,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z787 79),(R Z4652 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 Z2058 104),(R (R Z5397 u86 86) u106 106),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6203 u18 18),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3615,(R Z7179 u18 18),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3665,(R Z7225 u18 18),(R u65 Z26 65)⟩,⟨(R Z964 u84 84),(R Z4747 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2096,(R Z5518 u90 90),Z2096,Z2096⟩,⟨(R u113 Z2940 113),Z6248,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3855,Z7577,(R u65 Z227 65)⟩,⟨Z1341,(R (R Z4946 u76 76) u86 86),Z1341,Z1341⟩,⟨Z2313,Z5744,Z2313,Z2313⟩,⟨Z3111,Z6583,Z3111,Z3111⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4190 u84 84) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),(R Z5056 u76 76),(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R u113 Z2540 113),(R Z5849 u106 106),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3256 127),Z6824,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u110 Z704 110),Z4456,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1894,(R (R (R Z5268 u36 36) u84 84) u100 100),Z1894,Z1894⟩,⟨(R u113 Z2743 113),Z6099,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3452,(R Z7040 u18 18),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3704,(R Z7260 u18 18),(R u65 Z63 65)⟩,⟨(R Z1071 u86 86),(R (R (R Z4816 u36 36) u90 90) u100 100),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2139,(R (R (R Z5548 u36 36) u90 90) u100 100),Z2139,Z2139⟩,⟨Z2986,Z6300,Z2986,Z2986⟩⟩,⟨⟨Z270,Z3882,Z7651,Z270⟩,⟨Z1390,(R (R (R Z4981 u36 36) u76 76) u100 100),Z1390,Z1390⟩,⟨(R u110 Z2383 110),(R (R Z5764 u36 36) u100 100),(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨(R u63 Z3136 63),Z6664,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R (R Z4260 u86 86) u90 90),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1628 u24 24) u30 30),Z5116,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2576 113),Z5960,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u63 Z3273 63),(R Z6884 u18 18),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4553 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 Z1951 104),(R Z5309 u84 84),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2800,Z6135,Z2800,Z2800⟩,⟨Z3524,Z7106,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3760,Z7295,(R u65 Z115 65)⟩,⟨(R u88 Z1156 88),(R (R Z4864 u36 36) u100 100),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2219,Z5599,Z2219,Z2219⟩,⟨(R u63 Z3035 63),Z6428,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4010 u36 36) u100 100),Z7757,(R u79 Z335 79)⟩,⟨Z1407,(R (R (R Z5013 u36 36) u76 76) u100 100),Z1407,Z1407⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5780 u36 36) u100 100),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R (R Z3201 u30 30) u46 46),Z6721,(R (R Z3201 u30 30) u46 46),(R (R Z3201 u30 30) u46 46)⟩⟩,⟨⟨Z574,(R Z4304 u86 86),Z574,Z574⟩,⟨Z1712,Z5167,Z1712,Z1712⟩,⟨(R u113 Z2635 113),Z5999,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3322,(R Z6914 u18 18),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z757 79),Z4604,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u110 Z1970 110),(R (R (R Z5373 u36 36) u86 86) u100 100),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u127 Z2846 127),(R Z6176 u18 18),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3561,Z7151,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3813,Z7389,(R Z165 u36 36)⟩,⟨Z1235,(R (R (R Z4923 u76 76) u84 84) u90 90),Z1235,Z1235⟩,⟨Z2249,Z5676,Z2249,Z2249⟩,⟨Z3087,Z6539,Z3087,Z3087⟩⟩,⟨⟨(R u88 Z393 88),(R Z4074 u76 76),Z7852,(R u88 Z393 88)⟩,⟨(R Z1470 u30 30),(R Z5035 u76 76),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2511 49),Z5807,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3233 63),(R Z6754 u18 18),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4396 u90 90) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1789 u36 36),(R Z5210 u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2695 u84 84),(R Z6036 u18 18),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3392,Z6998,Z3392,Z3392⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4664 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2065 104),(R Z5404 u86 86),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u88 Z2892 88),(R Z6212 u18 18),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3619,(R Z7186 u18 18),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3637,(R Z7193 u18 18),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4700,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2076 104),(R (R Z5454 u36 36) u100 100),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6224 u18 18),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3826,Z7413,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1260,(R (R Z4931 u76 76) u84 84),Z1260,Z1260⟩,⟨Z2261,(R (R Z5712 u36 36) u100 100),Z2261,Z2261⟩,⟨Z3096,Z6552,Z3096,Z3096⟩⟩,⟨⟨Z406,(R Z4104 u76 76),Z406,Z406⟩,⟨(R u94 Z1481 94),(R (R Z5040 u76 76) u106 106),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2528 113),(R Z5819 u106 106),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3239 63),(R Z6763 u18 18),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z671,(R Z4412 u90 90),Z671,Z671⟩,⟨(R Z1814 u100 100),(R (R Z5231 u84 84) u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2701 49),Z6063,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3399,Z7013,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3675,(R Z7232 u18 18),(R u65 Z31 65)⟩,⟨Z978,(R (R Z4758 u36 36) u100 100),Z978,Z978⟩,⟨Z2107,(R (R (R Z5532 u36 36) u90 90) u100 100),Z2107,Z2107⟩,⟨(R u113 Z2953 113),Z6263,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3866,Z7594,(R u65 Z239 65)⟩,⟨Z1366,(R (R Z4966 u76 76) u90 90),Z1366,Z1366⟩,⟨(R u110 Z2328 110),(R (R Z5753 u36 36) u100 100),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3116,Z6599,Z3116,Z3116⟩⟩,⟨⟨Z471,(R (R (R Z4214 u36 36) u84 84) u100 100),Z471,Z471⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),(R (R (R Z5078 u36 36) u86 86) u100 100),(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨(R u49 Z2546 49),Z5859,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3261 127),Z6842,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u94 Z714 94),Z4484,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1918,(R (R (R Z5274 u36 36) u84 84) u100 100),Z1918,Z1918⟩,⟨Z2757,Z6106,Z2757,Z2757⟩,⟨Z3462,(R Z7047 u18 18),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3726,(R Z7270 u18 18),(R u65 Z68 65)⟩,⟨(R (R (R Z1098 u18 18) u24 24) u30 30),(R Z4823 u90 90),(R (R (R Z1098 u18 18) u24 24) u30 30),(R (R (R Z1098 u18 18) u24 24) u30 30)⟩,⟨Z2150,(R Z5556 u90 90),Z2150,Z2150⟩,⟨(R Z3012 u106 106),Z6316,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z297 u86 86),(R Z3974 u76 76),Z7676,(R Z297 u86 86)⟩,⟨Z1396,(R Z4989 u76 76),Z1396,Z1396⟩,⟨(R u110 Z2394 110),(R (R (R Z5769 u36 36) u100 100) u106 106),(R u110 Z2394 110),(R u110 Z2394 110)⟩,⟨(R u127 Z3154 127),Z6683,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4276 u36 36) u86 86) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 (R u88 Z1647 88) 94),Z5146,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u49 Z2596 49),Z5967,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3294 127),Z6896,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4562 u36 36) u100 100) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1957,(R (R Z5329 u86 86) u90 90),Z1957,Z1957⟩,⟨(R Z2805 u86 86),Z6148,(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3533,Z7116,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,Z7338,(R u65 Z127 65)⟩,⟨Z1168,Z4894,Z1168,Z1168⟩,⟨Z2235,(R (R Z5611 u36 36) u100 100),Z2235,Z2235⟩,⟨(R u127 Z3050 127),Z6456,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z354,(R Z4024 u106 106),Z7767,Z354⟩,⟨Z1412,(R (R (R Z5018 u36 36) u76 76) u100 100),Z1412,Z1412⟩,⟨Z2454,(R (R Z5786 u36 36) u100 100),Z2454,Z2454⟩,⟨(R u94 Z3210 94),(R Z6731 u18 18),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z585,(R (R Z4330 u36 36) u100 100),Z585,Z585⟩,⟨Z1757,(R (R Z5196 u84 84) u86 86),Z1757,Z1757⟩,⟨Z2656,Z6012,Z2656,Z2656⟩,⟨Z3327,Z6930,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z763 15),Z4630,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z2004 104),(R (R (R Z5378 u36 36) u86 86) u100 100),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2855,(R Z6194 u18 18),Z2855,Z2855⟩,⟨Z3589,Z7165,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R Z7215 u18 18),(R u65 Z19 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4733 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 Z2080 104),(R (R Z5470 u36 36) u100 100),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z2912,(R Z6228 u18 18),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z200 1),Z3830,Z7431,(R u1 Z200 1)⟩,⟨(R Z1285 u90 90),(R (R Z4936 u76 76) u84 84),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R Z2289 u100 100) u106 106),(R (R Z5716 u36 36) u100 100),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3101,Z6562,Z3101,Z3101⟩⟩,⟨⟨(R u1 Z426 1),(R Z4126 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1492,(R Z5045 u76 76),Z1492,Z1492⟩,⟨(R u113 Z2532 113),Z5834,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3248 127),Z6781,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z693 u46 46),Z4422,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1873,(R (R (R Z5237 u36 36) u84 84) u100 100),Z1873,Z1873⟩,⟨(R u49 Z2719 49),Z6071,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3418,Z7028,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3684,(R Z7237 u18 18),(R u1 Z36 1)⟩,⟨Z1023,(R Z4771 u84 84),Z1023,Z1023⟩,⟨Z2125,(R Z5539 u90 90),Z2125,Z2125⟩,⟨Z2965,Z6276,Z2965,Z2965⟩⟩,⟨⟨Z256,Z3875,Z7631,Z256⟩,⟨Z1375,(R (R (R Z4972 u76 76) u90 90) u106 106),Z1375,Z1375⟩,⟨Z2340,(R (R Z5757 u36 36) u100 100),Z2340,Z2340⟩,⟨Z3120,Z6620,Z3120,Z3120⟩⟩,⟨⟨Z480,(R Z4234 u84 84),Z480,Z480⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5104 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2569 113),Z5870,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3266 63),Z6861,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4504,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1923,(R Z5282 u84 84),Z1923,Z1923⟩,⟨Z2768,Z6119,Z2768,Z2768⟩,⟨Z3467,(R Z7052 u18 18),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z87,Z3737,(R Z7282 u18 18),Z87⟩,⟨Z1141,(R (R Z4849 u36 36) u100 100),Z1141,Z1141⟩,⟨Z2189,(R Z5578 u90 90),Z2189,Z2189⟩,⟨(R (R Z3016 u90 90) u106 106),Z6348,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z309 15),(R Z3984 u84 84),Z7681,(R u15 Z309 15)⟩,⟨Z1400,(R (R Z5005 u76 76) u106 106),Z1400,Z1400⟩,⟨(R u110 Z2398 110),(R (R (R Z5773 u36 36) u100 100) u106 106),(R u110 Z2398 110),(R u110 Z2398 110)⟩,⟨Z3175,Z6708,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4286 u86 86) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5151 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2621 113),Z5983,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3298 127),(R Z6902 u18 18),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4576 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z1962 104),(R (R (R Z5342 u36 36) u86 86) u100 100),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u63 Z2821 63),Z6160,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3539,Z7132,Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z141,Z3773,Z7360,Z141⟩,⟨(R u88 Z1217 88),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2240,Z5623,Z2240,Z2240⟩,⟨(R u127 Z3063 127),Z6476,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4036,Z7815,(R (R Z377 u24 24) u40 40)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5023 u76 76),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2478 u40 40) u46 46),(R Z5796 u106 106),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u94 Z3216 94),Z6742,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z590,(R Z4372 u90 90),Z590,Z590⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R (R Z5201 u84 84) u86 86) u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R Z2670 u36 36),Z6024,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3353,Z6974,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z767 15),Z4642,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z2010 104),(R (R Z5383 u86 86) u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z2880 u40 40),(R Z6199 u18 18),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3596,(R Z7173 u18 18),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,(R Z7221 u18 18),(R u65 Z23 65)⟩,⟨Z937,(R (R (R Z4741 u36 36) u76 76) u100 100),Z937,Z937⟩,⟨Z2084,(R Z5510 u90 90),Z2084,Z2084⟩,⟨(R u49 Z2927 49),Z6242,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3847,Z7568,(R u1 Z211 1)⟩,⟨Z1292,(R (R (R (R Z4942 u36 36) u76 76) u86 86) u100 100),Z1292,Z1292⟩,⟨(R (R Z2293 u76 76) u100 100),Z5724,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3108,Z6568,Z3108,Z3108⟩⟩,⟨⟨(R u65 Z441 65),(R Z4164 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 Z1530 94),(R Z5052 u76 76),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2536 113),(R Z5845 u106 106),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3252 127),Z6817,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z697 u30 30) u46 46),Z4440,(R (R Z697 u30 30) u46 46),(R (R Z697 u30 30) u46 46)⟩,⟨Z1886,(R Z5259 u84 84),Z1886,Z1886⟩,⟨(R u113 Z2733 113),Z6091,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3436,Z7036,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3699,(R Z7255 u18 18),(R u1 Z42 1)⟩,⟨Z1063,(R (R Z4792 u86 86) u106 106),Z1063,Z1063⟩,⟨(R Z2134 u106 106),(R (R (R (R Z5544 u36 36) u90 90) u100 100) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2978,Z6287,Z2978,Z2978⟩⟩,⟨⟨Z267,Z3879,Z7647,Z267⟩,⟨Z1382,(R (R Z4976 u76 76) u90 90),Z1382,Z1382⟩,⟨(R u110 Z2377 110),(R (R (R Z5761 u36 36) u100 100) u106 106),(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨Z3124,Z6655,Z3124,Z3124⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4250 u84 84),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5111 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2573 113),Z5942,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3270 63),Z6876,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4522,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1934,(R (R Z5294 u84 84) u106 106),Z1934,Z1934⟩,⟨Z2775,Z6124,Z2775,Z2775⟩,⟨Z3506,Z7077,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3756,(R Z7290 u18 18),(R u1 Z92 1)⟩,⟨(R Z1151 u24 24),(R (R (R Z4861 u36 36) u100 100) u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2214,(R (R Z5588 u36 36) u100 100),Z2214,Z2214⟩,⟨(R u63 Z3024 63),Z6411,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z318 15),Z4000,Z7745,(R u15 Z318 15)⟩,⟨Z1404,(R Z5010 u76 76),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5777 u36 36) u100 100),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3198 u46 46),(R Z6714 u18 18),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4298 u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5155 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2632 113),Z5992,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3318,(R Z6908 u18 18),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z753 79),(R Z4593 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z1966 104),(R (R (R Z5363 u36 36) u86 86) u100 100),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u127 Z2837 127),(R Z6170 u18 18),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3553,Z7146,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z162,Z3799,Z7376,Z162⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z4918 u76 76),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2245,(R (R Z5664 u36 36) u100 100),Z2245,Z2245⟩,⟨Z3082,Z6535,Z3082,Z3082⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4052 u76 76),Z7842,(R u104 (R u88 Z389 88) 104)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5028 u76 76),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u110 (R u104 Z2494 104) 110),(R Z5801 u106 106),(R u110 (R u104 Z2494 104) 110),(R u110 (R u104 Z2494 104) 110)⟩,⟨(R u110 (R u94 Z3222 94) 110),(R Z6749 u18 18),(R u110 (R u94 Z3222 94) 110),(R u110 (R u94 Z3222 94) 110)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4388 u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1786 u36 36),(R (R Z5207 u84 84) u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2678,Z6032,Z2678,Z2678⟩,⟨Z3372,Z6981,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z788 79),(R Z4656 u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z2059 104),(R (R Z5399 u86 86) u106 106),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6204 u18 18),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3616,(R Z7180 u18 18),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3666,(R Z7226 u18 18),(R u65 Z27 65)⟩,⟨(R Z965 u84 84),(R Z4749 u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2099,(R Z5519 u90 90),Z2099,Z2099⟩,⟨(R u113 Z2943 113),Z6254,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3860,Z7588,(R u65 Z232 65)⟩,⟨Z1343,(R (R Z4948 u76 76) u86 86),Z1343,Z1343⟩,⟨(R Z2318 u46 46),Z5747,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3112,Z6584,Z3112,Z3112⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4192 u84 84) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),(R (R Z5059 u84 84) u90 90),(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨Z2541,(R Z5851 u106 106),Z2541,Z2541⟩,⟨(R u127 Z3257 127),Z6826,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u110 (R u94 Z707 94) 110),Z4468,(R u110 (R u94 Z707 94) 110),(R u110 (R u94 Z707 94) 110)⟩,⟨Z1896,(R (R (R Z5269 u36 36) u84 84) u100 100),Z1896,Z1896⟩,⟨(R u113 Z2744 113),Z6100,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3455,(R Z7041 u18 18),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3706,(R Z7263 u18 18),(R u65 Z64 65)⟩,⟨(R Z1072 u86 86),(R Z4817 u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2140,(R (R (R Z5549 u36 36) u90 90) u100 100),Z2140,Z2140⟩,⟨Z2989,Z6301,Z2989,Z2989⟩⟩,⟨⟨Z272,Z3885,Z7655,Z272⟩,⟨Z1392,(R Z4982 u76 76),Z1392,Z1392⟩,⟨(R u110 Z2384 110),(R (R Z5765 u36 36) u100 100),(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u63 Z3140 63),Z6667,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4262 u86 86),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R Z1629 u30 30),(R (R Z5138 u36 36) u100 100),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2577 113),(R Z5962 u18 18),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u63 Z3274 63),Z6889,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z736 15),(R (R Z4554 u36 36) u100 100),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u110 (R u104 Z1952 104) 110),(R Z5310 u84 84),(R u110 (R u104 Z1952 104) 110),(R u110 (R u104 Z1952 104) 110)⟩,⟨(R Z2801 u86 86),Z6136,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3525,Z7108,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3761,Z7322,(R u65 Z116 65)⟩,⟨(R u88 Z1158 88),(R (R Z4866 u36 36) u100 100),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2223,Z5603,Z2223,Z2223⟩,⟨(R u63 Z3037 63),Z6440,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4012 u36 36) u100 100),Z7758,(R u79 Z340 79)⟩,⟨Z1408,(R (R (R (R Z5014 u36 36) u76 76) u100 100) u106 106),Z1408,Z1408⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5781 u36 36) u100 100),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R (R Z3202 u30 30) u46 46),Z6723,(R (R Z3202 u30 30) u46 46),(R (R Z3202 u30 30) u46 46)⟩⟩,⟨⟨Z579,(R Z4306 u86 86),Z579,Z579⟩,⟨(R Z1734 u36 36),(R Z5175 u106 106),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2636 113),Z6000,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3323,(R Z6915 u18 18),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z759 15),Z4612,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1977,(R (R (R Z5374 u36 36) u86 86) u100 100),Z1977,Z1977⟩,⟨(R u127 Z2847 127),(R Z6182 u18 18),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3574,Z7158,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3816,Z7390,(R (R Z188 u76 76) u84 84)⟩,⟨Z1236,(R (R Z4926 u76 76) u84 84),Z1236,Z1236⟩,⟨Z2252,(R (R Z5708 u36 36) u100 100),Z2252,Z2252⟩,⟨Z3091,Z6540,Z3091,Z3091⟩⟩,⟨⟨(R u104 Z394 104),(R (R (R Z4084 u36 36) u76 76) u100 100),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R Z1471 u30 30),(R (R Z5036 u76 76) u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2524 49),Z5811,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3234 63),(R Z6756 u18 18),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4400 u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1791,(R (R (R Z5212 u36 36) u84 84) u100 100),Z1791,Z1791⟩,⟨(R (R Z2696 u84 84) u100 100),Z6040,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3393,Z6999,Z3393,Z3393⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4676,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2066 104),(R Z5412 u86 86),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6215 u18 18),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3620,(R Z7187 u18 18),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3639,(R Z7197 u18 18),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4710,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R Z2077 u100 100) 104),(R (R Z5464 u36 36) u100 100),(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,⟨(R u88 Z2903 88),(R Z6225 u18 18),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3827,Z7422,(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1273,(R (R Z4933 u76 76) u84 84),Z1273,Z1273⟩,⟨(R Z2263 u36 36),(R (R Z5713 u36 36) u100 100),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3097,Z6558,Z3097,Z3097⟩⟩,⟨⟨(R u1 Z408 1),(R Z4106 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u94 Z1482 94),(R (R Z5041 u76 76) u106 106),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2529 113),(R Z5820 u106 106),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3241 63),Z6767,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z676,(R Z4417 u90 90),Z676,Z676⟩,⟨(R Z1815 u100 100),(R (R Z5232 u84 84) u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2706 49),Z6064,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3412,Z7014,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3679,(R Z7233 u18 18),(R u65 Z32 65)⟩,⟨Z979,(R Z4761 u106 106),Z979,Z979⟩,⟨Z2108,(R Z5533 u90 90),Z2108,Z2108⟩,⟨(R u113 Z2955 113),Z6264,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z244,Z3868,Z7596,Z244⟩,⟨Z1369,(R (R Z4968 u76 76) u90 90),Z1369,Z1369⟩,⟨(R u110 Z2329 110),(R (R (R Z5754 u36 36) u100 100) u106 106),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨Z3117,Z6600,Z3117,Z3117⟩⟩,⟨⟨Z472,(R (R (R Z4216 u36 36) u84 84) u100 100),Z472,Z472⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5081 u86 86) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2547 49),Z5863,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3263 127),Z6846,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u110 Z715 110),Z4490,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1919,(R (R (R Z5275 u36 36) u84 84) u100 100),Z1919,Z1919⟩,⟨Z2761,Z6107,Z2761,Z2761⟩,⟨Z3463,(R Z7048 u18 18),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3729,(R Z7271 u18 18),(R u65 Z69 65)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z4825 u90 90),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2151,(R Z5563 u90 90),Z2151,Z2151⟩,⟨(R Z3013 u90 90),Z6331,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z299 u86 86),(R Z3976 u76 76),Z7677,(R Z299 u86 86)⟩,⟨Z1397,(R (R (R Z4992 u36 36) u76 76) u100 100),Z1397,Z1397⟩,⟨(R u110 (R Z2395 u106 106) 110),(R (R (R Z5770 u36 36) u100 100) u106 106),(R u110 (R Z2395 u106 106) 110),(R u110 (R Z2395 u106 106) 110)⟩,⟨(R u127 Z3162 127),Z6688,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4280 u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u88 Z1649 88),(R (R Z5148 u36 36) u100 100),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2597 49),Z5968,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3295 127),Z6899,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4564 u36 36) u100 100) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u110 Z1958 110),(R (R (R (R Z5330 u36 36) u86 86) u90 90) u100 100),(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨Z2806,Z6151,Z2806,Z2806⟩,⟨Z3534,Z7117,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3767,Z7340,(R u65 Z128 65)⟩,⟨Z1174,(R (R Z4905 u76 76) u86 86),Z1174,Z1174⟩,⟨Z2236,(R (R Z5613 u36 36) u100 100),Z2236,Z2236⟩,⟨(R u127 Z3051 127),Z6460,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z364,Z4028,Z7768,Z364⟩,⟨Z1413,(R (R (R Z5019 u36 36) u76 76) u100 100),Z1413,Z1413⟩,⟨(R (R Z2475 u40 40) u46 46),(R (R Z5787 u36 36) u100 100),(R (R Z2475 u40 40) u46 46),(R (R Z2475 u40 40) u46 46)⟩,⟨(R u110 (R u94 Z3213 94) 110),Z6733,(R u110 (R u94 Z3213 94) 110),(R u110 (R u94 Z3213 94) 110)⟩⟩,⟨⟨Z586,(R (R Z4332 u36 36) u100 100),Z586,Z586⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z5197 u84 84) u86 86),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨Z2660,Z6019,Z2660,Z2660⟩,⟨Z3328,Z6959,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z764 15),Z4634,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 Z2006 104),(R (R (R Z5379 u36 36) u86 86) u100 100),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2859,(R Z6195 u18 18),Z2859,Z2859⟩,⟨Z3591,Z7166,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,(R Z7217 u18 18),(R u65 Z20 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z4734 u76 76) u84 84),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R (R Z5471 u36 36) u100 100),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u49 Z2920 49),(R Z6230 u18 18),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3831,Z7433,(R u1 Z201 1)⟩,⟨(R Z1286 u90 90),(R (R (R Z4938 u76 76) u86 86) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),Z5721,(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨Z3105,Z6563,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z434 65),Z4140,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1493,(R Z5046 u76 76),Z1493,Z1493⟩,⟨(R u113 Z2533 113),(R Z5838 u106 106),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3249 127),Z6788,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z694 u30 30) u46 46),(R (R Z4432 u36 36) u100 100),(R (R Z694 u30 30) u46 46),(R (R Z694 u30 30) u46 46)⟩,⟨Z1874,(R Z5238 u84 84),Z1874,Z1874⟩,⟨(R u113 Z2727 113),Z6079,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3420,Z7029,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3686,(R Z7249 u18 18),(R u1 Z37 1)⟩,⟨Z1025,(R Z4773 u84 84),Z1025,Z1025⟩,⟨(R Z2130 u106 106),(R Z5540 u90 90),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2966,Z6282,Z2966,Z2966⟩⟩,⟨⟨Z261,Z3876,Z7632,Z261⟩,⟨Z1376,(R (R Z4973 u76 76) u90 90),Z1376,Z1376⟩,⟨Z2341,(R (R Z5758 u36 36) u100 100),Z2341,Z2341⟩,⟨Z3121,Z6623,Z3121,Z3121⟩⟩,⟨⟨Z481,(R Z4236 u84 84),Z481,Z481⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5105 u36 36) u90 90) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2570 113),Z5871,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3267 63),Z6862,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4512,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1924,(R Z5283 u84 84),Z1924,Z1924⟩,⟨Z2769,Z6120,Z2769,Z2769⟩,⟨Z3498,Z7056,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z88,Z3738,(R Z7284 u18 18),Z88⟩,⟨Z1142,Z4855,Z1142,Z1142⟩,⟨Z2191,(R Z5580 u90 90),Z2191,Z2191⟩,⟨(R (R Z3017 u90 90) u106 106),Z6404,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z314 15),(R Z3986 u86 86),Z7685,(R u15 Z314 15)⟩,⟨Z1401,(R Z5006 u76 76),Z1401,Z1401⟩,⟨(R u110 (R Z2399 u106 106) 110),(R (R Z5774 u36 36) u100 100),(R u110 (R Z2399 u106 106) 110),(R u110 (R Z2399 u106 106) 110)⟩,⟨Z3177,Z6711,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4288 u86 86) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5152 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2622 113),Z5984,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3299 127),(R Z6904 u18 18),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4578 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 Z1963 104),(R Z5346 u86 86),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u63 Z2826 63),Z6163,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3540,Z7135,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z149,Z3774,Z7361,Z149⟩,⟨(R u88 Z1218 88),(R Z4912 u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2241,(R Z5636 u106 106),Z2241,Z2241⟩,⟨Z3071,Z6484,Z3071,Z3071⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4040,Z7817,(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5024 u76 76),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2479 u40 40),(R Z5797 u106 106),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u110 (R u94 Z3219 94) 110),Z6746,(R u110 (R u94 Z3219 94) 110),(R u110 (R u94 Z3219 94) 110)⟩⟩,⟨⟨Z591,(R Z4374 u90 90),Z591,Z591⟩,⟨(R Z1763 u106 106),(R (R Z5204 u84 84) u86 86),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2671 u36 36),Z6027,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3355,Z6977,Z3355,Z3355⟩⟩,⟨⟨(R u15 Z768 15),Z4646,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z2013 104),(R Z5386 u86 86),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R Z2881 u24 24),(R Z6200 u18 18),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3613,(R Z7175 u18 18),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3661,(R Z7222 u18 18),(R u65 Z24 65)⟩,⟨Z940,(R (R Z4744 u76 76) u106 106),Z940,Z940⟩,⟨Z2089,(R (R (R Z5511 u36 36) u90 90) u100 100),Z2089,Z2089⟩,⟨(R u49 Z2930 49),Z6244,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3848,Z7573,(R u1 Z213 1)⟩,⟨Z1298,(R (R Z4943 u76 76) u86 86),Z1298,Z1298⟩,⟨(R (R (R Z2294 u76 76) u100 100) u106 106),(R Z5736 u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106)⟩,⟨Z3109,Z6579,Z3109,Z3109⟩⟩,⟨⟨(R u65 Z446 65),Z4168,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 Z1536 94),(R Z5054 u76 76),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2537 113),(R Z5847 u106 106),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3253 127),Z6819,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z702,(R Z4444 u106 106),Z702,Z702⟩,⟨Z1892,(R Z5264 u84 84),Z1892,Z1892⟩,⟨(R u113 Z2738 113),Z6092,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3437,(R Z7037 u18 18),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3701,(R Z7256 u18 18),(R u1 Z44 1)⟩,⟨Z1065,(R Z4799 u90 90),Z1065,Z1065⟩,⟨Z2135,(R (R (R Z5545 u36 36) u90 90) u100 100),Z2135,Z2135⟩,⟨Z2981,Z6290,Z2981,Z2981⟩⟩,⟨⟨Z268,Z3880,Z7649,Z268⟩,⟨Z1388,(R (R Z4977 u76 76) u90 90),Z1388,Z1388⟩,⟨(R u110 Z2378 110),(R (R Z5762 u36 36) u100 100),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u63 Z3127 63),Z6656,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4252 u84 84),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1606,(R Z5112 u90 90),Z1606,Z1606⟩,⟨(R u113 Z2574 113),Z5955,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u63 Z3271 63),Z6877,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4525 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1943,(R Z5299 u84 84),Z1943,Z1943⟩,⟨Z2776,Z6131,Z2776,Z2776⟩,⟨Z3517,Z7081,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3758,(R Z7291 u18 18),(R u1 Z100 1)⟩,⟨(R Z1153 u24 24),(R (R Z4862 u36 36) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2217,Z5589,Z2217,Z2217⟩,⟨(R u63 Z3025 63),Z6412,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4002,Z7747,(R u15 Z320 15)⟩,⟨Z1405,(R Z5011 u76 76),Z1405,Z1405⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5778 u36 36) u100 100),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3199 u30 30),Z6715,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z567,(R Z4300 u86 86),Z567,Z567⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5158 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2633 113),Z5995,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3319,(R Z6909 u18 18),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z754 79),(R Z4596 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u110 Z1967 110),(R Z5364 u86 86),(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u127 Z2840 127),(R Z6172 u18 18),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3559,Z7147,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3800,Z7385,(R Z163 u36 36)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4919 u76 76),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2246,(R (R Z5668 u36 36) u100 100),Z2246,Z2246⟩,⟨Z3085,Z6536,Z3085,Z3085⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4058 u76 76) u86 86),Z7846,(R u88 Z391 88)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5029 u76 76) u106 106),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u110 (R u104 Z2495 104) 110),Z5803,(R u110 (R u104 Z2495 104) 110),(R u110 (R u104 Z2495 104) 110)⟩,⟨(R u110 (R u94 Z3223 94) 110),(R Z6751 u18 18),(R u110 (R u94 Z3223 94) 110),(R u110 (R u94 Z3223 94) 110)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4390 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1787 u36 36),(R (R Z5208 u84 84) u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2684,(R Z6034 u18 18),Z2684,Z2684⟩,⟨Z3375,Z6993,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z792 79),(R Z4657 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 Z2060 104),(R (R Z5401 u86 86) u106 106),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6210 u18 18),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3617,(R Z7183 u18 18),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3668,(R Z7228 u18 18),(R u65 Z28 65)⟩,⟨(R Z966 u84 84),(R Z4751 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2102,(R (R (R Z5522 u36 36) u90 90) u100 100),Z2102,Z2102⟩,⟨(R u113 Z2946 113),Z6255,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3861,Z7589,(R u65 Z233 65)⟩,⟨Z1344,(R (R Z4950 u76 76) u86 86),Z1344,Z1344⟩,⟨(R Z2319 u46 46),Z5748,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3113,Z6591,Z3113,Z3113⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4200 u84 84) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u94 (R Z1549 u90 90) 94),(R (R (R Z5063 u36 36) u84 84) u100 100),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u49 Z2542 49),Z5853,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3258 127),Z6827,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u110 Z710 110),Z4470,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1897,(R (R (R (R Z5270 u36 36) u84 84) u100 100) u106 106),Z1897,Z1897⟩,⟨(R u113 Z2745 113),(R Z6102 u18 18),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3456,(R Z7043 u18 18),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,(R Z7264 u18 18),(R u65 Z65 65)⟩,⟨(R Z1074 u86 86),(R Z4818 u90 90),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2144,(R (R (R Z5550 u36 36) u90 90) u100 100),Z2144,Z2144⟩,⟨Z2990,Z6310,Z2990,Z2990⟩⟩,⟨⟨(R Z294 u86 86),Z3886,Z7662,(R Z294 u86 86)⟩,⟨Z1393,(R Z4985 u76 76),Z1393,Z1393⟩,⟨(R u110 Z2388 110),(R (R Z5766 u36 36) u100 100),(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨(R u127 Z3151 127),Z6672,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z4268 u86 86),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5141 u106 106),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2593,(R Z5963 u18 18),Z2593,Z2593⟩,⟨(R u127 Z3291 127),Z6891,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z4556 u36 36) u100 100),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u104 Z1953 104),(R Z5311 u84 84),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R Z2802 u86 86),Z6139,(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3527,Z7112,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,Z7329,(R u65 Z117 65)⟩,⟨(R u88 Z1159 88),(R (R Z4867 u36 36) u100 100),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2224,Z5604,Z2224,Z2224⟩,⟨Z3042,Z6444,Z3042,Z3042⟩⟩,⟨⟨(R u79 Z346 79),Z4016,Z7761,(R u79 Z346 79)⟩,⟨Z1409,(R (R (R Z5015 u36 36) u76 76) u100 100),Z1409,Z1409⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5783 u36 36) u100 100),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R (R Z3203 u30 30) u46 46),Z6726,(R (R Z3203 u30 30) u46 46),(R (R Z3203 u30 30) u46 46)⟩⟩,⟨⟨Z580,(R Z4312 u86 86),Z580,Z580⟩,⟨(R Z1735 u36 36),Z5183,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2645,Z6007,Z2645,Z2645⟩,⟨Z3324,(R Z6916 u18 18),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z760 15),Z4620,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1990,(R (R (R (R Z5375 u36 36) u86 86) u100 100) u106 106),Z1990,Z1990⟩,⟨(R u127 Z2849 127),(R Z6184 u18 18),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3575,Z7161,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3817,Z7395,(R (R Z189 u76 76) u100 100)⟩,⟨Z1251,(R (R (R (R Z4927 u36 36) u76 76) u84 84) u100 100),Z1251,Z1251⟩,⟨Z2254,(R (R Z5709 u36 36) u100 100),Z2254,Z2254⟩,⟨Z3093,Z6547,Z3093,Z3093⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4086 u76 76),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u94 Z1478 94),(R (R Z5037 u76 76) u106 106),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2525 113),Z5812,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3235 63),(R Z6759 u18 18),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4404 u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1808,(R (R (R (R Z5225 u36 36) u84 84) u90 90) u100 100),Z1808,Z1808⟩,⟨(R (R Z2697 u84 84) u100 100),Z6052,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3394,Z7000,Z3394,Z3394⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4680,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2070 104),(R Z5413 u86 86),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u104 Z2897 104),(R Z6216 u18 18),(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3632,(R Z7189 u18 18),Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26884 ok26884)
