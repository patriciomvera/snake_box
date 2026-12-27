import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s31348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249050849) (lf 107764756480008) (lf 57349)) (node (lf 188431) (lf 878301994572759086) (lf 1044942878038360120) (lf 188431)) (node (lf 17181376672) (lf 8043744272225569259548) (lf 17181376672) (lf 17181376672)) (node (lf 15101206689) (lf 1135024762163953750) (lf 15101206689) (lf 15101206689))) (node (node (lf 9597722763) (lf 3244331) (lf 7674674273965792755724) (lf 9597722763)) (node (lf 8486322024707362447522) (lf 113262784806990) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 100949364644900102929432590) (lf 783720897994670124) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 108807751456828358694338600) (lf 909808494965243924) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 936836693155233932) (lf 3490135) (lf 8117459186528457113620) (lf 936836693155233932)) (node (lf 95119232770189) (lf 783705507516235792) (lf 95119232770189) (lf 95119232770189)) (node (lf 8929206032956583854226) (lf 117659958689846) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16309182643) (lf 107764488331320) (lf 16309182643) (lf 16309182643))) (node (node (lf 10330320810210796666888) (lf 13087408144) (lf 9002956954059747770404) (lf 10330320810210796666888)) (node (lf 1515577) (lf 102264782405656) (lf 1515577) (lf 1515577)) (node (lf 138003407790235) (lf 113257214492744) (lf 138003407790235) (lf 138003407790235)) (node (lf 8389615675) (lf 107761534861320) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1335435) (lf 3211529) (lf 945870276460675080) (lf 1335435)) (node (lf 2214830097) (lf 1597516) (lf 8560280145480326545468) (lf 2214830097)) (node (lf 98531217821735768226848834) (lf 774711502401011752) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1892547) (lf 122607894986760) (lf 1892547) (lf 1892547))) (node (node (lf 42333143965709) (lf 3424567) (lf 8117477196528920117260) (lf 42333143965709)) (node (lf 26940786647049) (lf 6198790635077291409424) (lf 26940786647049) (lf 26940786647049)) (node (lf 1712209) (lf 94563100852268) (lf 1712209) (lf 1712209)) (node (lf 1925291) (lf 1004411579561197604) (lf 1925291) (lf 1925291))) (node (node (lf 12013756563) (lf 3490145) (lf 747687701318516772) (lf 12013756563)) (node (lf 91277957943849737030778894) (lf 1008885487811231760) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14832803989) (lf 15033172040) (lf 14832803989) (lf 14832803989)) (node (lf 139104664461525) (lf 122609506746448) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10537361547) (lf 878304192119652376) (lf 8560226090190170095654) (lf 10537361547)) (node (lf 1116994424628641944) (lf 1134990677303197720) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 68725718605853) (lf 963883575726948428) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329235005) (lf 1044916484389896200) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 13221666949) (lf 3195157) (lf 9002677717688710758412) (lf 13221666949)) (node (lf 319523) (lf 16913031292) (lf 1044956072983199836) (lf 319523)) (node (lf 57729796874249) (lf 119858042454056) (lf 57729796874249) (lf 57729796874249)) (node (lf 2007269) (lf 1004392886252634124) (lf 2007269) (lf 2007269))) (node (node (lf 774704907278172292) (lf 3260743) (lf 9002749779680795328532) (lf 774704907278172292)) (node (lf 127554691580068) (lf 7822122127965194256400) (lf 127554691580068) (lf 127554691580068)) (node (lf 62127843418129) (lf 8265069181109560524844) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584211047) (lf 1004413778718703654) (lf 7584211047) (lf 7584211047))) (node (node (lf 117108257235091) (lf 3506545) (lf 945846087204601892) (lf 117108257235091)) (node (lf 26941055115281) (lf 1008885488885170192) (lf 26941055115281) (lf 26941055115281)) (node (lf 14430134423) (lf 123159530176596) (lf 14430134423) (lf 14430134423)) (node (lf 16577880247) (lf 1004417079669555274) (lf 16577880247) (lf 16577880247))) (node (node (lf 33537319477261) (lf 89620667236380) (lf 1044936275599491120) (lf 33537319477261)) (node (lf 138001260109979) (lf 8264916049926136627228) (lf 138001260109979) (lf 138001260109979)) (node (lf 123709890977949) (lf 119854284357708) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980549853) (lf 828753594659684360) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 40133852209159) (lf 3440927) (lf 765688905688498188) (lf 40133852209159)) (node (lf 1026915284316102818) (lf 13087146056) (lf 9003002014245277368400) (lf 1026915284316102818)) (node (lf 1053962173398212802) (lf 981877083783921704) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15638257831) (lf 1004423672578670604) (lf 15638257831) (lf 15638257831))) (node (node (lf 13892706439) (lf 3440975) (lf 882806691966943252) (lf 13892706439)) (node (lf 8633913991695816810658) (lf 756683909751963664) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 50033618231379) (lf 123156980039726) (lf 50033618231379) (lf 50033618231379)) (node (lf 13577380161131920359472) (lf 13154115632) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 5838659603) (lf 3416479) (lf 936856485639094308) (lf 5838659603)) (node (lf 1499191) (lf 7895963151853741735960) (lf 1499191) (lf 1499191)) (node (lf 123159665344664) (lf 138555109113976) (lf 123159665344664) (lf 123159665344664)) (node (lf 136905775456441) (lf 1044957723190165586) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 121506572181645) (lf 92369916395560) (lf 1098992666072973360) (lf 121506572181645)) (node (lf 139100906021037) (lf 85767007830044) (lf 139100906021037) (lf 139100906021037)) (node (lf 778327) (lf 8265123242996786741326) (lf 778327) (lf 778327)) (node (lf 2105567) (lf 103358119936008) (lf 2105567) (lf 2105567))))) (node (node (node (node (lf 286739) (lf 2105569) (lf 1098981670956531720) (lf 286739)) (node (lf 1319063) (lf 927848737299611694) (lf 9002947957855609290808) (lf 1319063)) (node (lf 1614019) (lf 9298140883638609985564) (lf 1614019) (lf 1614019)) (node (lf 942181) (lf 1135030259722092640) (lf 942181) (lf 942181))) (node (node (lf 11476787339) (lf 3457325) (lf 9002839847275296391180) (lf 11476787339)) (node (lf 1384489) (lf 116561319690324) (lf 1384489) (lf 1384489)) (node (lf 131405666967751) (lf 783720900679024684) (lf 131405666967751) (lf 131405666967751)) (node (lf 1117020816129425576) (lf 990873288056496148) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1812111379) (lf 3473755) (lf 7748542319452104507412) (lf 1812111379)) (node (lf 11611234445) (lf 9664299024) (lf 11611234445) (lf 11611234445)) (node (lf 51132995624981) (lf 136351656640566) (lf 51132995624981) (lf 51132995624981)) (node (lf 112434676557187077582389332) (lf 107764756766780) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12416393367) (lf 927831143100301328) (lf 828753594659766310) (lf 12416393367)) (node (lf 66524279021593) (lf 119856968712216) (lf 66524279021593) (lf 66524279021593)) (node (lf 9224371956933029609626) (lf 116555749425224) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599003) (lf 1044912086343319560) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 7158066364012550996100) (lf 3178765) (lf 1044950569250865160) (lf 7158066364012550996100)) (node (lf 6509830161) (lf 14362894422) (lf 990900782826750022) (lf 6509830161)) (node (lf 98531217821735768159698950) (lf 6715398561528040243240) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925283) (lf 111057050353672) (lf 1925283) (lf 1925283))) (node (node (lf 81000834017446539126980612) (lf 3277113) (lf 8117513225325939146764) (lf 81000834017446539126980612)) (node (lf 57727112224777) (lf 6715299469142098378768) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535523155985) (lf 1008900880974020652) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846250155) (lf 990882084351082532) (lf 16846250155) (lf 16846250155))) (node (node (lf 1220629) (lf 3260771) (lf 7748380198661611896868) (lf 1220629)) (node (lf 131403384938639) (lf 1008885487811264528) (lf 131403384938639) (lf 131403384938639)) (node (lf 134705007206597) (lf 13825065036) (lf 134705007206597) (lf 134705007206597)) (node (lf 1117027414004498644) (lf 122610312052828) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 14698111123) (lf 927848735823216664) (lf 936842186350526506) (lf 14698111123)) (node (lf 67623924949019) (lf 981868289167409176) (lf 67623924949019) (lf 67623924949019)) (node (lf 68725987057741) (lf 1117005965339246668) (lf 68725987057741) (lf 68725987057741)) (node (lf 14020102025499227422780) (lf 90163174998024) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 1006706695) (lf 3375385) (lf 6936714439023520940044) (lf 1006706695)) (node (lf 1368227) (lf 963877534855512118) (lf 8117513257211776352326) (lf 1368227)) (node (lf 1663051) (lf 138549740404776) (lf 1663051) (lf 1663051)) (node (lf 16443547813) (lf 76972189679628) (lf 16443547813) (lf 16443547813))) (node (node (lf 3154255887) (lf 3457353) (lf 8117333085738890510356) (lf 3154255887)) (node (lf 1400875) (lf 9150287701274697891856) (lf 1400875) (lf 1400875)) (node (lf 62128917192721) (lf 8265105209906579554348) (lf 62128917192721) (lf 62128917192721)) (node (lf 7449731119) (lf 1098969576328912934) (lf 7449731119) (lf 7449731119))) (node (node (lf 117108257235077) (lf 3277173) (lf 7748434241857140441124) (lf 117108257235077)) (node (lf 11215841098488869093392) (lf 6346382606463792283672) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9076798001593970114710) (lf 123159664394326) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9150697582724241866934) (lf 1044946171204460618) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 51131384569869) (lf 963877533110681628) (lf 111063828348976) (lf 51131384569869)) (node (lf 1126003273486385306) (lf 783712102170083356) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 139103322218709) (lf 1135030259721961548) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445872513900345000124) (lf 990883183660941320) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 40134926016521) (lf 3178789) (lf 7674611223571009454092) (lf 40134926016521)) (node (lf 1368103) (lf 119857706909772) (lf 9003056064037875679324) (lf 1368103)) (node (lf 8634058124478159274122) (lf 1134999473396219944) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577781927) (lf 738671709124853780) (lf 16577781927) (lf 16577781927))) (node (node (lf 26939175837705) (lf 3244369) (lf 7305757411287486660628) (lf 26939175837705)) (node (lf 1417261) (lf 94567664025616) (lf 1417261) (lf 1417261)) (node (lf 102158438020455122562727954) (lf 837765193034842158) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679251) (lf 114354578513968) (lf 7852679251) (lf 7852679251))) (node (node (lf 12282175639) (lf 3539325) (lf 8560181053094384680996) (lf 12282175639)) (node (lf 93696104730989123407757334) (lf 774702703623634968) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 136354475966616) (lf 981886979388571706) (lf 136354475966616) (lf 136354475966616)) (node (lf 141303956283577) (lf 1044957723861254236) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 8117288054694580748428) (lf 13087637548) (lf 1098999263142838320) (lf 8117288054694580748428)) (node (lf 16980091037) (lf 1008892084880998428) (lf 16980091037) (lf 16980091037)) (node (lf 1827031) (lf 9298167932724164952142) (lf 1827031) (lf 1827031)) (node (lf 2023663) (lf 120952453464072) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 1204357) (lf 3260675) (lf 120959433146376) (lf 1204357)) (node (lf 1269903) (lf 107214061568046) (lf 891820490975920188) (lf 1269903)) (node (lf 125358554259650) (lf 6862963506918730334248) (lf 125358554259650) (lf 125358554259650)) (node (lf 106994141370981130044981282) (lf 122608834625599) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624500363) (lf 3244337) (lf 9002857861673805905932) (lf 13624500363)) (node (lf 57727112241189) (lf 1117010368419266646) (lf 57727112241189) (lf 57727112241189)) (node (lf 113813078204559) (lf 11543347244) (lf 113813078204559) (lf 113813078204559)) (node (lf 136355080077480) (lf 1044957719029415956) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 3422773267) (lf 3277149) (lf 8117504222524730900500) (lf 3422773267)) (node (lf 12684992653) (lf 123154966773776) (lf 12684992653) (lf 12684992653)) (node (lf 14295916741) (lf 123157785346106) (lf 14295916741) (lf 14295916741)) (node (lf 13724936101522781798484) (lf 1004418178241675324) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 828750302635278484) (lf 1008895936393117712) (lf 8560118003799113007142) (lf 828750302635278484)) (node (lf 12416639145) (lf 138548666662936) (lf 12416639145) (lf 12416639145)) (node (lf 53332555817037) (lf 1117010363385823304) (lf 53332555817037) (lf 53332555817037)) (node (lf 16846250203) (lf 81367081844744) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 2483101701) (lf 3293453) (lf 6051198665889813790732) (lf 2483101701)) (node (lf 15100813469) (lf 1335408) (lf 990902981850005578) (lf 15100813469)) (node (lf 1035945575865442498) (lf 9150368779262130241576) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1876069) (lf 120952655151112) (lf 1876069) (lf 1876069))) (node (node (lf 86321394720901) (lf 3522875) (lf 9003001976861882023948) (lf 86321394720901)) (node (lf 57728185999369) (lf 8043465042451602014224) (lf 57728185999369) (lf 57728185999369)) (node (lf 62128917192783) (lf 954857684640301100) (lf 62128917192783) (lf 62128917192783)) (node (lf 16913350884) (lf 1098968476817285156) (lf 16913350884) (lf 16913350884))) (node (node (lf 46731190542357) (lf 3211625) (lf 882798996459175972) (lf 46731190542357)) (node (lf 130853629116558) (lf 7896161305839299887120) (lf 130853629116558) (lf 130853629116558)) (node (lf 9003002017000365523092) (lf 15033172044) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147479) (lf 134155385471092) (lf 8121147479) (lf 8121147479))) (node (node (lf 8043618171440365453450) (lf 1008913529116033048) (lf 7674692304856976687146) (lf 8043618171440365453450)) (node (lf 103916399648939) (lf 92369446043676) (lf 103916399648939) (lf 103916399648939)) (node (lf 51132995575837) (lf 1008922871206674508) (lf 51132995575837) (lf 51132995575837)) (node (lf 139105067245757) (lf 909817289648668680) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 4765048839) (lf 3490073) (lf 7748371178268217606156) (lf 4765048839)) (node (lf 10773096719422698307588) (lf 13086851144) (lf 8117504252211544850506) (lf 10773096719422698307588)) (node (lf 50033081278475) (lf 92364077596712) (lf 50033081278475) (lf 50033081278475)) (node (lf 7986815079) (lf 891789698409218060) (lf 7986815079) (lf 7986815079))) (node (node (lf 5301985295) (lf 3260747) (lf 107762072027156) (lf 5301985295)) (node (lf 90068884532266470469812234) (lf 92368640737296) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 123709085573265) (lf 1008900882047959084) (lf 123709085573265) (lf 123709085573265)) (node (lf 16040911023) (lf 107763548807210) (lf 16040911023) (lf 16040911023))) (node (node (lf 954848893111279762) (lf 3375481) (lf 8117396144929766834212) (lf 954848893111279762)) (node (lf 11289920813158002606098) (lf 8264843990133075312664) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16711950551) (lf 123159932829786) (lf 16711950551) (lf 16711950551)) (node (lf 66528306077753) (lf 1004418179583852624) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85837127663781805736280076) (lf 107212853608476) (lf 127556503011376) (lf 85837127663781805736280076)) (node (lf 68723570860077) (lf 116558702215196) (lf 68723570860077) (lf 68723570860077)) (node (lf 1008927827197329564) (lf 7896161339924160348238) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1007727) (lf 828755793682972680) (lf 1007727) (lf 1007727)))) (node (node (node (lf 79791760605869319544422404) (lf 3309861) (lf 846753699786522636) (lf 79791760605869319544422404)) (node (lf 88859811120682653817520134) (lf 10939662412) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132727140365) (lf 9150539916047970631720) (lf 51132727140365) (lf 51132727140365)) (node (lf 62129454243913) (lf 1004396185324437524) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 44533509398537) (lf 3227987) (lf 8560136008302017871892) (lf 44533509398537)) (node (lf 24741897609229) (lf 7600833256674315042832) (lf 24741897609229) (lf 24741897609229)) (node (lf 133605361361107) (lf 1008901980485648430) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577896691) (lf 127550328922160) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159239) (lf 3441023) (lf 8560199067492894195748) (lf 12282159239)) (node (lf 135802102669491) (lf 9150359763266782461976) (lf 135802102669491) (lf 135802102669491)) (node (lf 67626072629275) (lf 119852807848008) (lf 67626072629275) (lf 67626072629275)) (node (lf 17249018089) (lf 1099005867393450088) (lf 17249018089) (lf 17249018089))) (node (node (lf 8117414157133615890572) (lf 981891932693938220) (lf 8117504239017405317170) (lf 8117414157133615890572)) (node (lf 516143) (lf 963856087936237596) (lf 516143) (lf 516143)) (node (lf 12986944728738600452128) (lf 981901274516242516) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2105473) (lf 990889780730806280) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1204359) (lf 3326211) (lf 990900775847247880) (lf 1204359)) (node (lf 1826959) (lf 13087752250) (lf 7674737350748855124028) (lf 1826959)) (node (lf 1026937276495052932) (lf 7822194198753371848744) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1876163) (lf 122605478772744) (lf 1876163) (lf 1876163))) (node (node (lf 42333143932939) (lf 3277107) (lf 990899679557025804) (lf 42333143932939)) (node (lf 31338833174537) (lf 123158389456992) (lf 31338833174537) (lf 31338833174537)) (node (lf 8191291231262545068174) (lf 136350985551916) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7181262891) (lf 90166329212964) (lf 7181262891) (lf 7181262891))) (node (node (lf 12013707411) (lf 3375457) (lf 9002956945263654748180) (lf 12013707411)) (node (lf 26941189316623) (lf 819734304535265296) (lf 26941189316623) (lf 26941189316623)) (node (lf 134704470319301) (lf 13825065032) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664576213) (lf 122608835657798) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3959660571) (lf 774708756306296856) (lf 909834888009039910) (lf 3959660571)) (node (lf 136901614297257) (lf 83570400493592) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725718605909) (lf 1117012562409111624) (lf 68725718605909) (lf 68725718605909)) (node (lf 2072701) (lf 891794094777597960) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10000375941) (lf 3457297) (lf 7674512144379207122956) (lf 10000375941)) (node (lf 1319057) (lf 16644333688) (lf 1044949475913433168) (lf 1319057)) (node (lf 8486466157489704943750) (lf 11274911784) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908965) (lf 134155384815624) (lf 1908965) (lf 1908965))) (node (node (lf 6346382602072256233604) (lf 3547567) (lf 7674584206371291693076) (lf 6346382602072256233604)) (node (lf 128105521160359) (lf 6346382602065745772560) (lf 128105521160359) (lf 128105521160359)) (node (lf 62127843418185) (lf 1116987273641558060) (lf 62127843418185) (lf 62127843418185)) (node (lf 138554170441900) (lf 1004406082137194534) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 10182981044251920580612) (lf 3408241) (lf 828752495148138532) (lf 10182981044251920580612)) (node (lf 62125695688749) (lf 9298122862643030704144) (lf 62125695688749) (lf 62125695688749)) (node (lf 12618104422856248672278) (lf 116562057658446) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130791) (lf 1004423676470984774) (lf 16712130791) (lf 16712130791))) (node (node (lf 33537051025421) (lf 878297595318222876) (lf 936846584397054000) (lf 33537051025421)) (node (lf 138001394393259) (lf 94568469331996) (lf 138001394393259) (lf 138001394393259)) (node (lf 105180088500219139439820828) (lf 1008923970718318668) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 141304224719069) (lf 1044925280483049480) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 13355901063) (lf 3473693) (lf 882796795825274892) (lf 13355901063)) (node (lf 10773348923200854310916) (lf 117660831105096) (lf 9003056054142271029322) (lf 10773348923200854310916)) (node (lf 99740291233316286277107722) (lf 92366493515816) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 6912794663) (lf 1004417075508805644) (lf 6912794663) (lf 6912794663))) (node (node (lf 13892722831) (lf 3457357) (lf 990873288056373268) (lf 13892722831)) (node (lf 102815948431499) (lf 756683907336044560) (lf 102815948431499) (lf 102815948431499)) (node (lf 123159329751184) (lf 102266258800686) (lf 123159329751184) (lf 123159329751184)) (node (lf 13577380161132323209296) (lf 1004423674591936554) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1237015) (lf 3187075) (lf 7674692301558441803812) (lf 1237015)) (node (lf 1089973376620322978) (lf 92369177608216) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 15101239449) (lf 136354475212896) (lf 15101239449) (lf 15101239449)) (node (lf 136905775554793) (lf 990907372917112895) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 121508719730843) (lf 837761900606865448) (lf 945866977925742640) (lf 121508719730843)) (node (lf 12685107373) (lf 10469900316) (lf 12685107373) (lf 12685107373)) (node (lf 1135030266232471708) (lf 8265105228598277226574) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 115457138689183988937637950) (lf 1044928579017981960) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 5033271307) (lf 3309863) (lf 990868890009862156) (lf 5033271307)) (node (lf 100616656707719) (lf 981897981551394894) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535523139655) (lf 1116985074618597416) (lf 44535523139655) (lf 44535523139655)) (node (lf 66528037642281) (lf 1004406080929234964) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 114908697059469) (lf 3359063) (lf 945863683820109844) (lf 114908697059469)) (node (lf 33538124849165) (lf 774698308261478416) (lf 33538124849165) (lf 33538124849165)) (node (lf 133605092909203) (lf 102266795671606) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880275) (lf 122608701292594) (lf 16577880275) (lf 16577880275))) (node (node (lf 1253401) (lf 878285499884830736) (lf 8560226089090658467876) (lf 1253401)) (node (lf 828762948696850582) (lf 8264925054926368129048) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 138003542139083) (lf 954876376337989704) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445854497302812360888) (lf 765688905285599240) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 778273) (lf 11677319203) (lf 891820490707484728) (lf 778273)) (node (lf 12617973920) (lf 1116978477548535836) (lf 12617973920) (lf 12617973920)) (node (lf 15101305041) (lf 8265123247394833252438) (lf 15101305041) (lf 15101305041)) (node (lf 8658034801) (lf 936849882931986440) (lf 8658034801) (lf 8658034801)))))) (node (node (node (node (node (lf 155653) (lf 2105597) (lf 936852081955274760) (lf 155653)) (node (lf 778263) (lf 878304193596047406) (lf 8117459206319666413624) (lf 778263)) (node (lf 581699) (lf 8265105201110486532124) (lf 581699) (lf 581699)) (node (lf 9445746397716005126304) (lf 1008926170815397978) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 10403029131) (lf 3309867) (lf 7748461250260765179916) (lf 10403029131)) (node (lf 8486285992611741450374) (lf 981901280086278228) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912858300615) (lf 783720898263105580) (lf 114912858300615) (lf 114912858300615)) (node (lf 136904835915945) (lf 1004413777510744084) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 114359947894926) (lf 3539287) (lf 8560181044298291658772) (lf 114359947894926)) (node (lf 11611234469) (lf 100065222246416) (lf 11611234469) (lf 11611234469)) (node (lf 8929206034056095482002) (lf 119858981978166) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9224480056519836713138) (lf 122608701341752) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330428900450345598996) (lf 878301992559493136) (lf 8560280132286187012132) (lf 10330428900450345598996)) (node (lf 31339772715033) (lf 10201137176) (lf 31339772715033) (lf 31339772715033)) (node (lf 9224371956933029675210) (lf 963886874261880904) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255135803) (lf 936825693675814920) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1597579) (lf 3260681) (lf 990906273405468680) (lf 1597579)) (node (lf 6509830173) (lf 13826023502) (lf 9003002003250161090620) (lf 6509830173)) (node (lf 98530627489893313900199942) (lf 9150359772062875484200) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892515) (lf 13154115592) (lf 1892515) (lf 1892515))) (node (node (lf 42334217707533) (lf 3506487) (lf 7748569336651822268428) (lf 42334217707533)) (node (lf 57727649128485) (lf 6346364587667236257808) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535523156041) (lf 927836086473392172) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040943819) (lf 909817291058266148) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161240211) (lf 3514795) (lf 6789149506826970382372) (lf 14161240211)) (node (lf 96218744414351) (lf 79172353982480) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443416773) (lf 917576) (lf 16443416773) (lf 16443416773)) (node (lf 9298276040563618513108) (lf 115461875032146) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12550643867) (lf 107212584845336) (lf 8117513239619590307878) (lf 12550643867)) (node (lf 1531963) (lf 8043708241229526974488) (lf 1531963) (lf 1531963)) (node (lf 53332555767885) (lf 981897974504865868) (lf 53332555767885) (lf 53332555767885)) (node (lf 14020102025499227619420) (lf 1098959680723648520) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 13221798021) (lf 3277077) (lf 6272631652368769122316) (lf 13221798021)) (node (lf 352291) (lf 107214598111286) (lf 1098999268511744092) (lf 352291)) (node (lf 1477237857751474246) (lf 123156577386536) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 1876165) (lf 747674510333100044) (lf 1876165) (lf 1876165))) (node (node (lf 774704907479523460) (lf 3342663) (lf 8117315071340380995604) (lf 774704907479523460)) (node (lf 1044936279962468516) (lf 7895909104260166680592) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 62128917192777) (lf 927836088755142700) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584211023) (lf 1004417077253636134) (lf 7584211023) (lf 7584211023))) (node (node (lf 117108525670547) (lf 3539313) (lf 990882084149395492) (lf 117108525670547)) (node (lf 62125695672361) (lf 9298167898639304491024) (lf 62125695672361) (lf 62125695672361)) (node (lf 16577650887) (lf 14227996756) (lf 16577650887) (lf 16577650887)) (node (lf 16577781975) (lf 945866978798223434) (lf 16577781975) (lf 16577781975))) (node (node (lf 33537050976269) (lf 107212853280796) (lf 936852081955274800) (lf 33537050976269)) (node (lf 846779546229620890) (lf 9297933718055750565916) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 139103053766869) (lf 1117012562409111628) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980549821) (lf 846767993437601800) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 13745036271621) (lf 3473695) (lf 6936741460621285212172) (lf 13745036271621)) (node (lf 8412490009117514285188) (lf 113262784528460) (lf 8560280157574954451026) (lf 8412490009117514285188)) (node (lf 981897982089117834) (lf 1008898681950797864) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911047) (lf 1044912086343999500) (lf 16040911047) (lf 16040911047))) (node (node (lf 13892968591) (lf 3457359) (lf 7453313349478921994260) (lf 13892968591)) (node (lf 8633859947400709554314) (lf 9150341744470226436112) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102158438020456222141603906) (lf 11677859886) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1990771) (lf 14966882352) (lf 1990771) (lf 1990771))) (node (node (lf 5838921751) (lf 3441021) (lf 990899681167638564) (lf 5838921751)) (node (lf 31339772796967) (lf 9150341748868272947224) (lf 31339772796967) (lf 31339772796967)) (node (lf 1117015867253227672) (lf 100063074910262) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16712130745) (lf 1098993765584724050) (lf 16712130745) (lf 16712130745))) (node (node (lf 121508719730837) (lf 1134999476013858856) (lf 990907372917112880) (lf 121508719730837)) (node (lf 139100906021021) (lf 927827290380369948) (lf 139100906021021) (lf 139100906021021)) (node (lf 778319) (lf 9150566958536455831630) (lf 778319) (lf 778319)) (node (lf 2056439) (lf 13153730568) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162371) (lf 108864805060616) (lf 77978150488493595035746308)) (node (lf 1319055) (lf 963877534318641198) (lf 8117513249515194957880) (lf 1319055)) (node (lf 1630403) (lf 6420241649148895789096) (lf 1630403) (lf 1630403)) (node (lf 876647) (lf 1135043453861691504) (lf 876647) (lf 876647))) (node (node (lf 13624270987) (lf 3359023) (lf 882808890453360652) (lf 13624270987)) (node (lf 26940786663461) (lf 981902379597906006) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912858267791) (lf 9150368781461153497132) (lf 114912858267791) (lf 114912858267791)) (node (lf 128108541542568) (lf 990873288258060308) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 3422724115) (lf 3490139) (lf 8117477200926966628372) (lf 3422724115)) (node (lf 103915460010125) (lf 113259361976336) (lf 103915460010125) (lf 103915460010125)) (node (lf 64327135158293) (lf 138550679928886) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724936103172250681444) (lf 122608701374524) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10805780629) (lf 954852740864573456) (lf 891803990382477350) (lf 10805780629)) (node (lf 1405154423445192728) (lf 123155503644696) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 9224371956382669815962) (lf 1117009263874179144) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980598971) (lf 1098955282677071880) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1089541) (lf 3195149) (lf 1044956066809085960) (lf 1089541)) (node (lf 10805813401) (lf 14631329882) (lf 1044943978355294278) (lf 10805813401)) (node (lf 127008023109831) (lf 783718698971414568) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990851) (lf 115455096930312) (lf 1990851) (lf 1990851))) (node (node (lf 81000834017453136196747268) (lf 3359035) (lf 8560235083095773691916) (lf 81000834017453136196747268)) (node (lf 31339370061833) (lf 684626313029550096) (lf 31339370061833) (lf 31339370061833)) (node (lf 53331750412361) (lf 94565516771372) (lf 53331750412361) (lf 53331750412361)) (node (lf 15772246187) (lf 1004423674189283364) (lf 15772246187) (lf 15772246187))) (node (node (lf 15944596496403) (lf 3309923) (lf 8117315080136474017828) (lf 15944596496403)) (node (lf 96218677297294) (lf 79172354015248) (lf 96218677297294) (lf 96218677297294)) (node (lf 121510330671253) (lf 14227767372) (lf 121510330671253) (lf 121510330671253)) (node (lf 1135041812513980628) (lf 127556503011423) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12550627467) (lf 963859940656201752) (lf 945849385739485226) (lf 12550627467)) (node (lf 94905178124558541550665754) (lf 9298140881439586730008) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555702301) (lf 1135020364117164108) (lf 53332555702301) (lf 53332555702301)) (node (lf 14020102025498824769596) (lf 828752495148040200) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 2617319431) (lf 3408153) (lf 882795696313630732) (lf 2617319431)) (node (lf 1400995) (lf 1008913531129298998) (lf 8560235114981610897478) (lf 1400995)) (node (lf 50033081294923) (lf 7896026211044618059816) (lf 50033081294923) (lf 50033081294923)) (node (lf 15369543845) (lf 1004403881369075724) (lf 15369543845) (lf 15369543845))) (node (node (lf 5301739535) (lf 3162443) (lf 9002776801278559600660) (lf 5301739535)) (node (lf 32438747504683) (lf 9297861653864642740240) (lf 32438747504683) (lf 32438747504683)) (node (lf 101553901350691461298487368) (lf 963864885774172204) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 16040943823) (lf 1099000915765919782) (lf 16040943823) (lf 16040943823))) (node (node (lf 117108525670533) (lf 3309941) (lf 6936804524210208047140) (lf 117108525670533)) (node (lf 11216124826914795094032) (lf 85772107743256) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 15101255893) (lf 14362214486) (lf 15101255893) (lf 15101255893)) (node (lf 2039929) (lf 1044957722653294666) (lf 2039929) (lf 2039929))) (node (node (lf 85835946946058649289785356) (lf 981870486713819164) (lf 114362363281456) (lf 85835946946058649289785356)) (node (lf 1126002723126591642) (lf 100066027552796) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 139103322218653) (lf 136347495825484) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056879) (lf 1044926379994693640) (lf 1056879) (lf 1056879)))) (node (node (node (lf 40134926082057) (lf 3195173) (lf 7748398199865981878284) (lf 40134926082057)) (node (lf 30239724216359) (lf 119859854393420) (lf 30239724216359) (lf 30239724216359)) (node (lf 51132727140427) (lf 8265069178910537269288) (lf 51132727140427) (lf 51132727140427)) (node (lf 15503777959) (lf 1004392886789505044) (lf 15503777959) (lf 15503777959))) (node (node (lf 44531361882121) (lf 3342673) (lf 7453331363877431509012) (lf 44531361882121)) (node (lf 26941055131685) (lf 6715389541134645952528) (lf 26941055131685) (lf 26941055131685)) (node (lf 102158438020456222074355730) (lf 95662612480046) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7852679219) (lf 114355585286192) (lf 7852679219) (lf 7852679219))) (node (node (lf 14429659287) (lf 3359103) (lf 7674755351953225105444) (lf 14429659287)) (node (lf 93696104730988573316399126) (lf 774702703892070424) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1794139) (lf 113254932774984) (lf 1794139) (lf 1794139)) (node (lf 16712114409) (lf 1098999263142862940) (lf 16712114409) (lf 16712114409))) (node (node (lf 8117414157133615939732) (lf 878304193461829676) (lf 1099005860212703280) (lf 8117414157133615939732)) (node (lf 1135011022429847708) (lf 85769423749148) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1827023) (lf 1135020364117442638) (lf 1827023) (lf 1827023)) (node (lf 2023647) (lf 127550328537096) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 127556503011336) (lf 1335429)) (node (lf 1826971) (lf 1116999921649516590) (lf 909834889485434940) (lf 1826971)) (node (lf 116561454579844) (lf 774711499716657192) (lf 116561454579844) (lf 116561454579844)) (node (lf 1892581) (lf 122609103093823) (lf 1892581) (lf 1892581))) (node (node (lf 1155085) (lf 3326257) (lf 891820487754694668) (lf 1155085)) (node (lf 31339370061863) (lf 1008926176385433690) (lf 31339370061863) (lf 31339370061863)) (node (lf 131405532717199) (lf 116559775957036) (lf 131405532717199) (lf 131405532717199)) (node (lf 1925227) (lf 1098959680724262932) (lf 1925227) (lf 1925227))) (node (node (lf 5570453523) (lf 3293533) (lf 8560226080294565445652) (lf 5570453523)) (node (lf 846771849111306380) (lf 9664593936) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16443416787) (lf 12483166266) (lf 16443416787) (lf 16443416787)) (node (lf 13724936103172250566740) (lf 1004423675799896124) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1269787) (lf 1008913528579162128) (lf 8117414160427787976742) (lf 1269787)) (node (lf 12416639129) (lf 83567984574488) (lf 12416639129) (lf 12416639129)) (node (lf 68725987057755) (lf 1135024762163740744) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846250171) (lf 801722100888010760) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1409392645) (lf 3326221) (lf 666609713886167052) (lf 1409392645)) (node (lf 10805780625) (lf 917571) (lf 1044946177378549834) (lf 10805780625)) (node (lf 963883583311200390) (lf 100066832859176) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7852597349) (lf 122610311200776) (lf 7852597349) (lf 7852597349))) (node (node (lf 95117487743109) (lf 3277117) (lf 9003056020057410568204) (lf 95117487743109)) (node (lf 89462576903014139050622984) (lf 684626315713904656) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 53331750412305) (lf 981879282807177260) (lf 53331750412305) (lf 53331750412305)) (node (lf 138554170441900) (lf 1099000915631702052) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 10182728842672787832836) (lf 3342697) (lf 7305676355290286866468) (lf 10182728842672787832836)) (node (lf 1071952929991475342) (lf 8043735258429244735504) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1761367) (lf 917580) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 1004413780866187334) (lf 8121147447) (lf 8121147447))) (node (node (lf 1286173) (lf 107212585173016) (lf 891820489767960618) (lf 1286173)) (node (lf 103916399648923) (lf 756690504137375772) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718556701) (lf 116555749425228) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599005) (lf 936838887815544840) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 11208351879) (lf 3375389) (lf 8117306059743079727116) (lf 11208351879)) (node (lf 10773348923201055662114) (lf 113262784528456) (lf 8117513259410799607882) (lf 10773348923201055662114)) (node (lf 58829174300683) (lf 927833887450136616) (lf 58829174300683) (lf 58829174300683)) (node (lf 7047274567) (lf 1004411577950584844) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731956875) (lf 3293515) (lf 891794094777827348) (lf 9731956875)) (node (lf 102816082665643) (lf 6715371526736136437776) (lf 102816082665643) (lf 102816082665643)) (node (lf 15034097870) (lf 9298167914032467279916) (lf 15034097870) (lf 15034097870)) (node (lf 16040714415) (lf 122608701227050) (lf 16040714415) (lf 16040714415))) (node (node (lf 954846693886673028) (lf 3424633) (lf 8560118002699601379364) (lf 954846693886673028)) (node (lf 11289920815357025861650) (lf 9297861658262689251352) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 15101255833) (lf 136354072559706) (lf 15101255833) (lf 15101255833)) (node (lf 13872528070710259515496) (lf 1004423677142073424) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 86322065875085) (lf 774711505823563816) (lf 134153572876336) (lf 86322065875085)) (node (lf 68723570860061) (lf 117658213859356) (lf 68723570860061) (lf 68723570860061)) (node (lf 9298167940976811344028) (lf 8043735292514105196622) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1007711) (lf 846770192460890120) (lf 1007711) (lf 1007711)))) (node (node (node (lf 79791760605869320014209030) (lf 3326245) (lf 107761535156236) (lf 79791760605869320014209030)) (node (lf 100617059377319) (lf 13087146060) (lf 100617059377319) (lf 100617059377319)) (node (lf 12249052440094493458444) (lf 8265105207707556298792) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 66527500755017) (lf 81370236190740) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 82209907429036952849072140) (lf 3277139) (lf 9002857866071852417044) (lf 82209907429036952849072140)) (node (lf 33538393350181) (lf 7822194185559232315408) (lf 33538393350181) (lf 33538393350181)) (node (lf 120410819158163) (lf 95665028399150) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846332147) (lf 127558314950704) (lf 16846332147) (lf 16846332147))) (node (node (lf 14429642887) (lf 3473791) (lf 9002920925262728740900) (lf 14429642887)) (node (lf 101717107859607) (lf 95667712540696) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961242) (lf 123151745384520) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956185273) (lf 666609712007053320) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 270359) (lf 1008900885470511148) (lf 8117513246216660074546) (lf 270359)) (node (lf 12685090977) (lf 981870486714155036) (lf 12685090977) (lf 12685090977)) (node (lf 12987084341976450695200) (lf 1008922872280514644) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067577) (lf 1098976173398310920) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 945866977925742600) (lf 1335431)) (node (lf 999887088542466190) (lf 1597512) (lf 8560226102284798001212) (lf 999887088542466190)) (node (lf 1630279) (lf 7895981175048344272936) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 122606552645640) (lf 1876131) (lf 1876131))) (node (node (lf 42334217674763) (lf 3326259) (lf 1044942875085570060) (lf 42334217674763)) (node (lf 57728185999399) (lf 1117015865977405536) (lf 57728185999399) (lf 57728185999399)) (node (lf 8781650092566125297806) (lf 138550008840236) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1958123) (lf 846766896274964516) (lf 1958123) (lf 1958123))) (node (node (lf 14161191059) (lf 3408225) (lf 8560280123490093989908) (lf 14161191059)) (node (lf 25841409253391) (lf 79169938063376) (lf 25841409253391) (lf 25841409253391)) (node (lf 117112149942421) (lf 14227767368) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104933028069) (lf 111063828521034) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 6107144219) (lf 878296495538143256) (lf 936856485773312038) (lf 6107144219)) (node (lf 12416524441) (lf 927825091357147160) (lf 12416524441) (lf 12416524441)) (node (lf 51133398294557) (lf 123152819290184) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727732084829) (lf 909808493555515400) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 11074117765) (lf 3490065) (lf 7748299120674179547148) (lf 11074117765)) (node (lf 15100813457) (lf 16643981379) (lf 1098992671441977424) (lf 15100813457)) (node (lf 57729796874311) (lf 113260972589096) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443580645) (lf 666609717040283660) (lf 16443580645) (lf 16443580645))) (node (node (lf 702640716170477700) (lf 3162439) (lf 7748371182666264117268) (lf 702640716170477700)) (node (lf 128105521160357) (lf 85771570872336) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535388905489) (lf 1135001672419475500) (lf 44535388905489) (lf 44535388905489)) (node (lf 16913301676) (lf 107763280371750) (lf 16913301676) (lf 16913301676))) (node (node (lf 10182981046450943836164) (lf 3441009) (lf 846766893926055972) (lf 10182981046450943836164)) (node (lf 26941189333009) (lf 8265123208911926280208) (lf 26941189333009) (lf 26941189333009)) (node (lf 12618104422856248573974) (lf 123159127523406) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130775) (lf 1044957722384859206) (lf 16712130775) (lf 16712130775))) (node (node (lf 18143888187405) (lf 10940022812) (lf 846777889042399280) (lf 18143888187405)) (node (lf 138001394393243) (lf 774704902646890524) (lf 138001394393243) (lf 138001394393243)) (node (lf 105181121531399715726983196) (lf 1117010363385823308) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 141304224719037) (lf 1098968476816801800) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 13356032135) (lf 3490077) (lf 7748380185467472363532) (lf 13356032135)) (node (lf 95119098552453) (lf 119859854393416) (lf 8117513262709334491216) (lf 95119098552453)) (node (lf 99740291233317385788735498) (lf 1116985074618269736) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040927463) (lf 945832893937762316) (lf 16040927463) (lf 16040927463))) (node (node (lf 11745222795) (lf 3490125) (lf 1044916484390125588) (lf 11745222795)) (node (lf 129205167038635) (lf 7600815242275805528080) (lf 129205167038635) (lf 129205167038635)) (node (lf 123159329751184) (lf 11677532206) (lf 123159329751184) (lf 123159329751184)) (node (lf 13577312605488242360368) (lf 1044928579018416170) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1677910023) (lf 3219847) (lf 8117414159328276348964) (lf 1677910023)) (node (lf 1089971177395601554) (lf 756688305114120216) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16711852185) (lf 138553498501216) (lf 16711852185) (lf 16711852185)) (node (lf 16712130805) (lf 990907373118521426) (lf 16712130805) (lf 16712130805))) (node (node (lf 88521223348365) (lf 92369916100648) (lf 945870276460675120) (lf 88521223348365)) (node (lf 12685107357) (lf 136349911810076) (lf 12685107357) (lf 12685107357)) (node (lf 1826911) (lf 963883577471844430) (lf 1826911) (lf 1826911)) (node (lf 2105595) (lf 1098971775351734280) (lf 2105595) (lf 2105595)))) (node (node (node (lf 5033287691) (lf 3326247) (lf 1044912086343614476) (lf 5033287691)) (node (lf 100617059360903) (lf 1008919577168183374) (lf 100617059360903) (lf 100617059360903)) (node (lf 43435743043599) (lf 1134999473396514856) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129453998121) (lf 107762072412180) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 114909770817677) (lf 3408215) (lf 990899680093896724) (lf 114909770817677)) (node (lf 11068316686594672508940) (lf 9150359758868735950864) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 8929206034056162730178) (lf 12214403126) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880243) (lf 1004411580500721714) (lf 16577880243) (lf 16577880243))) (node (node (lf 13745439023113) (lf 878287698908119056) (lf 9002947946860493013028) (lf 13745439023113)) (node (lf 1107986675685277846) (lf 783709905562746904) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 121510733373595) (lf 963883575726948424) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615731) (lf 76969035268104) (lf 8389615731) (lf 8389615731))) (node (node (lf 221207) (lf 11678277678) (lf 909834889216999480) (lf 221207)) (node (lf 17181409464) (lf 1134992876326453276) (lf 17181409464) (lf 17181409464)) (node (lf 17248821469) (lf 981902374027870294) (lf 17248821469) (lf 17248821469)) (node (lf 8658034785) (lf 945857082320945160) (lf 8658034785) (lf 8658034785)))))) (node (node (node (node (node (lf 155655) (lf 17249018081) (lf 990895278289027080) (lf 155655)) (node (lf 86441664369572614215221262) (lf 107214061240366) (lf 7748569360841078079544) (lf 86441664369572614215221262)) (node (lf 614467) (lf 963856089681149980) (lf 614467) (lf 614467)) (node (lf 843877) (lf 9150593986731289870426) (lf 843877) (lf 843877))) (node (node (lf 11476770955) (lf 3326251) (lf 8117396131735627300876) (lf 11476770955)) (node (lf 8486322021408760414342) (lf 1008922875703066708) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 131405666967755) (lf 7895990184446622285868) (lf 131405666967755) (lf 131405666967755)) (node (lf 136904835899561) (lf 1004417076045676564) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 114359947894924) (lf 3359067) (lf 9002902902068126203924) (lf 114359947894924)) (node (lf 103915460059277) (lf 102264245534736) (lf 103915460059277) (lf 103915460059277)) (node (lf 1744981) (lf 123157516910646) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 1004411580903374904) (lf 2007157) (lf 2007157))) (node (node (lf 10330428900450345598984) (lf 107212047974416) (lf 9003001990056021557284) (lf 10330428900450345598984)) (node (lf 66524279136297) (lf 10201169944) (lf 66524279136297) (lf 66524279136297)) (node (lf 8191345281055680184474) (lf 981901273039798344) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599027) (lf 945832893064773640) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1335443) (lf 3293449) (lf 1044949469739221000) (lf 1335443)) (node (lf 2214797329) (lf 14228414548) (lf 9003056046445689634876) (lf 2214797329)) (node (lf 98531217785703672605851654) (lf 9297933724652820332584) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990891) (lf 14966882312) (lf 1990891) (lf 1990891))) (node (node (lf 42334217805837) (lf 3522871) (lf 8117504218126684389388) (lf 42334217805837)) (node (lf 31338833158153) (lf 6420151563962208682000) (lf 31338833158153) (lf 31338833158153)) (node (lf 53331750412365) (lf 954857684640268332) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040943787) (lf 936838888822538276) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161436819) (lf 3539297) (lf 6936723459416915230756) (lf 14161436819)) (node (lf 131403384971431) (lf 927820693310636048) (lf 131403384971431) (lf 131403384971431)) (node (lf 14295802005) (lf 16643981384) (lf 14295802005) (lf 14295802005)) (node (lf 1135043461982863588) (lf 122609640964178) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14698127515) (lf 89620398833688) (lf 8560280133385698639910) (lf 14698127515)) (node (lf 33539064487979) (lf 963853890657894424) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057749) (lf 1008919572671742028) (lf 68725987057749) (lf 68725987057749)) (node (lf 14020102025499227619388) (lf 747687700647411720) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 882795696851353733) (lf 3293461) (lf 738667307924226060) (lf 882795696851353733)) (node (lf 417827) (lf 107214598144054) (lf 1099005865581510760) (lf 417827)) (node (lf 12101532530700077023240) (lf 11275206696) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1876133) (lf 1004393985764278284) (lf 1876133) (lf 1876133))) (node (node (lf 1171471) (lf 3375433) (lf 9002758786880050085908) (lf 1171471)) (node (lf 127555698237606) (lf 8043483056850111528976) (lf 127555698237606) (lf 127555698237606)) (node (lf 53331750363153) (lf 954857686519414828) (lf 53331750363153) (lf 53331750363153)) (node (lf 7584210991) (lf 1004418176765280294) (lf 7584210991) (lf 7584210991))) (node (node (lf 86321931657349) (lf 3178869) (lf 1044925280483147812) (lf 86321931657349)) (node (lf 62125695672337) (lf 1116971880479064080) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430036119) (lf 136353669906516) (lf 14430036119) (lf 14430036119)) (node (lf 16577781943) (lf 1004418179181199434) (lf 16577781943) (lf 16577781943))) (node (node (lf 51129237020685) (lf 107212853313564) (lf 990895278289027120) (lf 51129237020685)) (node (lf 1126003273486450858) (lf 95667980976156) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 121510733455517) (lf 1135026961187029068) (lf 121510733455517) (lf 121510733455517)) (node (lf 139104664395965) (lf 107763279904776) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 22541666230281) (lf 3490079) (lf 882798994848563212) (lf 22541666230281)) (node (lf 1026913085091496068) (lf 116561319460940) (lf 9003002015344788996178) (lf 1026913085091496068)) (node (lf 1053955576127045770) (lf 92366493548584) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040911015) (lf 1044957718492545036) (lf 16040911015) (lf 16040911015))) (node (node (lf 1187857) (lf 3490127) (lf 8117396136133673811988) (lf 1187857)) (node (lf 8633913990596238000266) (lf 9297915697060171284496) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 102157552558725185994768402) (lf 136351119769646) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7986913395) (lf 108858027065392) (lf 7986913395) (lf 7986913395))) (node (node (lf 10268893331) (lf 3473789) (lf 1044942876696182820) (lf 10268893331)) (node (lf 93696104730989123407855654) (lf 6420241640352802766872) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136353804877976) (lf 9298167919530025418806) (lf 136353804877976) (lf 136353804877976)) (node (lf 141303956283625) (lf 1099000918718709842) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 121508719730829) (lf 1135014319756378152) (lf 1044950569250865200) (lf 121508719730829)) (node (lf 12684992669) (lf 963856087936204828) (lf 12684992669) (lf 12684992669)) (node (lf 1843423) (lf 9298140911126400680014) (lf 1843423) (lf 1843423)) (node (lf 2056431) (lf 114354578391048) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 111063828348936) (lf 1106053)) (node (lf 1826977) (lf 981891932828155950) (lf 8560280143281303289912) (lf 1826977)) (node (lf 1663171) (lf 94569274638376) (lf 1663171) (lf 1663171)) (node (lf 942183) (lf 122606687084582) (lf 942183) (lf 942183))) (node (node (lf 11476885643) (lf 3178801) (lf 7748479264659274694668) (lf 11476885643)) (node (lf 31338833174565) (lf 1008923977362178134) (lf 31338833174565) (lf 31338833174565)) (node (lf 131405666967695) (lf 100067101294636) (lf 131405666967695) (lf 131405666967695)) (node (lf 1117020816129425576) (lf 1004423673115541524) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 5570207763) (lf 3539291) (lf 9002920916466635718676) (lf 5570207763)) (node (lf 12684992677) (lf 116557896908816) (lf 12684992677) (lf 12684992677)) (node (lf 64327672045589) (lf 12482838586) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936103172250681428) (lf 1004411581171810364) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 12416393365) (lf 963877532305375248) (lf 936839987327270950) (lf 12416393365)) (node (lf 11511308765289750265880) (lf 10201464856) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1810525) (lf 981902372551442504) (lf 1810525) (lf 1810525)) (node (lf 16846315739) (lf 738671705165299720) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 872488965) (lf 3244301) (lf 1098999263142838280) (lf 872488965)) (node (lf 10805813393) (lf 15033983072) (lf 1098987173883838534) (lf 10805813393)) (node (lf 118211393151111) (lf 8264925063722461151272) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990819) (lf 122609640030216) (lf 1990819) (lf 1990819))) (node (node (lf 86321394720907) (lf 3391803) (lf 9002956940865608237068) (lf 86321394720907)) (node (lf 57728186064937) (lf 684626313297985552) (lf 57728186064937) (lf 57728186064937)) (node (lf 62127843434569) (lf 1116987273641525292) (lf 62127843434569) (lf 62127843434569)) (node (lf 16980467885) (lf 1044925280483532836) (lf 16980467885) (lf 16980467885))) (node (node (lf 46730922074131) (lf 3342691) (lf 8560036937906308562980) (lf 46730922074131)) (node (lf 130853629149350) (lf 1116971880478769168) (lf 130853629149350) (lf 130853629149350)) (node (lf 134705007206549) (lf 14362001484) (lf 134705007206549) (lf 134705007206549)) (node (lf 1135043461982748884) (lf 127558315704424) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 14698111115) (lf 963877532842246168) (lf 1044928579018031146) (lf 14698111115)) (node (lf 94905178124558541550600218) (lf 9298167903037351002136) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057693) (lf 963886874261880908) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599029) (lf 846766893925957640) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 4764803079) (lf 3424537) (lf 7305649320498383061004) (lf 4764803079)) (node (lf 1466531) (lf 107214866546746) (lf 9003002008747719229510) (lf 1466531)) (node (lf 43435877294091) (lf 8264961092519480180776) (lf 43435877294091) (lf 43435877294091)) (node (lf 1892455) (lf 107761535541260) (lf 1892455) (lf 1892455))) (node (node (lf 5301723147) (lf 3195211) (lf 828743699055116308) (lf 5301723147)) (node (lf 90067113590792198824411146) (lf 6346436645261274316816) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 101553310987325458780586000) (lf 8265123224305089069100) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040943791) (lf 93464864096298) (lf 16040943791) (lf 16040943791))) (node (node (lf 702645114753925252) (lf 3342709) (lf 7674674287159932289060) (lf 702645114753925252)) (node (lf 11216124826914660876304) (lf 702645109854011416) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16711868629) (lf 136353804124246) (lf 16711868629) (lf 16711868629)) (node (lf 66528440393833) (lf 1098989367538212938) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 85837127537679366701088780) (lf 981891931620196380) (lf 115461874925616) (lf 85837127537679366701088780)) (node (lf 1548349) (lf 10469572636) (lf 1548349) (lf 1548349)) (node (lf 139103053717661) (lf 138546787516492) (lf 139103053717661) (lf 139103053717661)) (node (lf 1056863) (lf 93461709930504) (lf 1056863) (lf 1056863)))) (node (node (node (lf 79790579942186610048679940) (lf 3227941) (lf 8560054939110678544396) (lf 79790579942186610048679940)) (node (lf 56627600613383) (lf 123156241842252) (lf 56627600613383) (lf 56627600613383)) (node (lf 44535388921869) (lf 927833889731887144) (lf 44535388921869) (lf 44535388921869)) (node (lf 9076870068535266164902) (lf 1004393986301149204) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 26940249612301) (lf 3162451) (lf 7674692292762348781588) (lf 26940249612301)) (node (lf 33538393350187) (lf 774698305577123856) (lf 33538393350187) (lf 33538393350187)) (node (lf 120410953392339) (lf 927837185985019950) (lf 120410953392339) (lf 120410953392339)) (node (lf 8255332403) (lf 120952655151152) (lf 8255332403) (lf 8255332403))) (node (node (lf 12282159251) (lf 3383707) (lf 7748542328248197529636) (lf 12282159251)) (node (lf 101717107957927) (lf 8264916047727113371672) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398278219) (lf 116553870311496) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905641238713) (lf 1099000919389798492) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8117414157133615939724) (lf 107213927022636) (lf 936856486578618418) (lf 8117414157133615939724)) (node (lf 516155) (lf 927827290380402716) (lf 516155) (lf 516155)) (node (lf 1843297) (lf 963886876006727764) (lf 1843297) (lf 1843297)) (node (lf 1958111) (lf 134148203610120) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 1597573) (lf 3293443) (lf 134153572876296) (lf 1597573)) (node (lf 1237135) (lf 13087719478) (lf 936856487249707068) (lf 1237135)) (node (lf 125357547602052) (lf 774711499985092648) (lf 125357547602052) (lf 125357547602052)) (node (lf 1925349) (lf 76972189384712) (lf 1925349) (lf 1925349))) (node (node (lf 42332338626571) (lf 3162419) (lf 909834886264209420) (lf 42332338626571)) (node (lf 26940786663433) (lf 119859854573658) (lf 26940786663433) (lf 26940786663433)) (node (lf 131405532684431) (lf 123156845821996) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449960491) (lf 1004393987374891044) (lf 7449960491) (lf 7449960491))) (node (node (lf 10134659219) (lf 3342685) (lf 9002947938064399990804) (lf 10134659219)) (node (lf 1433647) (lf 136349106503696) (lf 1433647) (lf 1433647)) (node (lf 14295916693) (lf 136351925076026) (lf 14295916693) (lf 14295916693)) (node (lf 139104933028083) (lf 1098981670956818492) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1946378259) (lf 89619862257680) (lf 8560136018197622521894) (lf 1946378259)) (node (lf 16711622839) (lf 954846689523990552) (lf 16711622839) (lf 16711622839)) (node (lf 53332555816989) (lf 1008926169741606984) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846119099) (lf 846758097832804360) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 2483134469) (lf 3375377) (lf 6789068428839538032652) (lf 2483134469)) (node (lf 1319065) (lf 1597552) (lf 945870284111102032) (lf 1319065)) (node (lf 1035941177349128326) (lf 102265856147496) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7047258149) (lf 127558314950664) (lf 7047258149) (lf 7047258149))) (node (node (lf 95118293082253) (lf 3326269) (lf 6936714443421567451156) (lf 95118293082253)) (node (lf 101716168335525) (lf 9150269686876188377104) (lf 101716168335525) (lf 101716168335525)) (node (lf 62127843434513) (lf 1008900880974053420) (lf 62127843434513) (lf 62127843434513)) (node (lf 15705342124) (lf 1004400584578973734) (lf 15705342124) (lf 15705342124))) (node (node (lf 83418980732527781374738436) (lf 3285391) (lf 7674611236765148987428) (lf 83418980732527781374738436)) (node (lf 26941189365801) (lf 8265105194513416765456) (lf 26941189365801) (lf 26941189365801)) (node (lf 65426781003847) (lf 16643981388) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986667575) (lf 1004417079401119814) (lf 7986667575) (lf 7986667575))) (node (node (lf 15944730714125) (lf 1135014318682636312) (lf 936856486041747498) (lf 15944730714125)) (node (lf 138001394393267) (lf 756690504405811228) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725718491165) (lf 1135023662652096588) (lf 68725718491165) (lf 68725718491165)) (node (lf 16980598973) (lf 945846087204503560) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 13355835527) (lf 3391773) (lf 8560027917512914272268) (lf 13355835527)) (node (lf 88255274378863047984037892) (lf 116559171977288) (lf 8560235117180634153034) (lf 88255274378863047984037892)) (node (lf 99739700883462732043010058) (lf 954855485617012776) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7047274535) (lf 909804096918732812) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731956871) (lf 3342667) (lf 936830091722620948) (lf 9731956871)) (node (lf 96218878664843) (lf 6862945479326081286160) (lf 96218878664843) (lf 96218878664843)) (node (lf 123159329751184) (lf 1116987273641852972) (lf 123159329751184) (lf 123159329751184)) (node (lf 1076488969238724782) (lf 1004413778987139114) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 954848892909928580) (lf 3449251) (lf 882808892063973412) (lf 954848892909928580)) (node (lf 133603213598867) (lf 6346436649659320827928) (lf 133603213598867) (lf 133603213598867)) (node (lf 16711868569) (lf 138553095848026) (lf 16711868569) (lf 16711868569)) (node (lf 13872528070710259515448) (lf 1044957723055947856) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 103914386186389) (lf 11275624488) (lf 936857579513495600) (lf 103914386186389)) (node (lf 68723570745373) (lf 119857237147676) (lf 68723570745373) (lf 68723570745373)) (node (lf 1135030266232520860) (lf 8265096221399022469198) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 974959) (lf 107763548373000) (lf 974959) (lf 974959)))) (node (node (node (lf 79791760605869320014209028) (lf 3162407) (lf 936825693676109836) (lf 79791760605869320014209028)) (node (lf 96218610196615) (lf 954876383787122766) (lf 96218610196615) (lf 96218610196615)) (node (lf 1495245659191222284) (lf 8265123222106065813544) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 66528037642341) (lf 122605479002132) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 82209907429036952849072136) (lf 3293523) (lf 891820488291565588) (lf 82209907429036952849072136)) (node (lf 26941055082509) (lf 7895981161854204739600) (lf 26941055082509) (lf 26941055082509)) (node (lf 133605361377491) (lf 1116988373153153070) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662547) (lf 134148203995184) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429905047) (lf 3506559) (lf 7748569349845961801764) (lf 14429905047)) (node (lf 135802102669479) (lf 6715398552731947221016) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357895706) (lf 7516815432) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249018041) (lf 738667307118723080) (lf 17249018041) (lf 17249018041))) (node (node (lf 270351) (lf 1008913530458210348) (lf 7674692312553558081592) (lf 270351)) (node (lf 17248526521) (lf 1008892084881031196) (lf 17248526521) (lf 17248526521)) (node (lf 106390194929471084095471648) (lf 9298167936022699835476) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658067569) (lf 846777889042399240) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 1044946171204288520) (lf 1597575)) (node (lf 1318945) (lf 1335372) (lf 9002947960054632546364) (lf 1318945)) (node (lf 47834058006599) (lf 8043555127638289121320) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925351) (lf 122606686879752) (lf 1925351) (lf 1925351))) (node (node (lf 42332338626565) (lf 3359031) (lf 7674755338759085572108) (lf 42332338626565)) (node (lf 57727112241161) (lf 1135030262339436640) (lf 57727112241161) (lf 57727112241161)) (node (lf 8781650092566125265038) (lf 819749695013699628) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2056427) (lf 107763146154020) (lf 2056427) (lf 2056427))) (node (node (lf 12013723795) (lf 3440993) (lf 9003001981259928535060) (lf 12013723795)) (node (lf 91277957943850287122169870) (lf 954842291477479440) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14832804037) (lf 14362001480) (lf 14832804037) (lf 14832804037)) (node (lf 139104933028053) (lf 122609104093258) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 6107389979) (lf 878297595049787416) (lf 1044942876830400550) (lf 6107389979)) (node (lf 16711622825) (lf 963853888912982040) (lf 16711622825) (lf 16711622825)) (node (lf 68725718605901) (lf 1135030259721961544) (lf 68725718605901) (lf 68725718605901)) (node (lf 68727732084797) (lf 936830091722391560) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 13221601413) (lf 3522833) (lf 8117234002149041668108) (lf 13221601413)) (node (lf 1843361) (lf 16644595832) (lf 990907379896516690) (lf 1843361)) (node (lf 44535120453641) (lf 116559507521576) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638241477) (lf 1004384090159480844) (lf 15638241477) (lf 15638241477))) (node (node (lf 774698310208405636) (lf 3211591) (lf 8117306064141126238228) (lf 774698310208405636)) (node (lf 101166412513444) (lf 702640711539064848) (lf 101166412513444) (lf 101166412513444)) (node (lf 62128917192781) (lf 7896134299634698403884) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 122608701194278) (lf 1957999) (lf 1957999))) (node (node (lf 10182981046451145187332) (lf 3457393) (lf 107763145768996) (lf 10182981046451145187332)) (node (lf 62125695688745) (lf 9150566924451595370512) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430134471) (lf 13825343566) (lf 14430134471) (lf 14430134471)) (node (lf 16712130743) (lf 1098987168514957382) (lf 16712130743) (lf 16712130743))) (node (node (lf 33537319477269) (lf 13087506460) (lf 107764488011824) (lf 33537319477269)) (node (lf 102816351084699) (lf 774704902915325980) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709890978005) (lf 1135024762163740748) (lf 123709890978005) (lf 123709890978005)) (node (lf 17249050845) (lf 765703198936973320) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 891803995751956615) (lf 3522845) (lf 8117315066942334484492) (lf 891803995751956615)) (node (lf 125905692598437) (lf 123156241842248) (lf 8560235120479169036368) (lf 125905692598437)) (node (lf 129207314800843) (lf 927833887450169384) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577798375) (lf 990868890009985036) (lf 16577798375) (lf 16577798375))) (node (node (lf 13892706443) (lf 3359055) (lf 1098959680723877908) (lf 13892706443)) (node (lf 102816082649227) (lf 7822176171160722800656) (lf 102816082649227) (lf 102816082649227)) (node (lf 15034097808) (lf 11677564974) (lf 15034097808) (lf 15034097808)) (node (lf 13577380161132323012656) (lf 1098971775352168490) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 3691192343) (lf 3375485) (lf 8560136017098110894116) (lf 3691192343)) (node (lf 1089973376418857106) (lf 756688305382555672) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16711950489) (lf 16643981424) (lf 16711950489) (lf 16711950489)) (node (lf 136905775554745) (lf 1004423677276291154) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 121508719763613) (lf 963877533915988008) (lf 990906273405468720) (lf 121508719763613)) (node (lf 16980091067) (lf 138548935098396) (lf 16980091067) (lf 16980091067)) (node (lf 794719) (lf 9150548944137946316878) (lf 794719) (lf 794719)) (node (lf 2105591) (lf 97859890708488) (lf 2105591) (lf 2105591)))) (node (node (node (lf 5033385995) (lf 3424553) (lf 7748434228663000907788) (lf 5033385995)) (node (lf 127005875364007) (lf 1008919579315667022) (lf 127005875364007) (lf 127005875364007)) (node (lf 100949364644900102929465414) (lf 95669054717996) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 66527500509225) (lf 122608701046804) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 87970662170764) (lf 3424599) (lf 1044942875622440980) (lf 87970662170764)) (node (lf 11068316686594672459788) (lf 95667175669776) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8043744303020015894674) (lf 12214435894) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846315731) (lf 1004418177570586674) (lf 16846315731) (lf 16846315731))) (node (node (lf 18143619751945) (lf 878297594512916496) (lf 8117513238520078680100) (lf 18143619751945)) (node (lf 1107986675685179542) (lf 9150368770466037219352) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 138003407855819) (lf 981897974504865864) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615723) (lf 828739301008310280) (lf 8389615723) (lf 8389615723))) (node (node (lf 221199) (lf 11677491246) (lf 936856486981271608) (lf 221199)) (node (lf 140750106329248) (lf 8043708243428550230044) (lf 140750106329248) (lf 140750106329248)) (node (lf 15101304993) (lf 1008923971792142422) (lf 15101304993) (lf 15101304993)) (node (lf 8657969249) (lf 990893079265738760) (lf 8657969249) (lf 8657969249)))))) (node (node (node (node (node (lf 155659) (lf 2105593) (lf 1044938474622779400) (lf 155659)) (node (lf 1319067) (lf 107214061273134) (lf 8117504242315940200504) (lf 1319067)) (node (lf 680003) (lf 8265123215508996046876) (lf 680003) (lf 680003)) (node (lf 876645) (lf 1117012562409291866) (lf 876645) (lf 876645))) (node (node (lf 13624254603) (lf 3391789) (lf 8560117989505461846028) (lf 13624254603)) (node (lf 8486322024707295297670) (lf 1008922877850550356) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912858300559) (lf 8264925065921484406828) (lf 114912858300559) (lf 114912858300559)) (node (lf 136355080093924) (lf 1004418175557320724) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1204243) (lf 3391835) (lf 7674755343157132083220) (lf 1204243)) (node (lf 12684992683) (lf 9664266256) (lf 12684992683) (lf 12684992683)) (node (lf 64327672045651) (lf 12214730806) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727597867093) (lf 1098979471933562936) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10268893333) (lf 107212048007184) (lf 9003056033251550101540) (lf 10268893333)) (node (lf 66524279136281) (lf 116558433779736) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956933029675162) (lf 1008922871206674504) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599019) (lf 990868890009567240) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1597587) (lf 3326217) (lf 990907372917112840) (lf 1597587)) (node (lf 6509830169) (lf 14228676692) (lf 936857587298205766) (lf 6509830169)) (node (lf 98531217821732469624815622) (lf 95668786282536) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925315) (lf 122608834625544) (lf 1925315) (lf 1925315))) (node (node (lf 80999653353768227677749252) (lf 3178809) (lf 9002947933666353479692) (lf 80999653353768227677749252)) (node (lf 57728185999397) (lf 83572547584016) (lf 57728185999397) (lf 57728185999397)) (node (lf 62127843434573) (lf 981879282807144492) (lf 62127843434573) (lf 62127843434573)) (node (lf 16846250187) (lf 1004418176631062564) (lf 16846250187) (lf 16846250187))) (node (node (lf 7748434236364146507923) (lf 3162467) (lf 7674593222366639472676) (lf 7748434236364146507923)) (node (lf 131403384971407) (lf 954842291477512208) (lf 131403384971407) (lf 131403384971407)) (node (lf 16443416725) (lf 16912449608) (lf 16443416725) (lf 16443416725)) (node (lf 1135043461982863572) (lf 120959433171036) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 12550627475) (lf 107212584878104) (lf 846770192460939306) (lf 12550627475)) (node (lf 67624059232299) (lf 8265123213309972791320) (lf 67624059232299) (lf 67624059232299)) (node (lf 53332555767837) (lf 113257214492748) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672658288700) (lf 765702099425329160) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1105927) (lf 3326229) (lf 6789140486433576091660) (lf 1105927)) (node (lf 1351843) (lf 927848737836482614) (lf 8117504250012521594950) (lf 1351843)) (node (lf 1477237857751474184) (lf 136350717116456) (lf 1477237857751474184) (lf 1477237857751474184)) (node (lf 16443547845) (lf 765688908842614796) (lf 16443547845) (lf 16443547845))) (node (node (lf 1140973579) (lf 3424585) (lf 6936741465019331723284) (lf 1140973579)) (node (lf 127555698237604) (lf 8264843985735028801552) (lf 127555698237604) (lf 127555698237604)) (node (lf 62127843385361) (lf 9150539918246993887276) (lf 62127843385361) (lf 62127843385361)) (node (lf 7449960527) (lf 1004423674323501094) (lf 7449960527) (lf 7449960527))) (node (node (lf 117108525703317) (lf 3195253) (lf 1098968476816900132) (lf 117108525703317)) (node (lf 62125695639569) (lf 6198808653873847435288) (lf 62125695639569) (lf 62125695639569)) (node (lf 16577650839) (lf 119861129461846) (lf 16577650839) (lf 16577650839)) (node (lf 16577650871) (lf 1004423676739420234) (lf 16577650871) (lf 16577650871))) (node (node (lf 51131384569877) (lf 927848736091652124) (lf 108864805060656) (lf 51131384569877)) (node (lf 1126003273486450842) (lf 783712101901647900) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 139103053766813) (lf 123152819290188) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980353213) (lf 936839987327189000) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 40133852274697) (lf 3522847) (lf 7305676342096147333132) (lf 40133852274697)) (node (lf 1026915284114751620) (lf 117660831105100) (lf 9003056058540317540434) (lf 1026915284114751620)) (node (lf 1053962173196812426) (lf 1116985074618302504) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577781959) (lf 1098955282677751820) (lf 16577781959) (lf 16577781959))) (node (node (lf 26939175854089) (lf 3211601) (lf 882808890990231572) (lf 26939175854089)) (node (lf 8633913991695749628042) (lf 6420241635954756255760) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438002440724053245970) (lf 138550143057966) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8255348851) (lf 111057050353712) (lf 8255348851) (lf 8255348851))) (node (node (lf 10268893319) (lf 3506557) (lf 7748524313849688014884) (lf 10268893319)) (node (lf 93696104730989123407855638) (lf 94568200896536) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136354475983000) (lf 102262098165818) (lf 136354475983000) (lf 136354475983000)) (node (lf 17249018101) (lf 1044956066809110620) (lf 17249018101) (lf 17249018101))) (node (node (lf 6936696433977169445004) (lf 11544059948) (lf 1044956066809086000) (lf 6936696433977169445004)) (node (lf 16980091053) (lf 981870486714122268) (lf 16980091053) (lf 16980091053)) (node (lf 1827035) (lf 1008919573745631310) (lf 1827035) (lf 1827035)) (node (lf 2056415) (lf 115454224236552) (lf 2056415) (lf 2056415))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 114362363281416) (lf 1138821)) (node (lf 1269911) (lf 1008913530592428078) (lf 9003002001051137835064) (lf 1269911)) (node (lf 1728707) (lf 6715389554328785485864) (lf 1728707) (lf 1728707)) (node (lf 942187) (lf 14966882367) (lf 942187) (lf 942187))) (node (node (lf 13624369291) (lf 3211569) (lf 8560136003903971360780) (lf 13624369291)) (node (lf 22542605918217) (lf 117660831318102) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405532717255) (lf 11543314476) (lf 131405532717255) (lf 131405532717255)) (node (lf 136355080093864) (lf 1044916484390510612) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 5570224147) (lf 3244381) (lf 7748569341049868779540) (lf 5570224147)) (node (lf 11611185293) (lf 119856431841296) (lf 11611185293) (lf 11611185293)) (node (lf 14832804051) (lf 12482871354) (lf 14832804051) (lf 14832804051)) (node (lf 13724918087124272316500) (lf 1004413780195098684) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12416458905) (lf 981891930814890000) (lf 1044926379994775590) (lf 12416458905)) (node (lf 1405189058262794264) (lf 136349643374616) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 53332555817045) (lf 1008923970718318664) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846315707) (lf 765693303332175880) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1409359877) (lf 3260685) (lf 1099005860212703240) (lf 1409359877)) (node (lf 1319069) (lf 917539) (lf 936859786321461322) (lf 1319069)) (node (lf 127007486173319) (lf 783718701655769128) (lf 127007486173319) (lf 127007486173319)) (node (lf 8929278100447367282850) (lf 120952453586952) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95117487743115) (lf 3506491) (lf 8560280119092047478796) (lf 95117487743115)) (node (lf 57727649128457) (lf 7600743184681767469072) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535523123217) (lf 927836086473424940) (lf 44535523123217) (lf 44535523123217)) (node (lf 16980418733) (lf 1044957720103157796) (lf 16980418733) (lf 16980418733))) (node (node (lf 15944596496389) (lf 3178857) (lf 6936741473815424745508) (lf 15944596496389)) (node (lf 130853629149326) (lf 8265069165716397735952) (lf 130853629149326) (lf 130853629149326)) (node (lf 134704470204565) (lf 14630469708) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 134153572876383) (lf 2023543) (lf 2023543))) (node (node (lf 14698373275) (lf 981891931351760920) (lf 882808892466626602) (lf 14698373275)) (node (lf 94905178124557991190806554) (lf 6346436651858344083484) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725718556749) (lf 981901273039798348) (lf 68725718556749) (lf 68725718556749)) (node (lf 139105067245789) (lf 107763145670664) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 4764852231) (lf 3473689) (lf 7674584201973245181964) (lf 4764852231)) (node (lf 1351717) (lf 107214866579514) (lf 9003056051943247773766) (lf 1351717)) (node (lf 58829979623499) (lf 837761894768394280) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449944167) (lf 122608700981260) (lf 7449944167) (lf 7449944167))) (node (node (lf 5301723143) (lf 3244363) (lf 846758097833033748) (lf 5301723143)) (node (lf 90068884478223274941366282) (lf 6420223621556246741008) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 101553901350691461298454544) (lf 9298140892434703007788) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16040911055) (lf 1004406082405629994) (lf 16040911055) (lf 16040911055))) (node (node (lf 7822122132367603810436) (lf 3252619) (lf 7748461263454904713252) (lf 7822122132367603810436)) (node (lf 1466419) (lf 8043483061248158040088) (lf 1466419) (lf 1466419)) (node (lf 14430150809) (lf 138552827412566) (lf 14430150809) (lf 14430150809)) (node (lf 70926621122665) (lf 945870277333106768) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 85837127663781805736280084) (lf 1008913529384468508) (lf 120959433146416) (lf 85837127663781805736280084)) (node (lf 33539064438813) (lf 10469605404) (lf 33539064438813) (lf 33539064438813)) (node (lf 1135030266232520916) (lf 1135043453861691468) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1007735) (lf 801734195516096520) (lf 1007735) (lf 1007735)))) (node (node (node (lf 79791760605864921497911300) (lf 3260709) (lf 828739301008605196) (lf 79791760605864921497911300)) (node (lf 88859811084653856798556166) (lf 123158389325900) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132458688525) (lf 954855487496159272) (lf 51132458688525) (lf 51132458688525)) (node (lf 1908841) (lf 765693306889125908) (lf 1908841) (lf 1908841))) (node (node (lf 44533509398541) (lf 3195219) (lf 8117414150532183326740) (lf 44533509398541)) (node (lf 26941055131661) (lf 774698305845559312) (lf 26941055131661) (lf 26941055131661)) (node (lf 118211795902611) (lf 981880382318772270) (lf 118211795902611) (lf 118211795902611)) (node (lf 7718199347) (lf 122610311200816) (lf 7718199347) (lf 7718199347))) (node (node (lf 14429642899) (lf 3408255) (lf 8117477209723059650596) (lf 14429642899)) (node (lf 101717107957911) (lf 774702706307989528) (lf 101717107957911) (lf 101717107957911)) (node (lf 67626206978131) (lf 117653516157000) (lf 67626206978131) (lf 67626206978131)) (node (lf 16712114361) (lf 1099005860212703327) (lf 16712114361) (lf 16712114361))) (node (node (lf 8117414155484147122316) (lf 963877534184423468) (lf 990899682107162674) (lf 8117414155484147122316)) (node (lf 516151) (lf 954848888547278876) (lf 516151) (lf 516151)) (node (lf 12987084341976450695248) (lf 8265123246295321624660) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 1153058960071049438) (lf 107764085309448) (lf 1153058960071049438) (lf 1153058960071049438))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 909835981346619400) (lf 1138823)) (node (lf 1826967) (lf 12483584058) (lf 1044942878306795580) (lf 1826967)) (node (lf 1026937276495052932) (lf 7600833269868454576168) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990885) (lf 122604941836296) (lf 1990885) (lf 1990885))) (node (node (lf 24740957888523) (lf 3227955) (lf 936856484028481548) (lf 24740957888523)) (node (lf 57727649128487) (lf 123156241973344) (lf 57727649128487) (lf 57727649128487)) (node (lf 8781650092566125297862) (lf 11543642156) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8255266891) (lf 765702102982148132) (lf 8255266891) (lf 8255266891))) (node (node (lf 10403094675) (lf 3318163) (lf 8117513229723985657876) (lf 10403094675)) (node (lf 26941189349415) (lf 138548129792016) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510330785989) (lf 622664) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905641320661) (lf 108864805265478) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1946378251) (lf 878287699444989976) (lf 891820489499525158) (lf 1946378251)) (node (lf 101717107875993) (lf 963853888912949272) (lf 101717107875993) (lf 101717107875993)) (node (lf 51133398294605) (lf 119854284357704) (lf 51133398294605) (lf 51133398294605)) (node (lf 9298289549712696230074) (lf 107762071797768) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 2483200005) (lf 3440913) (lf 6936642381429482881036) (lf 2483200005)) (node (lf 15100813465) (lf 16643981347) (lf 990906280384888912) (lf 15100813465)) (node (lf 1035945575395639430) (lf 11274879016) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564517) (lf 134148203995144) (lf 7852564517) (lf 7852564517))) (node (node (lf 95118293049477) (lf 3350935) (lf 7453223277486374420500) (lf 95118293049477)) (node (lf 128104447402149) (lf 6198808649475800924176) (lf 128104447402149) (lf 128104447402149)) (node (lf 53331750395977) (lf 94565516804140) (lf 53331750395977) (lf 53331750395977)) (node (lf 16913350828) (lf 1004403883113906214) (lf 16913350828) (lf 16913350828))) (node (node (lf 10182981046451145187346) (lf 3375473) (lf 8560054952304818077732) (lf 10182981046451145187346)) (node (lf 26941189365777) (lf 9150548910053085855760) (lf 26941189365777) (lf 26941189365777)) (node (lf 12617996332616565440534) (lf 16912449612) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16712130803) (lf 1004418178912763974) (lf 16712130803) (lf 16712130803))) (node (node (lf 33537051025429) (lf 756694358065217564) (lf 1044942877098836010) (lf 33537051025429)) (node (lf 103916399583387) (lf 8264898035527627112476) (lf 103916399583387) (lf 103916399583387)) (node (lf 105181121531399715726983244) (lf 981902372551442508) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 17249050869) (lf 990882084149297160) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 11208417415) (lf 3440925) (lf 9002749775282748817420) (lf 11208417415)) (node (lf 10773348921001831055364) (lf 116561319460936) (lf 8560280153176907939914) (lf 10773348921001831055364)) (node (lf 99740291179273090748661770) (lf 1008898681950765096) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449927719) (lf 1004413776973873164) (lf 7449927719) (lf 7449927719))) (node (node (lf 11745239183) (lf 3391821) (lf 945837291111579668) (lf 11745239183)) (node (lf 129204361732267) (lf 756683907067609104) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027440272) (lf 100067235512366) (lf 14027440272) (lf 14027440272)) (node (lf 62129454063665) (lf 1004418177033715754) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 954848893111279748) (lf 3506553) (lf 7453331372673524531236) (lf 954848893111279748)) (node (lf 837769598262853778) (lf 6420223625954293252120) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16711950549) (lf 15033303136) (lf 16711950549) (lf 16711950549)) (node (lf 13872528070710259417144) (lf 1098992666073096272) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 103914386186381) (lf 13087604776) (lf 936859778536783920) (lf 103914386186381)) (node (lf 1423205656064000028) (lf 123155772080156) (lf 1423205656064000028) (lf 1423205656064000028)) (node (lf 1135028616763703452) (lf 8043744299713359953998) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 974943) (lf 990885382684229640) (lf 974943) (lf 974943)))) (node (node (node (lf 2885787659) (lf 3227943) (lf 945832893065068556) (lf 2885787659)) (node (lf 127005338443943) (lf 963883583041880142) (lf 127005338443943) (lf 127005338443943)) (node (lf 1695823) (lf 1008898683024703528) (lf 1695823) (lf 1695823)) (node (lf 66528037642313) (lf 1004403881905946644) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 82209907429036952849055752) (lf 3342675) (lf 936856484565352468) (lf 82209907429036952849055752)) (node (lf 33538393350157) (lf 8264916043329066860560) (lf 33538393350157) (lf 33538393350157)) (node (lf 120410953375891) (lf 981880382318805038) (lf 120410953375891) (lf 120410953375891)) (node (lf 16443662515) (lf 107764085678130) (lf 16443662515) (lf 16443662515))) (node (node (lf 7896026202252887867526) (lf 3539327) (lf 8117504231320823922724) (lf 7896026202252887867526)) (node (lf 100617327796375) (lf 783709902878392344) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439179) (lf 136347495530568) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712016057) (lf 747674506507681800) (lf 16712016057) (lf 16712016057))) (node (node (lf 516129) (lf 94568939651116) (lf 8560136028093227171896) (lf 516129)) (node (lf 17248526497) (lf 85769423781916) (lf 17248526497) (lf 17248526497)) (node (lf 12987084341976450596896) (lf 1117009263874408532) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8658067553) (lf 107764488011784) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 1204363) (lf 3178761) (lf 1098989367538040840) (lf 1204363)) (node (lf 2214830105) (lf 622659) (lf 8117513251714218213436) (lf 2214830105)) (node (lf 56630687883271) (lf 8264916056523206393896) (lf 56630687883271) (lf 56630687883271)) (node (lf 1990887) (lf 6375735304) (lf 1990887) (lf 1990887))) (node (node (lf 24740957921293) (lf 3408183) (lf 7748542315054057996300) (lf 24740957921293)) (node (lf 31339370061861) (lf 136352529055856) (lf 31339370061861) (lf 31339370061861)) (node (lf 8781650092016033906830) (lf 7822239236948668891180) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1925323) (lf 122608701177892) (lf 1925323) (lf 1925323))) (node (node (lf 14161207443) (lf 3473761) (lf 9003056024455457079316) (lf 14161207443)) (node (lf 91277957943850287122137102) (lf 963849490866438160) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16443482325) (lf 14630469704) (lf 16443482325) (lf 16443482325)) (node (lf 136905641205973) (lf 114362363404368) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10537361555) (lf 13087473688) (lf 8117504232420335550502) (lf 10537361555)) (node (lf 16711622809) (lf 981868287690899480) (lf 16711622809) (lf 16711622809)) (node (lf 51133398229021) (lf 954876376337989708) (lf 51133398229021) (lf 51133398229021)) (node (lf 70926889558109) (lf 990873288056143880) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 11074183301) (lf 3178773) (lf 8559955859918876213260) (lf 11074183301)) (node (lf 303139) (lf 16912769148) (lf 1098993770953605202) (lf 303139)) (node (lf 57729259986953) (lf 117659019165736) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241445) (lf 738667311078342668) (lf 15638241445) (lf 15638241445))) (node (node (lf 774704907479523466) (lf 3227975) (lf 8560027921910960783380) (lf 774704907479523466)) (node (lf 1044936279962468516) (lf 702640711807500304) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 53331750395921) (lf 8043708252224643252268) (lf 53331750395921) (lf 53331750395921)) (node (lf 7584211051) (lf 1004411579695415334) (lf 7584211051) (lf 7584211051))) (node (node (lf 86321931657363) (lf 3482023) (lf 936838887815643172) (lf 86321931657363)) (node (lf 62125695688721) (lf 9298140877041540218896) (lf 62125695688721) (lf 62125695688721)) (node (lf 16577650899) (lf 136353267253326) (lf 16577650899) (lf 16577650899)) (node (lf 16577880279) (lf 1099000917913403462) (lf 16577880279) (lf 16577880279))) (node (node (lf 51129505521685) (lf 878301993364799516) (lf 936849882931986480) (lf 51129505521685)) (node (lf 138001260109995) (lf 8043555121041219354652) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103322218715) (lf 1008926169741606988) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249050813) (lf 91262686642184) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 13745036271623) (lf 3359007) (lf 8560036924712169029644) (lf 13745036271623)) (node (lf 774711505958748292) (lf 123158389325896) (lf 8560280156475442823248) (lf 774711505958748292)) (node (lf 120410416439435) (lf 954855485617045544) (lf 120410416439435) (lf 120410416439435)) (node (lf 15638257863) (lf 990868890211549196) (lf 15638257863) (lf 15638257863))) (node (node (lf 11745222791) (lf 3408207) (lf 8117369114535909539860) (lf 11745222791)) (node (lf 6862972516324592599178) (lf 8264898028930557345808) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1728595) (lf 116559910174766) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991730552880) (lf 122607894986800) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 5838675991) (lf 3391869) (lf 891820489365307428) (lf 5838675991)) (node (lf 8929061901273685835922) (lf 7822176175558769311768) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 136354475983060) (lf 16912449648) (lf 136354475983060) (lf 136354475983060)) (node (lf 16712130793) (lf 1044950569250971730) (lf 16712130793) (lf 16712130793))) (node (node (lf 103914386137229) (lf 1008898686447255592) (lf 1044949469739221040) (lf 103914386137229)) (node (lf 103916399599773) (lf 837755297698627612) (lf 103916399599773) (lf 103916399599773)) (node (lf 778331) (lf 9298122896727891165262) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 101158828245000) (lf 2105583) (lf 2105583)))) (node (node (node (lf 5033517067) (lf 3162411) (lf 882806691430072332) (lf 5033517067)) (node (lf 6715398561535624495238) (lf 113260637323342) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100949364644900102929465358) (lf 6715398563727063498796) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 108807456308923179341512744) (lf 1004411578487455764) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 936836693155233932) (lf 3473751) (lf 1098986071150985236) (lf 936836693155233932)) (node (lf 103915460059301) (lf 6715398548333900709904) (lf 103915460059301) (lf 103915460059301)) (node (lf 8929188018558074372242) (lf 116560447045686) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846315699) (lf 1004423675128807474) (lf 16846315699) (lf 16846315699))) (node (node (lf 31337759285257) (lf 10939924496) (lf 8560235096289913225252) (lf 31337759285257)) (node (lf 1107986125593821334) (lf 100065759117336) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 120410684874907) (lf 1008919572671742024) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615707) (lf 846753699786227720) (lf 8389615707) (lf 8389615707))) (node (node (lf 778267) (lf 13087653934) (lf 990899682509815864) (lf 778267)) (node (lf 17181409440) (lf 8265096193911231774748) (lf 17181409440) (lf 17181409440)) (node (lf 17248821457) (lf 1117010363386036310) (lf 17248821457) (lf 17248821457)) (node (lf 17249050873) (lf 1044936275599491080) (lf 17249050873) (lf 17249050873)))))))
set_option maxRecDepth 524288 in
private def p31348 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x179c2c345858bce16122c4c5e70b1149ee206927a8c071794301539388164e4a9ddc64501854dee207937aa6cf092c9b353b98c924c6a9a6c24726994cce1179332a5d7093497553b7807a234a20bc041082d4ed60508d34a76718ec392532782160d44993813aa76304c46a248558bba17cc48d896110aa0fb40cc92cf03a2031404980fca75f060c9d6c91d109b255442653a982b205a40b593a91a114eae13f82850cca0cba9d4cd4d0e6a0da29d3c63b0d124e9630f872490fb255443e48a39146240649189009143255445053a38466040a9d0c27f050200343098264a73f14840a8539d846a0ffa9cdc84512954e6633486610ef14e5e0d692b6a72b1fbc194821aa727016c3358438a723037c06d8028a71f188400e8282a38b43648e281c320f113fe20784fea717142c91e44e18ff617849c584e1120a241c4b68961123223ec2f981f30a714e3631c868c90bb22e442e538b833a1e0c2708572a71308cc0c853878f160f122fbc5dd0bed4e162f485e50abd4e0e0b48378a70324744a9c95512a5464e05a81ee9eff3dfc8c981c703923dca8c9cf9f03863e1a861c6610d113dfe7ca8f7f038a401227fc701024a13fa061c03b061e030a82ed0c320ba070c8c94885916e22129bfc20d042e064220cc04308314df62f485e50ac54dee2f385e909f54de633486650fdd0d461228350a6ef08ac0c85375881e046c27f53738f160f1a9b8c80307f94dbe20784fe904b245c412536d8816197c21a52a184921984140488ba542222a18fc0c9063d4dae3c583c8a6d3068c0f653678d5602441725365845e0fe2133c2470c92099a166c24300ee0b329b1c32d26c31b44366862ea6bf090c03b82d0a6bb2c6c5f0809f19414d6e4048400a6b3091c15a837b050d4d5e238846d246141be9ab8fdf01d641ba9abc0ef01e23df29aacdc11b9a164c6e3505f855e0a5482f53538de61bdc1e25351848601fc168534f848e0c2c9a2534d8c96010c132534b8c921c929a4c10d006e142c96892c90271211648b8844a68f00ec12f48f38c6e08fc47988ed126a2564437894504ae0e2438753458076099a9a1c6410f861c929a0c7c5267f147c3934847916e211a3cbc61d0c3e1e5a99ec6150c2e1e5a944c66b25114cee31c86610f0d126e2f284d101b2126a99cc809047a0ff299bc809047a0ffa99ac6c507e20cfc064831ca6670fa4998c80307fd4cbe36286dca65b17743fe84c90be94cae11c83fea65321fc4345327912a20fa992c7870ffe1fba991c40b0bd617a421c532184764c0a3b0c7610ee61fba98fc07f059d4c7616a82d708cd22564ac8894a637091c01f8264a633036407f53178c5e1c543585315824a140a1b3c3ef06cd4c4e1b69288a623021c231530f8bd21aec014819f04354c364b6888aa61717742fa81cd2613246c983c96110a91e1e3c387850c5d4c1611c930381ae040a131d13f231a0a3c7f240c3848e098a05fc0bf001e030a141c24905054c060438464a513092494452ff900e0e5420052fd8c761db434452fb83fa03ca082c23902094be6362826b063d4a9e2f580e3254d4bde043846689e31e342788586a5eb18e4979c69f0d6924864918920a5e308e408152ef8bce1e543f7441580821052976c71d0f914bae380812506b54ba606b81f1847203f20f7c1ef040e07c2973c63504ad4b9632c8051084d4b8e03792e190d620864ad8820a5bf23e44b68848a5bb0aa412a52db8f8e1ada96cc6190c2610d296bc74702ea0dea465c8cb12b221a296ac023001e1052969c50b021a04ea968c63704b14b3e11182050be6217c4b68918a59b101c374810d09d14b2e09d92c990de210e49a8842a58f232c4ac88288eb31d643b287eea58b1e64356870b0dc618ba961c15f0e624b060c292bf8eae4af6428892312ad4aee105820906621fa41be52b987de057439983690eae22744b68950a56f1e242c341578c7e09820a8c1570022054295ac08501714ace34392b18ebe4abe3b887eea55b1034355809108c94aae08b811504354aa644a895912894a9e369849aa54b17ac369849ea3ff09348ff487b8bd6126a40dc81b10f54a8e3ec86df12d64a864b6893691772564465480d901a22ea46cc93f11b1105e204841690ff256443f493182d6086a409c81311e5203e40789309133204c44c48bd901e22f294fc4090a4a104a94ec4090c96105294dc8cf129e23c2441c8171105105e323841691a7102431e8414882f14bc20b4817902e234a94cc7f90ea94a5e29292958812105a43ac95910e9225e20484149103225c4a78880a527091c1335291823614540aa528f923e20e649f88388d7705bc0b980288d6f1aec30a86b682e305c40b68028a51b059c0b28028a5171e240d28586a513016c142528787b64a1611783fea50722ac4b6895ca5031b1425e87fd0bbe08a42fa927f923e207640e893d0db949f608c835a8e5b0b5419747278e5a185c39351ff82321bdc1ad51fba3fe11bc8fd527b834206942334255847e095293bc7db03460f1a939d27724e649e46b984c9163549e626184ad1b4949de93b8dc7165613146ba5277965e49d66cd84bf16452cbe25b84bb09462cba939c4b9097a129c6bf527180a6015c10d526f807a1062936c03902a949ae935926d005a00c4818526da4d63e3401a8f72a4d700bc01980371ee9) (ReplayFast.packedGroup 6 0x4b42a04c0d7280f0b4c19752d19aba1adc69a8d6117b6501c3fa85b501ee0f3411e840107b20e6c68a8b8f03321e0410f87a912ce216c0e8809301424b42a03cd351ac2501c5ed53ef8fea16d40cd877f08961ea49f78574a80f1fd42da80f7079a08f420083d907360e4468a8b8f1a120fb40cc8781043e05743d4896710b6074404980a1162a134469f85e3040a031407e54058f52217642e8968a80712ec692540181b2040a9ffcd35096e349297dd2fb03a14ff63218410a7f308c42e58602a7ef06942c453f58cd610da9f7c8b712cd4fa625c8d24a7cb088c9f753df8d8634fa41dd3e50db90c763c0895f0d8a0b2c49b930d11564f7c18e47cb835e1e542c446e18262073a07bd3f701ee0fa45ed40f7988e35749f48d250cf634d425c83e71932029436d894110761b8458a822100d203da370c3e719320f7468a83cd188e35749f48d351a4a19ec25c86db1272221c17d82cb19ca0b2449b930d27ea0cbc36686d10d1e1ad432191d08db71b843e586daa7ef34d46928c471aba12e433d8d6127ee1fd4370894111b624e44a493f917b64fee1f286b6a7f335746b087f509720f342da87a90f0234541ec8c99014a11d29fbc7f5079a0d1c1a1833d162a326467280d707ca0f645ed8d150b6a06643c087a912ba2594455893d075a1b6416486bd065d4fd606280d719ca1b14165831ca7e7035c19753f1838a436a9f7d32d26134c240e853ed810e03029f5c7890b114fa61a183e71931212e983884aa7cf0e0420053e5a7b617da9f1c64504c14f8620e8444a7bf07f41d653dda79217d29ebc4a127ad4f6e4908940907b20f407a53d98da60cba9ebd3b501ed4f5632f868ca7a7184c30e86b8a7a3246c4a483cd07b234549e7c7810f514f361859346a79718f420845738efe15ca9e4c7a9278f252448d53ab853a45129acc9490f514d2631f8264a67724a448c532f834a354a98fc81912314c761178400a62f2054432530b840a24b24a1c0f30dba20f641e8942a5f31fdc976c5ad27854b9e25f8d34a5a3041458a52cf91622492092c1250e020d72962c00d0032055295cc963109a061242ac22310a94a0635792c492ef4d6414149758c824c5a4b9c5dd259d25c62c8928092db09249d544e18e6213824b0c223261517ce3fd85f292bf1fd4997495b867a4be24acc38725710c7e1f8831e92ab092499d494f847e4d2249fc699263d248e206931c922f00dc968490b847e4b9a45cc7ff25d9094611f8250863b0fc418e42d184860b42167c243059d116e202845a8beb17742fa442188061082213c403084d0da61f7836884e30904138426f848209ba22bc40508ad0dae1f7836a86cb0fbc1b2432187e20c8212bc23f04ad094e11f825284b308fc12c4353848a0d4a273c40709cd108e2018422884b100c2124429880610a2271c40709c513ae20384ea89cb101c27245758bbe15d223fc5e308fd218645c8860916322e445848a59172229241ec8b910790816491820490b7248c42d48db9246236a472c92311c922de491890a9077248c41d485192462142005c8b7001522d645b88b4912722dc4494873916e21ca419c8b71065209e45b8826913722dc44d4815922e2052489c917122520c648b883091eb245c47a493d927e24f2471c93f11c5232649f88c8911324fc44448fd92aa23f2463c955118d25264b0895e920f258448348d792c2235a456c9611159221e4b08886925325b4494481992da2062482c96d120923e64b688f891bb25b446e48ab92da22aa44ec96d113924d649a8948922324d448848b3926a22ca454c9351151243e4a7890e91d3253c47448cf929e233a448c94f112120b64a7882c91cf256c473488f92b6223a493c959124d202e4ac880a91db256447647d992e61f624b7c9770fb125ae4b787d8925b25d43ec492b92e21f62494c96b0fb118464948610924f249c3084867925a1842432c92b0c210816432820490c7218c102486190ce081242fc8610409206642f8204801720640054815902a002a408c8110015202e405800aa78b01042959294875f0fb41d743ab87da0eaa1d6c3ed075915ce2ef85728a73178429c45378bc214da29dc5e10a7511f62f1847c8903178c2405279897249e222ac40508a91166202845889d3101c27453c38bba17ca2f7c5dd0bdd17c62ee85f0a72f179c9cb52b78bce4ada9e0c23d26b549be204926e8833102420c53138cd64c4a9a2c24726894d1e1239346a65b08a499653518d324d42988c40d26214c563809314a5ef103497b4157848e055a980c40d26014b9620192e4882b102420a44f18bce13c29dfc03d112d4a5e31e9296a517171c945529f80824a7a132c24704c9097e123825e84c3091c130449f8bd6127a16fc24b05bd0b8e12582e285c3092c17053bd881a49ba2c1c5e70b05104e2048412882310242084469881a11a2231c40d08c511862068460a4fb093493e44998bd6126224bc5eb092d12762f5849c89f7103c27d428584920a12140c24905010a1e124828685cb092c1724357849a0d5a1adc24d06b5140e207850289fb103c27e427f849209fa21bc40b086d15262f4854886bf09341af4359849a0d621aec24d06b90b9e12582e68873102c21c4435881610d2218c40b086110ce205843288cb10342324467881a119a280c40f0a01162e2f3858a8b0f)) (q (ReplayFast.packedGroup 6 0x20e407980c503fa032c4b08d3f254e11ec3698d61065e4f5c4918b8f0b864ec24adc47317b64ed483a46c181ee4cdc6ac87fd285a11cc19f9425067e470c3fe9075284607249964473a8321b046ac8d5d283a03dc11c83f908e6088c1138bdb171e0e6c623833d06863394a1b8c9888e734d46ac80f7283a1b049988d610b5208e41ff87df07f235743fe8a3d147217d448e891b114225242398c9906860ce4a198c4719ca2f6c1c880d706623424a1782750e6a03f46a680ad01624c3a239cd5d1ab234d4a0e86c108e62f6c05a895b25d233924adc7fd01ee4cc46b085a90bea2474426823907f20e0419e8c4707360e445c78d0902ba03f410881e70252060a239c7fd01ee50749988d610b5217d448c88ab04720ffc3ef847319ca035ca04832f1a2a0b2446bc1991a8911ce3fe80f7283a4cc46b085a90bea246c46b891904720ffc3ed83f9070217741f8833d188e0e6c1c88b8f1a1205742248819018a03f404984748893342448d894911ae247445080f70326066c0cc8d531a2a0f1c1a792eb06ce162c3e784490f5206e423946c19ab21b041138b8f04462f6c0fb81f51aba1ff4a0e80f726ca4ccc1c9839b1a12311c4ad8ce528731adca1bc0b525d1256e362895b11161b72360cd5d1ab21b0469a5435833e068401446c1a83a4ffc5ed82390ffa03dc9b2933307fe35843ef85a90bea247448f88a1127a1b7436d87d50d861b1469f8ce501b20cc43608d24a7ff1ff42d585f51236247c4a4893d047203dc99883ff1ac21f7c36e87d10d861b143d48d3f19ca0f4c1ea80d927fd50ce07b823907fe1f7c9988d6107f20d0c19c83d5188e33943d480d70f9e50bc1984d4587a63512a18c15d03094cc611c933090c720e443148df920e237a9efc9370db94ea606280e327be250a51dc73f0fdd28de22586c908fd21f63c783c70df71bec3f747a3807e4a4a360c67b285e311a35fc681075f203c43542b387da038c369833104d20cbc16487fd285a03dc51d8a370b521e04996891d1232246c48f887d114222ac4a48839127a1e8c36e86db26ca1f5435f86c10c660e04a178c4727522e3c03280f5056607f412c83af10d21bac49353a9870208bc13485eb07264ea4944821b24f6127aa17c38104d209cc1cd8d09171e05741b4542d81ee08a4a15d3371ab150a68e7846f2391509e35482e692bf1ff44af94258126507a4afd3331ac208bc997932d123e24f44af532f81ee16342c9932f03d9508e362927ea843202c4348258a83f03243628942a83b1374a0cc0f7266d504e1e99412a7ff3264a038d14a5f714dc692447b8b564cb448f893d1072246c98387fd01424bec1a2833f1932339407186d3280e34541e9847aa5f7088497d80f30dba0f541e980c501921af464c8d15280e33929fdc5ad0fee17d29ebc80327394f2616987db0fbe0f241089406a66b501c973c7e5079111ee2d6878108f541a60cc8d458f020eb2498c6a105c1241617a906891b317a449848c99192247a443c145027e00a242bc92b106f23f429d40f781ee0fa49fd467190120daa29bc22900ce11f62fb93ad030911ee3fe93c92659065604f933481ef065441b93ff1ab2200411d80f709424b9a07bcd5d032a20dc9ff8d59100208ec07b92e685fb00f420940f7a7fe356441b84d11a7e1b0c0ca8d350ce232645ed80a5079a200469280f707ba0dac9e08d15171e0e041c8821f1a12057417e833919ca035c443847b0b62167c6a28d530a961e246a6841d0e6a14ec47f890311c6229423e8369089209a42c4832b066206b49eb447b843e221c0cc83ed0bc6074442b885310b2213447e8905103223640c188a708e604c46a9844908f635143c485830a96137c29b8d4c910f06642c685bf03a2354c4298905114d0bf607b819527fe3564400836b171e4f041c88d0902ba2f6c10f83dd1a2a06641c0883709a234fc69a8671193202941e68d25283216c46a2854b1a9a107439a853b11f623fc4818887127a229417e86db06d2093c337941b84d20b02a0cc1d1282f216446c8474a7ff4ffc0ca8bdb044619c464c83cd07ba34540cc8d350b5602949e8540386560cc49ebc6cd05c920de58a8837280634d241bc8371ab94b9e3e38602906f06549738d5917b619c464c8b15013e03dc1a280bf20ea2004110836b27822e3c1c083911a4a3424033815d27ae06144268836a5cf2c549738195162a2f6c3388c99013e08841e68d350b560f7468a819927a30744983891b0be14cd61a280c9059603cc99a8835a61a20d2968c2150321229e3c1844b0ae9226605981048ef70344240467187ce06566b08bdb25a235649e88c9907d606546ae438f8f2a162a1b5c235073610020cac195098634920cac3cd0b5a505c58a823907461fdc11185f5123a246c48f884d11424c1c4a4893d0f521eac3e787d10efa1dfc3bd86dd0db2354c19c85e7035e339406b821b02b23494319822301ee28ec51b8671124e1844453894511321c3c0ca83310fbe10041c0839b171e04c40c1419581ee0a241e6826904e634241b5836906a60e3c0958195039d505e11184c9068a027c99693e5123e07f441c80f2a7a335849688d5927a22f6aa0ac0b3015e00a29e8c5ad0fee088c9e893c2a8271e042d687f72791504611980fca81f413c83482eb20e95036008835aa81700e405d52d19012) (ReplayFast.packedGroup 6 0x23fa95ec15f2866222e95e818286f30cfc1bc888b063d4c0634f9300a9cb19043e08722a9c7013403854e18ef2537e3a8809ca8d700dc0bf82a528d55376074806ea9b7189439254d9801a00640a954d7809a05fc03854d586b20d5c30f8019050d534e03b80a8a9a317e426e54cf8d56024417354cd8062242aa65c00d112d532634c8456a98f004494a54c58c3a1192a61c56d17e5530631a86bf12154b86970825487570eac9a854bf8216525247ac8f510e152f640a8870a97719ac02d8286a97300dc0bf9494a96f1a7c97b54b5802e02eaa59c483255910863298420a96301fc34c8458a95f191c20854a98c8e52a2a56c51d082552ae43789350e1552a6294926ea94f1a7c35854a58c7a49ba94bc041252d528e3cc86b0a943010c3259294a93f04e49cd870ea93b19141879344a93717e42ec482d905a21b2a4cc5050821522ea458256a92f18ec394549582724b244854427887e194c0268426a92700dca48c1392592095a9bac53d26e9523e08d8152a91b0964a45c70f291324d443754878c2e004413254858dd61c3aa41c64904c90de63628378a9030fb43c08928a8ff2f3469383d31a1913e630f843509f14e461258249065913e627c85488df71bfc37d472d80524e44396547d806e09424b8c33f12e151ee050822103a151e632393bea8ef0cbc19882d728eb09dc31747538e621d4aa39c20b10f551c635086b0a8df1cc40af853a9ac308a40658d610bed51b611a83f8a8d701c4a34d2e104ad519e0d787950b0d519606980d50051518e0cc878107554dae1f0936a9a2b08f468a54618e8a0dfa928c59108961294928545f87ca0ffaa2ec229098a17daa2dc73502c60da2a2cc23928af0e74a2752878662500c3ef9286a8ab16b40e8545382be1cc429c54518b6a311a9e3c2a522891eae9e387aaa89f201c2004c4787a6311a8a9d44f28a2454c15091c0a8a30abc1549138a89f3f7c7ff82a31f55513648e891f12a624f43ab87d50db1512e2fb9447114b229449248558b562152a24c5130a915116111819b0b2a4c2698493c29acb38245d68d65288a3672a15c3872855511e1c3815d0e660da2a22c67712b1510e398943312ae248448085f703e614e25e1d441199e16545e154418b2616b45df543f87da1e043618928a87b05d42a44b538b262d4aa1dc227030950ce3988754a8570574a15411f8246047c10d543189da159a604c5a90b561644604542f893e134aa16cb47014a2d52a15c7fb08fb089c23e5425801a005c06054238346086aa0ec5c10c0550660d183c8a813019ca1851a78da6038c24e513ba27641c417891a6a80b1a1c16153ff810a4fe635082e2a7d3068c9b953e58dee1ca23e8c5b50fea088c25e93fb0fa235329efc2210fea0284a0f469192524f7a347c68f0c261a42947d28f01e54f7621b849ea7b305040a4802890c7218c079531f8bba057c98f85f6a79319043924271809609c29dac3070d6d34d63698d34a7630c1c4af84d6a753019c0c253358d520b92997c4d70c054c5e11184bd27f54bee3bf87a886f30cfc36e416d82da0de26b0c47f1abb238c48f4d5982320d5a6a9c347068a308a4b7c8a512dd35363fb93dc9a8b0cc413a827b074134fe207840d0b0934d6071833090bf00640a6484b90be06120e5c84b0395250e3fa8221013e250a41bc83711c134960d4821a9a2b20243014d098fb61f7c2c48ce5842221ea51cc39108021f743ef8a38993321740e84c4783321e04a0281d090bf213442f481d831a05423e8c91f0fa220725edc04b0caa4c5a58ac85d0f4d28f61088588947309cc198821506f9256e1ec895a92c30b4c4afc0e327b1248e134866f0589027604e8d5c8a5f050c2b144738f260b6c1e44449a78e4f0a07bc2110205027669a93e9013903162979294813b031407b809d05674cc435b40c5818a027405a8922818b031404e80f72661031635b8bdb1ac234d451c89610b6a027423980f705660f4c68a933704724cac1fc895b1ab21fc43ed8d5d070233942ee85f507e20cf448c8c4707220e6c6848b8f02ba112497880c510310ace5ed8d611a6a25842da809d01ee4cdc995895f1ab21fc43ed80930bea246c983830903a2064c0cc82b29473258404e80f7266e35649ff8d5c92c303dc111942a92bf0274491c47302091b068128fb305223f1a0e6c131039911ee483891a85670f2468a41fd90024fe204ecb1503fa4ccc35b80f7045e0ffc3f88d5d26ca0e0499b8d59013a0d1c6238391073634245c7815d25f5027617480f7045e0ffc3ef87f11aba4ccc99b8d59285a257c672895b1a2a027404993a906120cba04ecd6108e641d4997932d123e24f469a809d0dba1b0c69f92a70d3e0aca0fecd5d17b62c5423981fd1932027c1a280bf20e907f607b93371ab21ff45ed942d0d8233940fe8347188e11ec049895b1a2a066469a85ab265a4f9448c892307a608046b093d710062e3c1fd8d25070214da4add3c905a60ffc103820b266911ee1a38c470d82339407b93371ab250b4239847b1a2a066469a80a10b564f9499689191246039c7c1447ba79211ec10583fe924703dc99b8d590bba0fb40cc83d3103235849eb8803171e0fec0ae83911a1111ee9e482d307f60c4c15a832a83fb2f6c3608ce501ee4cdc6ac87fd285a11cc4ad80931a6a16ac99691dd123e))) (q (q (ReplayFast.packedGroup 6 0x187400b8468975b0bd47794baba7361c4204bc097175a2e9c2d68baa975b16542d08bac9a8f17a42f38db70b2636f25e9c5e90bce351c2ca8bd284cf00fc1334fd18c864f127e7c6111e953f367d885f49f7b08641068643277e03f27ddc7fd09924cb47d8d3db0dbd3e6e0f985f69f270d1c1a2839b18353e3e04286a10d6e0f741724f7f886610c40068613112d394e18b826e9c5f191498d4b538f82173a4b3c5e90bce259a5a8c6f526f52d3e0f385d092cf046c27e48f3881e4c5245bc30d27c5221672993931c89219e18686578c8a1e8a308c5e70bd6116634f8460875717942f387c70b9d09b63ca81af07910816a149072837708d41cf840082b7016c9fa4097969e2d4c5a8404f872e0df2005d3fd1f76002c027804300823e3408686e90a0a00ac007815b1f62119c2b584e911ee211c04b415b808601047c685050056406204bd2d3038a3f6a027cfbb0dd24ff4282802b047e18dc04b815b2a7a11641a7804f05e2245c434887110de21fc4768845126a13a496987110e1e06d40e287f30efe1ea44b3895d116e22ac1d58574809f00ac04b8fbb0c6e4ff4282815b2a7a08fc374840704da245c4a7886910e221bc4768845126a13a427392d30e221c3c2ef815f037606d40e287f30efe1cc43d4896312ce23f445b853b0aea01e440a804f040a1474717426d88b200ac04b8fbb27fa14140ad800b0dd2190c01e8041001e0ba432b826d108a4b4c7eb82e5076214747bf426d8c6e252c13644598056025c7dd863727fa14140ad800b0dd2190c007861105d20bc422c865785d218dc37481c502761ae4422879912961c4222cc50508b23f5c17283a306a622544a2826c8c2300ac31b85052a7a08fc3748917129e21a4438886f10ea22544768845126a13a427392d30e221c3c2ef815f037606d40e2877f0fe61cc422c835306a20fb41c392c3030a212444e88ab11f22064494945b20d214ec18d86570522014413744598a3a3fc20adc0971f7618dc00586e927fa1414020802b001e056c17a8f9082b7096443488ed09d215ac2338f9b0ada056a04bc00b1f764ff40078041021a044c7c980970a0a1ba431b802b04b221bc49a87110f32107e32186b084db1c443cc86b8812f0ba417c82f11f2a552c7c7400b9f764ff4021804100561a4c34f800b021a3e347cd809710d222eca7e815b8a3a3e7a04bc637012d002e9fe8fbb0d3e1ba42828043008200ac006800b1f1a3e6c11f863700f2056c434809682b71874349840711da249c40584e70a66107c442409784b20bc43508f8e80174ff434f8505008600ac80f8fbb0c6e4ff400582450d261ba4282802b080e056c48b894f10d221c4437889511da249c422893506a2139c96987110e1e0e1c04b81bb0fe6194c961415b85e20bd43508fcc80171414021802b2a9a554c31b953d02b621cc005891705e21a847e9415baaa618dc021954d0d3e187434986e90a0a190c015840711ee253443384e70e1e1d2c04b8653083e056c48b825705e20a2434686a11fb1056e30e8869101601e4a80901c812f003430e8533086e1a7c282802b202e11647f9400b8056554c31b85052a7a010caa686930dd2101c423887325a604e448b82570376071417880970016056c1368611126a204c388870f09d21dfc3f9838925721ea2136c2890c3a190c006826d11e63f443508fcf2a523ef27e8cffd2a923f42479c6e90a0a00ac00688f309ce14cc20f84371fe5554e021869f0d261ba47d8955311e2233c7ed94fd80f211bca7e55538a0a010c274856d1fb5553611f82430d423e9a80fcfb1203311647ed4ff38a3a40627ebc51d1fad3f6e28e8fb69f77555480f80431f7601047d1810d27fa1414321802b0022003c26f869f08ce15acaab887f11da13a4a87860f0c121b8c7f9953d20125534aa98fdb26be0e8c1ae5557a7fa01047d1810d005620fc2829557027555560208fa327fa1414015955508b301e408681c508de15b409d883f117623b422c860f09d15566358861d0d3a1a6c3b09500aaaf0714aaac51d2059554e17482f11fb65546350954aaa7b0be4a9e4f99827613a4476883e910b10dc7cc42cf8d3201dc178845911aa22144198873059e02a419d8254aa87137c2c69542aa9f0be412c554d8d420c1caa4946705c9552e1d882e4aa931f1caa0554783864b4aaa2c7890b05550e2c1856d08de36baaa0c6a1060e1ae2a9fc6a10d6954f60e192cb04b154ee34f8464aa73187414155378d56119a1d7c3af04a954d62fc84d2aa67017c05355318b9e06942ec552f8ad21cec2b0552d85525332a95c3b106b91096329843f009a1092a94c36d050909c632a8270aa4f194c21f8680aa4b134421a552386da0d6aa90c8f7108e04e2a1ec7472879547e30a8613090610d400b8464aa3b00d40188f80aa23044c1a9951104b1546e01c81552a33007c0605517925254564a88756aa27007c05e5511912a21a29a0c76f2681543e08986ef09d154363b78728aa170d4c44d8866aa13148440e55078ada13a2a82c87504dd540e008801f0175540631c8686a9ff1d4438754fd8ada1162a7dc43f29c553e6329867e88af20a445d8456a9ef1bd49b754f5821a4b4c38885a109d153ce0ef80c0a9e31dac34354ef8e961c3aa76c3130d420b9aa6ec02d29b953ae41294e2a9d3187435854e791c6) (ReplayFast.packedGroup 6 0x194c75b87e10fd619bca708eca928f194c79a89472a9a554c0178e26aaa73cd49bf89470ca6195475b954d1df6042c2f285e91c3a252e2b0817f0ca61954302860d0a0a04e41ef88450a46252ca7f8ecaaa9b1934a774f35842e1fac1bd86550ca63adc302864d0cde04a480b8e71054e3c140bc8e1d0062095c438882529de3afcaa684411e6a0f7aaa6c071008e0b1c14254ef8bd217ac2184e1d8bd217ac71393931c393c162f285e91e0a149c2b04f359c6a3cd2782c66f0fc217942f487eb29dd3ade2f485eb1e0a4e4c75b48858bd217ac442554b90ea207aaa1c6250c2e1ac2a7ec6250c2e1ae2738c5e90bd639c2499d2dd202e24cc20b8e9ea997021417154ad83be49b2a20c76f28814e1641388c292674b7428d93850e9618d4320841707be3b8c1518681126621cc12982f305d63c2c7578ed2a8830634a205385a70a4b72a20c52726f94e162f285e90a4e157a98dc41725bb002471e8ff31cf94ae60f085e50bce14842e850698432083408150178012405ca4e8e3ca02f527494f8e4e9d0b144c5a840098c220022707c4d31d09002600490171c1d3dc617c8f70a02f14842968fbc9e9704640a64f3f806a18d417a82a304a93c862698f2084df1954025829d04dd3a8631a92dc9d2b1ccc4944e878d420b92738c6550ca639b674a93931d4139960c693f49c1f3a0c7078e7d1c6a39b25a7c51d075514a62f285e70a5239945a74e6d8a363a142368479087617ac6b54e0f9cfe205c73e48658bd217aca658432801300247468e8310ca39f24a3c5e90bd619543298e6d272639fa432c46f0bd2179c2f5939b1d0e15b440b8e7f1b6e368c20e8d70902f17a42f58f7e859f144495c4009859e00243cdc5251f79002680b82cf0011182e154890a8013146c2f285e91e3a3cc4004874b0ea24e1478143df8bd217ac32a865302c33af49c98f1880133cc49e28f250a0e1ba428d86331c1e176c1ef80091d3e08fc0b0860b0e1e251c40786810e130a8c77141618a0e15b43748633080a53f44688817126a204c432870909c613a432786510ca61e6c3cf816110ad002631985070ada1ba42028e0f0bb63cfc27184e90012058473894fd11a2205c49a88650e12193c32886530f361e7c42b4e718d3239c47694f3f91da251438487a110ce3c2a1efcf31278a3c94283851b0fc21fac04e877907be3c6460ec43f1c490f7e0c693c51e4a15b403c80930bd2083410985e70bd64e4c21884331d7a184c30f800d008e00641208e25005a0a7479f8ef906ba49f40a6839903da0f7c98d83b1183a3a7c1788ed29e7f10147a5811310213b2e2f485eb1d964e4c79f5017a0d2405a9c2c18d0acd41a62928f28a02f3ca47e7c04108253ef63f087eb270a552a7b0c2f51ddd39c632283030f452efe76393931e710b3e1678ccf082e3ca47388f1c8b3717942f3859b177d39c62378b5101261f9c2f2820d0426179c792856d2a8636fc2d285a71b8a39c45f94e7985ea3b8a73ac6a10d6539c63e181ec999f41a4aa54bbf8b4e36fa167c51b0a4e3a0c7b082cf0a3239f2167ce8d0126083410981e908de179c743856d177e3ef47358635059e39e40e48bf2859f00d41838e71059e39d25dfc5e50bce2efc66681c9288239e43e18cce9f7b1f84106830d07fd3dc631a8f69806a09627b0c5270c820ba47aacf552526010c73e4f559cd60bd473a4f4b8ada543a79dc6f702320d72133c30304cd3cb63208eaf8f86550228dc51b202e5532495c95312552d3ea5485e5041a084c2f38417169d39963e285ce8a37146c79649cb8dd22eac969451b8a3638d47aa451b8a36272c732846d1f9d272e28d85e70bd64c447a5846b1d223da228dcf2d0a363a447b4954d0a223d8471a8f550bce17ac9888f4b0ada272a748c03d295938d62f285eb1f7a13524e5c5e70bd6368c2f28dbf095635c228dcf2d0a363d2c067851d1ed2399410682130a4a3a440f481c50bd217ac5f68bf11de62f8420e8f3a8a37399471a802d1e5a554c7b8851b02f2083410985e7080a01e47578f692a9614442928f611d2207a4374856d021a07144e58be709d20184408c813102155562f285e90a3a1582aa9c5052a9b146c0bc954b8bca17a42b054ef8ef2159aa2dd3810ead50a63758710a7eb14849be4fd386163f4a9e2c51512cd4e160c6877927094e6e28885e70bd24ae627e937b253b185ca635069a6fe407e3b79384a02f148c7964ff38c864efa7e8cd31179e1654697451b8a36190c7964b538bca179c5a9451b8a3639949df8f2c8a37146c79685231fa219043088f4b1ed211bc04985e9041a084c2f39295082e004474881e909fa0714a618f609fa31f0428f90168a5b1f042f285e70a5a173a28dc51b1ed23fcc7e88f2c9fe73fcc04983ab8bca083410985e70ba20eac0f34eaf9e5a2eb6321882f8a3a104228dcf710c223d2c03c846f1d5e2eb428d8e91038a02ac4178843203d3abe0198e910a373cb43088f710a363d8429285071e961f9caa1451b8a36259a5d6c2e91e5a190c8348bad1d5d41a60219292a03f00cc0e2850d027940663128502a02f17942f385ce9ffb1bdc1ae4ff38a3a3cb27f8d4ef0acd3f6e021929c819f179c2f5846308c2003c30a9294819b0334067880a9faf1b0c065930a9fa719249a248f38bd2179c4794ef38bd2179c2f584310866)) (q (ReplayFast.packedGroup 6 0x17162e28cce86cf1ccc1b34e0d857a18fc1624d25810a02041974ccf89da333a3d5c7fd0f564c5a667c1a50b0d31b6035838328752d0631086190d0d13e602c843282df00640b784f8965f1a6c31c862e9653198c21a4b2580aa086a257cb2f164a2ca42578da4964b13142558b2496572d0426284c3096e2caa5a0cc6d168212e45944c6d898e12ec6e34c61897e13246ba4c1da2a6300e15582b1278d30066018c1d087e300260ecc03201e10ec8094c03a01630042209226980348e4220843d24552e8637d835c971f17ac06c821a935b16549e149ab935626b43174b5387ce4cc25a8c6cb0c5d25de3018207041616243f2887a92cf0cfc06484c9251e4cb24a3c0cb096a1b0c2404933811e15ec233492f810a0b92442c5e71a4906ee40381ba904708bc1fe4709a51a0642339c223039d174e3fd943286a31bac1a845298ada11bc5f944518bca17a42f38bf11802164460143b18b262e82167c10d2a0d05864a98754819f04d43378673019e307449940cf8ce60ec474f86351d0a3c942948161021a00dc0678e4f2a7a3c2c3e182cf089b00dc9658256859f17942f381b3038a3ca428f85d2819f0ec43398e9f1d0a3c943208529006e04340b08635047e04d41678ee31c4a10fc02680cf103e21a4497806f1d420d1433f40cf826a01342f394b71e3a033c1248403101a23b4212880b00fe11442268ed309d229ac630830927fe1a8437194748ce7148c3398129199d19ce337931a876319bc80b8129128e19bc80b81610a523a1406781351e4a0434712843f005e0ec4781817f29ae208c42181388763405c3b78673056a00ec1d88e4f025208341098f0b03ce070c5d945298a521c2471282af1dc51c26144934c8a5322142948129128e1c2474f45298cde4b74a208528928f148c6674885854e0ac470d43b187621fb410c82170fd619243398261001a0bfc1f3832f2696187c4bb43b18dee0db41ad835900320ec242bc4d31ea119ce32482b504c919463fd94448a533b7c1578e20819f19bc06792dd0012391475e852505f9033e75e8e350a523b14067851d1d8e04d476186510c223b02328c5e70bd611e42b6846b1b45033e0b081350bd638d4761843b019e3b0423c8d788a534e6c75e43df847e245c994893e87630db410c83b082c314140b08b5107be3c94284852888a7129c635416182c200dc1ef8505026a0b3c2f485e70bd63cc42858f2509fa4dec083801f0dc618942348f1d1c4a18d411f8403009a3844434880d1016249c229842482c30f7c33786510ce63a7c0b085050bd2179c75e8f25056a13f4a43937a82c3141409481608ce719441ef850516a23c92328c3df0a0a14242858f310a532d4c79444198c9254321efc6430a0a04d42f485e707be194493784190ce638b428585291c7119ce094926b0a0a19cc753850b199e3aca339c43f0c6a0aa433994e3104221ac7084673855218d428282cf02f2095c435880f128e1a02328c6510a0a04a466786731eda142c7ae46738a1a14247b246518a0a17a42f38419a98e13f21efc505083105863f085e50bd21fac9bf87790ac504d670e866f07be259c80b81610c9604d40bf8eb710ca3bea09acc6d02c21444713851d0812215c76586510a0a387433783df12ce405c01781290fc21fac9a68135056a3adc9bf87790ea22e3a09ac0430c9619cc75f8ec7026a3bcc41f8ec111da541a42bc1610a4631b209ac673026a071c0e2929310ae0c2c4424c6d87be259ca50816092cf17a42f58e6c928f1d2c9be43df92ce251c76583df1c4e387401882a90c6a17942f4866f0ac23ef40bc92dd0ce6142ca48496787be389c4a38ecb0dd2387401882a90c6a17942f4866f0a0a058429292dd0ce6095ca48886f02f224d47f849479c3a0aa4337896725ba251c127852728820b1c61e49678252259c2828cce92cf3874154867329723adc3b785e50bd231b470e82a90ce600c4a4a43df87be3a1476543df8bd2179c207931507be259c706850509fa4dec94e81609c1b387415494cd10de24d401886eb0c6a17942f4870f297e1d2c636c1790acd259e33793c525b905862f485eb02c1252e08c8154928f17a42f5894727263c643378009110a4b7428289671c4e17ac2f489472726105c76585071e723a4478c49478cde4b742828fbd0cde00244428ebd0a0a1c06323926e8ce7043408586731c4e1c041ef48578bd217ac4a5479b855218d4a5c800528d50ec61d8896c8ce717a42f38107021a140c71346518bd2179c37486eb1c4e4c541ef464f8a161c3a302cc77095631b21efc5e90bd6251a167c6530caa19bc33983df1c3a0b3c96e94410f350b3e32986551e0a3b2c1ef8e0d0ca2193c302860d0bd2176c2f3802f203e39c4708886910e221bc4768845126a215c1678e2690af043428584e7027213a4387871102be1d3c3bf8856a03f1954329867307be1934a778efb9df63afa79ac1c70f42272a782c3df0ce6148c80f4efb856a4d32708c2a904ad38362f485eb1c224e4c7064eb9a912095a75ac8211081252e78693931d71251e77d93931d6919ce32a86531d6e17942f4894711e638743398129005e4dfc713810d1295389e2f485eb1d8a4e4c79b46739c4e19543298eb71c3a0ac44a386050cde405c96e8e711e0a47fc018817906c2095c43788a9071a19cc4994e278caa) (q (ReplayFast.packedGroup 6 0x50aca1d86d7165321444ab931e95ff4ccc35b43298c8a18e4163839d013a0ca457f88a3191d2bfe19486450c720b0413482c70722190cabf8c8d06720d1457f86d304ea2ca4a8b48a3868a2c1a194c6450c720b0413482c7073a0e441c081790c8619043ef8239297e4dd4a0483ff0da60ca435b87c7288a134c67f854b0a62137c04e8d011a3a33eca2988a3288d340625086bd2afe19dc94e87311a0133fe04e87df04720ffc9ba94090d6e0f741f483cd012633fc5e68d1b0262343467d819902ba072a67fc7f909424dd404986bd2afe19dc36c894111b633f45e5847519fd20de41b8480a5bf057cad092df030956b6398929cab5704a429855a182be5682ad4d1650542404aad3c67d00d6404aad2d5a5055e0a8c7d9436782ba0d9aad2d1790542409223ac5b108e9568e3fd959eab431074398853aab3f089ca25559d8ffa17daacdc7fd0bdd072e10f81cb03054a763fc929cab3316fc2c4420184021202abfc6772afd565e21f915eab2b19dc9155469a8d201b2ac9c6532981564637692870181563e95581768c1700c421f804d00de2084435860aa88b00e4a2253ef9a2e4fbc68f43bd877a086aa5fc6150c261b543ef823907fe0e44a5f558d8e660e1c3ab522b8ffa48ac2fb558b89863252a18d4310ad156263ef93fa8e13186c30c8708ab0f147494f851122360434931506d80623a8421f804d25c5419e0ba837c9ef33de4833843f20d956164398254ab074ccc393558189862bdaabfc7f912b15416a828868aafb131c2568af086d322741b4557b983e1ff41c08395073e535c5aa551181fa54440825579905a0952ab4c2392ad14bee0cd8c9925f555de0609495010a55c4945556989a65022447c0e50c62184c18a928b069255c4447949510d600ac12a5567aad2559aabac55315e955ce0508c14902b155c0a84197832e2052ab8c7e50fda1f7c3f48ebf272955beab395692adb559c1a1834715d1559eab38c44aad7135c68a5569992e0d045895567981a0d145684c8998260d1456b4ab999120d0c55c4c89956e0d145d74c0b959e302c6108af906763222ab2c6132ac2185430986d52ac710d406f832aaac351ac02d86d31651557e8c883451ffd55762998566aab715a42b3850f0a91464604e8aa7070e2c0a571cae3068a31e27ffc09d1a0e0e1c5c64fa59f4a3ffc14b8fc09f4b0abc14a919085270aac1498fa4a9c3020ca704b01868630da567cb01068a0ce41a18aceaaaf554c62c833519e5554e19c8343185553be21f904ca97f53bc9ba546b80b60a0a95fcfa5052e3ee2302c60518b13afe02b94be9ac31ccc95f8ebe8ddb036ca35411187021f7c35e8a33013a28bc6ab8d3d06d60e442ee82290ff6032c5c68d071ac217dcaa983ef02ba1ccc48e891911422064494944706ce044434b86ecaaa702746ab8d3d0ff608a425984811aba17da617c1af034a0faa580cc2f15c20cd45804c2f866e0d04617554d80b2151421b554b980231641a08b22aa8f2c4c19b8ce2aa7b551c5708b23066a54f45805547866e0d046178c592a7b1b4c26d843518013d960178f64aa671b4c269532189a24c82a8bc4d71801544611d84d2aa1b1ccc0ae930aaa0f1feca7fc2270bed53be143800d00ae52545c754e183ae02e2605cc0b067a0d1c5734b6596ca0cf45aa54d7a9c20cf463f94d7190d53866078c1f29af057423e54cd981a31f619e8c7ca81318543099408a98f19dc04e4f939f262bd2a5fc3730509302e566833f181552e602d8434a92b020c0eb80c0a7ff154c21853e198260d1c57648c5883a4f8429d88f91189306e60b8c1b1825232646485f6a64308ec30a861326424ffaa48c3b705c9306e20e8c1aa90f1fec9c9547795460d1c5aa46ed8dda19641d4950aa8eb078c0a8546b810a0caaa31d3af0bed517e20e853aa8ab0f741ae4d539aa62beaa22c7ed03be507e955814ca6eb4dd4a0ec21501f9502698293ff8206036436a53fb847210029f6c6d309b14f7e3c1933aa78f0cfc64553c598fa0cfc57453a183ca02fa9c9d45b0bed4df624292ac95730d1c55c53758c2a184c80580fd171e035c36a53298a3e15a298fc7330ead4c6e99b83ff0472137298bd3810bed4b2e3fc92caa62b1ccca8b52cb8e664a7636c8757251f254c49d528b81ae0caa915c91f127a1b628d8c7770d1d407e6108c230cee304a80bc3250da9402e103821101f93fc699b84d89ecb012c137954b00dd3d4611681e69e6b00fc12f4f0b8276001c0554f05845a03f21a8c10b06a13bee19e8caa9397142c4e54ef38dde5442396d3910e593b7e9b094769da7089c98f4d4581be3512765c33f283d3b1e31994fe9d8b142479a4ec3806a54f26b0c4b31ac10de636283789d83088ca2a4ebf844a50221e8c4c127bd0c761e8831c8a6f131429b4b2f8cb62cba630c4c518c126b611189ac92cf08a44b34ebd806e095a167c509059d3ade0199546946f034451b48a7833a229a759c247274117ce2ee85f29d4f1fec4ac4ea180623a822cdc5b10b3509c614e8270809f05a40274e8587a6518a738c51526e939b6118941c927f088c9fd4243848624fa48bc23f122d391618493fe9c73179c9454e3585e60bac8d84e2d807a4fb2713c64b269d38868a9829f055a3ee270ec40500f254cc4054e1ba5560552708c65b0cba1fba667c22f28bd) (ReplayFast.packedGroup 6 0x12b425c8d2896eb04c461e4b6b8da62daa4a3d42b1626019c6914923844e2a8448e89530ff60574a2589472855246e19283ca903f23b440f4673870e248a193caa10e62516a097c327025d13167e382a1224d07ee2d38131044a019c26285f116ea246c0fd86728e6b006c21a40d181a212ac39a4d538f821ae269ec249048e0af269cc61f0c4a1b52483c5e3114e1e0c4834c8b82ba1ccc4454319863232260cc8818990f06ac1714c7f842a040a491c22715424e043fd892298f3081c1ff4c6d82d6157a618c13111152ca65948182985312e44474c17807205324b5c69b0d65241e483896a9823196c3434bbb983e0cf46434b7d8d361ad25a8c6cf16a115c62b8847e96f30e049e04b758b4e04c42f88181a75a06025b6c015004603025b2c23d28ad28e65b295a093eb00e40a74947928e4c7a4cdc391147209cc95d4923ab3e248c98f49999332266c31749f393e627d43174b6b89a64c125b2c73111f254525b1c6770cfa30825b0c24b04924a2a5adca2f16cd2d5e37a872896931f143934b478d9a2d1606686b49603354c66a4ae39c420aac8a94ae18fee16a42f74a3781120b8a46fc8a711be28da56dc58b041e1522569c15d18d919ce983867290bb034439ac1630e69073e42e81ce957334ac2518d38906f1c1c61e444988924f3a39ac41d0e6a20da554c567155215a255ac2a305163f2a23ec7f708f92abe086844c955313b4a1e4aa5855e0a54150912c9117222c3aa416182c2258a550c7fb0bed236e0508bba90ab0e041fd47cfa75e17c223ac17506fd0d062c5850f0bb10cd615090be819b1f7c1a080cd06d611d43e783350fbe08d4200839306d621523e7c341192d11d61a087df019a0dacab340cd819a0d045c643ad96ca0d0c19c8b56868318e43208341288a02741d687df08ea08e41ff86b70f8e3454250834127f60e441c0836b019a1af45c1888f16fd0eb63ef847506820eb419c86410c7251141b580cd0f9e554c5be47cf86821f7c23a93fb07220e041d6833906d6033435e955316ee2de45708b7488eb0eb41a283390c8218e41a094450fbe0dac06686450d7a2ad45558aa50da618c4557955f15c62aa21d6c7df06820dac0668b668683033431c86410c2a184c35e8ab927820e0456d8343068a0d0499086d510aa0e4c1d686b716ba2d6c5b19333097250b43fc8677168e1b644a0929d11b61cc423a8b610a962d7a1a0d3c107021af46058aa10f9e1b4c0dd839306820c9c5698ae3895a223a56dcab92782033430a861315b64c8436a885507262d9a56dd3c107021af460594770f9e1b4c0dd957d064e154c33b95ad1f252ae606687df0d7a55b49fd838115720d0c19c8adb03760e4caa99517185230b46188ae18986223a56dd55316ad2ae63ef956d04720ffc9fd8381019a18e435e86b726661f1c55c81bb0726554ca8b958b15b60cf4645888f18fd2b6e611888f181d2ae65b48b5516da2dac5b28b490cf6130c2d586d309a6497a376c6ed280528ce5ec81311a8528be5dc81311925251e7b29462926f05740af8c4a911b0ce41a28afc8c630e4413982be875b1f7c3f4834b872a1de21a0cadb068a305a193cd5306862b8a088c04d084e4e1403740cd864e033464b9547019a044499b86d3126d04be63c8341168904463228639025e0b1c19380cd192e551c0978639064e033432094450c621b4c93981111625072e1c882c6825f033419386430c8a18e43098c0b0da6136c93995a518423164570953d2a964584033800d002e037cab2956105ea4a1c95a8f82819b0c9c69183270fbe4fec1c0823907fe190431c83ad288a0e444a386150c264c8436a86b707d2325c1ee80e505120c541a5888d079a02746838a2f1a7a28cc6998bd91a260fbc0ae85e3014a087c0cc81cb025e04ac09880cd1a8621842a589032b42352a4a3c6390fbe4fec32295690da652fc16043ad864e348c1938c450fbe0eb430a861326421b549fd8855072a190c31c95a701390eb61939553192e0cd66228329866a338a193c329075a302c3698327266e24dea1d86b6911f19dc9654327875a0ca43e78c0b0da6190c32286390c26136c9398c0122c2569420d95652ac210d4193800d002e4a1c55c92b5043e425c17a8c1f182e2b343fe85f71aba251a3e7d3e1068632221d6c3290c2a184c3ef93fb075a0e543e7885526421b5242ac7df04720ffc9fd86150c26035c35b83e907ba4dd4abb892f001a25b494547cf86521f3caa995168f9f0ca43e783430672554c61347cf8fbe0eb49fd839504720ffc1e683292aa61adc1f483dd10aa562c3e7485580d6303c60f8c15175e30440ae87fd10a91f3e1ca83812af6535c19e87fd190d0eb604e817906521f7c9fd874b07420ca41d68b01191d0eb6ab587df04720ffca0486b70f8e345425083dd27f61fe41e683810652190c32286390c2a184c35e8677253a1b643e7893711564dd48b2892f251655c40c9888f06860bac1d68c34911f1f7c11c83ff0d6e0f7430a9375125e4fec32186392b4e223aab5d4092aa71b4cab454098c2a184c36a93212811545eaa98c13067a3202a04c6150c261b543a5817901b21f7c11c83ff0fda4dd4a0484890d6e0fa41ee85670ad205d4a1e84ed0436047c04181b0a88b1f7c3f4839d0ef150ee3e3956a9a3b4b6c68a4d018986565267fc15d0ff2))))) (q (q (q (ReplayFast.packedGroup 6 0x51ae3c4959886cf0e1c1b3477b8d921dea0b7c73f02dd419e3a39066a7d319aca3543e387c64fa270ec02d1c39542e122950aaab318e4aac55198cca5582a64c23b0c0506061138180a57f196c31e868a995f32bc65a84b1196d49e635184609b8f316462b84bd18a1369e6e39279094612ac6d34de78c721ad26e3d2790946371a63bc4b918ed128e93c84b70946379a8e6c59f0b5637ba868c08f0afe06c262ed1cd21a1181623891ca88a7181462e84bd08a5474e868850d23a520ae473882aa4ff1ff493f959aa34b035c07e4fb79f6e4afc154828f234946563328280978b1ff45e24aa5954a4652a2fc10520165024a2f50178cca405a8e0cfdf23820a748c44c5d98c612c462e47cf844e1f3a6fbc67d0cf637da51cc6770ff228e29cbc07f29913f269cb953a9f6f3f247db82912055535e3218b7ca57f460c14e912a956b4a349c44aa5954a2ad495f544b8eee1a22a09c2a51f7d4eae89e863723a544b6147912ca32b4eac7f591951f514eaea0993ab2241504e154828f231d500e7f582a71f5147368e9850b23994fde0089518a32b0aa41488fbea24b1ba43884fc3a24a401c7d682911f8544968ca915d053a44928cac28f055246529edd1cb1fc610f48e353d18b56088c9e853af8cb64c5e31c868aa61b50f42b35307a39647442208fe2a5db31fc07b8103171e14ea971cfe323a210fc8e351278ad2157c0b5854894e3449c25b84c314e1449e53684b9152d1b0689386c0a5c3172430151a18cfa19ec6e55127a3420a741549126a34345e414791a0a59f3f548da8441236d462e800921708824852896c04b1f95420619293069f9700c497182569ac70134025918a9a0320b4128483b844620ea67fc5951b5d31b66368190991704c410f8387191520ee3fe883a99cf004c01080c0907712f441d4cd9ab3a19dc7d84cd78cee1b7a644c5490acd0d963998364990f4f6c36d4c298ffa20ea5e2d27f0be1073610f81cc96f74e1c64393729633162428144ef8ad213bc2b347a98f0206640e7c1cf0f512c0e49f92cf11ad2ace0d494d69557096c1634aa18a3a52824fec7311f95174e3fd93170ba527e600c81b080bf1f7c1b5805e928f42040748ff8913b112c84e4855824a50f202fcf650fbe333c02f434f8a4215a202fd3af1eca1f7c3f4805f07220fec20093c107b20f9c10e820906f60d3c44e8855178a0cfc5ec4855813a21546af8d571a26504c1904855867e339cab8885519b1227655d809d160a2c5c58888559d0a4b3c19046e18b661b82190c7f325d9017e9d78f6500be0f341ec83e710aa0274ab683211a0e0cfc66b4321913a2f646718d131abe0664190885325c234ca44ec387067e30a242acaa716062c4c04e919115761fe458b8afd160a0c844a8931f0cee2c1a190c89d1156511c18b88d6863344b446b405fa66e017a031c5c90f91017e3ef8855063255c418c956d063202740318c610fbe0ffc1038f650fca0c0c1e48229154224642ee805f1a0e2f646718d1307de05740648c8886334ebc58893af2b164ebc7b28063013a2a9c3ef83ff040e08743f28afd06060f24550891907e21fec2ee8b0315762c140ae83192895018e4fc957113f23d94031831327be1f7c1ff821d013a0b249d786bd18c21fec4a38aab1a0251745bd891901924c34a0d8320928f251cabd8d011a0d27e69d78b11275e562c9ef87df07fe087404e93af0d7a27e45598d01155527e6abd8b071a022c622e0c5c127ed25662cb890690f3506c4ac41978d361ac2031c7df1eca4f7cabb8f65061e0e443ef8f65199e4f7c9d7806281cf08a455040639ac6500a02fc229154224744a988a112321fec2ee833f13fa27e45e28cd707de057467f959f06ce4c7ca3180e700be018c137810b1032065c43c558b962612f4584557d8d5e18baabdc7fb2836567aabbc3fb06160b1aab8cce1067e355aab6cb73067e2e32193c7fb064d55aea818c16aad314ec2a452e18b6a51ea5ccc2070c050176216805c928f336c19f894696ef4b840384aab95562e6419f8b76aacf004c01080baa96b08241be4ea78dae3a9a6b1c00d2969251e4a38d62aacb07b429081e6a70b4e14529955f896e298a56dc7e50fd22b6aaa9c311266d552e2988568889316b4224553d8c821ac2464c23b01b21344080444591921112a8bc11b029d4ebe34d8f650fbe4cac11c830d0622402ca048b8f275d09c643a8270a9af535c2c5551581b21262a6bc58909e61762a5fc03125c60942a3bc6a505cd517e5c784d2a8b718ec608543b8c7a3042a16c22d016a03f2a0ec66308615026104941ca8074aec1604c7f841231fa9d7c6d5275e199416053e18bf249029efc63918214ebe3f287ed0fbe384460886150da94e1625584a514a14e062da85a11b7d4aee3f287ed0fbe4aea9bac6a308c93e6e33b924091c31bdc9a54481883a120447088dd11fa24647cd945e8103020c040821aa6774ccc05f43b382420ecc1ab453b80aa10d2100c731083a080429d53218f8e4cc2983c6a505c54b2e046821aa5774de414352b583a6030207bc20701ed4a7601c80c12507007c0a74e359c6a45641769134a25b4a0c9e749ad8bba4f7c4d64fcba67617da7e3c5a90b2634ba4b9c595033625ca7c9c38719ad30a635e8cd719ba30a466d4f65819a2df2447c387111d38860988bce9abb) (ReplayFast.packedGroup 6 0x36da6fdc4a30bc217746fd85790af7363c25c8dfc8af315ec2bc84a30bb617f42fd8fcf0922123c940954d04354a062ed95a69f9f176ca0e4dfb8946177c2f08dd39b1a224e25c8dfa894701bc78385df0bb61774250869f0946374c2308467001e022c44b8f2b1f9e127444985fd1be53f3e2ef85db0bba1f7c3f295990aa237ce6ca8dbf0972380a6e9c4a30d3e023c2334d878fae07e410187cd258135b63f4848f0a91224e2a28491043520ae2f185df0bba37842a58dd2894715e40378f070bb620bc79595f1094515de0079282894700042bb84a3105515de0008f0700de15dc449882f1e46142c73d8f2b0af21a7c20685db0bba117c5388d6b1ad929c65388a5c9adb103439f86bb0a92197c24792af0d0d35ae0378f2b1e0e00042ed8013005600fc74e86370d621ad43de82e92b3238443a595c72501128e2f185dd094635fa449c89311d6170c34f8f070d611cfe32e873f0c5d329e2ee8d3091d71774473cdb11b0e12e46f948938af201bc78385db0a9617ec2a884112b323caa415c5e30bba36942a585bf0aa2367c3d1cdab0e0e36a234ccde30e0e37922dcd2e51d39133622a81c511a224442dc406fabea133403745c78d3a1a7c2c141cf8262073a267c69f0c5d1336266850527f913367838001099a225c02193fd0a3a14447188ea91eb654b447a84e2899b3c1c44b8001007a133427184cf08e2396c2e0c51127f9133e2ee8d6d1f9e152c6b944cd808600f478395ef11de239c47b88730bc61774a968e3f08e203ac266434d8bc6177c03f869908b501beafa806f069a5274726434d9e0e177c2ee834d1cf6133c3d185c11b2a35cc23680a508e23c6c5f48f270d3e171c35c45c18bc6177c35a869d0d361a7c78d846d1ad635c424d85c126b91e8e2ef85dd1942329c654846d08e23c6c793869f0b7e1ae2267c0330bc617741748303061a3b847688f090dae03bc03b81c3099e20ac053434d9e0e178c2ee803f0f460ba477086d701de133c475889304ca0a241a6406fabea3a74711952d1d3a0aa401880010c661784434887110d62034412880f08423c5caf28f230a7a35bc0ad8ebb0caa012c33f84c100dd5796438882510d223b42ef85e10dd213ac00295e500dd57de30e86b4abeb3c1c2208e232bdf225c9df84111c2a002caf74f078c863c1aaf7c5111c55579e08c8152abcb03c477052e59e7e3b82783cf070c723caa783c6451d3a3b8478385e30bba1b5c71180f1099e23ac439952c9f9f17846b744558bc6177c22a44e38bbe178437484e29e0f18e4764cf2b1d27110471148e9922e132e9cf8e7a80033cbc321800108224efc28e8e6708e23daa000ce372bde178c2ee95e509963c1c7e78e9302fe57bc47588271dea03c41558000899757bc71b88e91ede132c76495e718a1132e47484cb1edd3b2614488e91ede38dc475887325ca3b2415a952d1d614b96af788eb104e3f3c7498e37005e3cbc025806f01d63fcc73348e99f9e3a4c71b802f2bde178c2ee88e905120ae477a8ec901e2012c266806f104e23aa474ce372bde178c2ee92e5117e23a4af2d5e509994b96797863d2bde17843bb95b50d1a3b2432f92e51e7910862f185e10841132eaf785dd0bc6132aaf9c2a71d79115603c8454abe317ec2a89598abdf3cbc71b8441087a3dbc79e95ed8c7a197c44b800d086e18f4343854d279557ae0e285b889cb177c2f0810d09c9132e26586d71de93f3e7978fcf0a4a3cba487c04d084516de2ef85dd11e2243ca5185b6abd3036411c8100abcf0abc77a55e581e23bd2af1c80307f5578618193f8abbf00b4037464b8086192c94955dd8b7e3452aedc73d0fdd54de0489536aba3016cae855138e761de2938c0112a2546de9388286a367189c30c86b89fab46cc8db843f1fa95766aeb8ae9014a2aeaaebc0a101462ee246dc0a311b5565e7d7959722c95756568806716b1574e5c18065160d57463358434ab9f01ac0348aa6ab9b0ee499a55cb8df60d62ae4cd272b82346aa46c6372919571ea448258ab8b2904ae08a26ab870cb419780df05095706383809c8dfb028c55d46f98dfa1be43f755bf8c86225aadec0db065d56ee28b93fcab73198414255b797262c6c0328c50a7ab1ddc9ea46f18de61bc43f755b58572430aad9c76d169156c633b88fd0faa1d5aad7c7390e6e18baabec6ad2af956b61e69336a6b708ec9ad53a9900e4fea03ac225275101ce3fe8229099217da000c075000201ca637cc6f18a95076218941d2b4f199c3f755999c221a1a933d5990d1d49664048cce99af056c19886d3283931c633b8c449283092419947538cee1b14638875292774964934856d24cd23f63fc8cd68dbf1b0c3fc86770dbe24ec4a088fd2b4d4b260b48190826700dc12b92c90265501612486230c36091ca0255a791ca0802accc2bd0cc21a1a39ac6230e69565630f853aa3a7474c8e7528f86da049a638d28f0dbd31be638867718dd33661f2932a827b1a7435941378ff2130c66c40cf819e146a001c13d000604daac5c65f0d151d8631c861d0d3a1d84344557b847e0a3c0259577a97a0942ab6c2b923613f363fe82231f99196e32d94f0aac354c47a885d8a7e307140e490cea35b4fc483d46db8cf61b6a80bd07b05e246b21e8c33f07a10c7619c831c89c3163c27046a58d4a405a970c80125c1)) (q (ReplayFast.packedGroup 6 0x525c79544cf8bbe177427a41858bbe1774267818509eb15446a841858bbe347c0c285df1c0e12e46e141858f9a080c0fc85df0fae000468f86f50e0a176c0c284f50de2123ca1e857b11162ea425c8b9e8af72e241c38d0289eb1bd42ed84f4830b000437a85db030a13d60b581ad9ada1bc20c2c5df0002347c37b86170c4a14142b4818525ee23240d64185825214142ef8131030a0e041c392d71a05061600087050fae177c0fc82030f9a12843aa895710a2061403a844109ea2b1497b88c889eb08c4301841125ee49ec7958f012b66079a267c4a1254e000437a86f70dc615ec78d8ef7099e13d42368e4c8af7185ca4c44f58bbe178478d8f231c9a044c275929b08a9133e2ef85e11c8a3fcc78d8f231da2044c275929b0699132e2068641099d124610884910b1512ee1c38d60835b2e7c25d8ab08353370c25d8b3c8003177400084cb0bbe37ca021c49709321fa410a85488003239c02184cb000206a42078f070bba15ec53884f4835317842ee84a110f6125c06c853d166a1e346c7400191d2239c26580431e0e1774250857b128a102c000887b1196084454e806f8f12162a000c8e70086132c2bd84a1128a10b42058f070bba1f94365858b035a06a40008a5d1b3600a46b984c11642226435a4001800212e42658ca68003010c3f2858b035206b447386cb099615ec2508945085a102c534806f0a0a3c1c00085dd152e00a42088d6b1e46142c73d4a6d8bc217746a44a3d892e12643f28a3c94d3160c2c287e519c90e3e0d7838e91cf132c2bcc5dd0bc634ea037c4cb0086178c2f085dd14da15e40378dd91baa37a434cc4ed0b865512037c69909961774473854f0a9a12847838043099615e453685dd0ad250c4037887b092e084420585851196170c54e406f8af2132ca188569008601bc78385db0fbe1f942c195990a3a3caa2bcc4cb008601bc78385e30bbe176c2f085dd094237e46f08def254e153c2a68d95174e38142bc8a6918ea21ec3ef87e500be56647784a6d8996177c2ee88e91aa129a62ee85df0bc6378452bc0d9167629562638e0291d3132c2f185dd1a761284783804309961a642ee88e910f6125c06c840b119625de52e8991097629b2474cf070f32065a27ac4f516a11a662f085dd09961a646c7478d897636e234cc5e10bba37f425c8db88997178434c878d0aae132c6c18dad097237b2449c4a111d217846c98dbd09723802265c23d0f1a157434c85e109962e745cb880589722e92265c4a10f1a20143018699112639b426585e117e22f9425c8c0489973c1c3c685571126104440284a11cda157409884ca91271a6444948e9900229523c6c699008600042f185e10f1a224c2df85bd11d225dc6e88dfb0946126a4bbca5700021c1c4bb4a578bc617846ee8d91094612ec24d8b3692ef00042f185e11b26377c25d84a309362ce2474cdbb1b7a1c1c6d648938bbe17846c68db70bc2177c449478d8d32177c2f0878d1ba51e8e4498db68f1b010c250878d1a1225da3c6cddb0d3315442a580431e0e1284208869910021e343d193df11d229562df8b9928d523a62f185df0bb629ac6d18a69092e150c21587870fdd1e8e783854b082201bc795478d808601bc78385db1e563c6c2358f270f66566234ccf070a9610443c68551008601bc00085e30942295434c87df0bf63f3c343865f092e1e8c25c8deb0b5e3c9a34cc78d0aa2000434c87918f2257046e748cb892e21ec29e842b042216dc2c547918e0e34da34ccf070a9610443c68551008601bc00085e30bbe12847958f1b08da11ac7268f2727be1e442eb81e11cf6142c791853d092e1a623c8c54b0822154c2ed8e6d11961ae494e87911cf61fbc285853f1e45232e174830f06123a74768834d119623a252ac0010aa2152cae4498b8a861fba4a2cadb092d1e362a580431e0e178c2ef85db09422b0c2fd89451af2361452a8a570b7e128c24b854308561e324a2c54b1a56152c56185fb00862ae478385df094212e425d8945094616fc6f849458a96177c2ed84970936102c2a1842b1666262c3c6c7ef0b6f1e343c8862e89473c1c0cb40438942128c68a806f00863cac021806f1e0e2c7c251806f00863d9c78380010bba11c42db8f5f0a2236c494a850d00823a3a2dbc5e30bba128c03780431ece11c46d285df1b7e117478380010a0e16dc2714043994e128c78380011cbe11c402193b70d3e52dc4a2857d0d6a1ac418888030f91251634f8f230a0e138c47689450d6a0c441878f091d3a4a0e31b85070f424492021ce4d112e1a7c9fe802b008614142888e3f0d6a396c31b82e909c623d412c4e5f89463c1c0008e5f252e225c7458411008614142888ea91eb61a7c27188f70d6a21cc17489169cbf128c7934b1fa77e398a561c4a11a29117e28285df0bc212846ff8565100a180ca6482311586363458f8be508be02842d88e5f28163a2a561c5e109762b0c2d88f269bff15746c884b91bfd376e2f185e11b4235ec2f085e30972376a2bcc06b0af13f3e7b3850d1e563a3c6c3c041252915e61c48d868947128c2ef85e10af615e46e9cdd31b6d15ee2f085dd0af636e22bcc57909463c1c2f185e10b7a10447e78d7b25033c5c21e8e229f9f3c1c2df845d0d612ce659c8707166d37ee6c184bb166115e625185df0bc217746fd8db90af2) (ReplayFast.packedGroup 6 0x120c44b800d001e531421a4a6d8c7a20ba534d4eb10e12976139833094af0e6ca364a55844202847654a3d8b424bea22fc80708bd215642a92d694771854312872a934f0aa483640ab80f2072423780aa921318e4358426f862e09ba471c3e707fd22be2f48a3a90b7235c0cc8b03115e128442d810101263b02453c6fb06bd11ee32086b4833b112c3c1819d114e11ec48481f511c611fa4d2c645058d25de374810d293d25d631b954e92a3003cadf45f5821a3b0c3048f988aeb0fbc0ae886088f717d423d8574928b02fc7bd494187b24cda19bc337019203ca475c299053a1d5a474c3e72bc5239e9e9938c91971fd49e74895900608e41ee83fe906b184c30f872a863f1324643932c85bf0b7c04492ca81eb0d1c13580c90d8a0c7c41a80f4851b0a341478fde9127504c8c44073867e1b143fe807309923ec20cac221032920de41b8c488f231e44695488b934e269401448659436027451195a11451217634f84668d071a0c342862e9057563c10d48058c52186c35c47d78c46186c34347d3806a096441680a68f9b18e4358861d0c2a1a223d1c6290c361ac23c6c6270c321ac2365c61d0c2a1a1a2bdc24b128115e607480a886d31b2442e41f38ff619f41c2826b263e4e4c4a881f306d113d69f89033038e41c2062c0c51e5113b6181825e818b03147ed8eaa894712f466044618bd217ac27a40c5818a3fcc79440c59c6603147a38f290bce17ac23084630c2a4b52062c0c51eda18dc73084a305423bba251c079080a15e401a84ed047e09544348f291016128c746929700110316730803509da08fc10c85e5041a17ac77780fd054203a42bd8f39080641b428d863b0c223d1c03c8f29018a02a423684d51ea503162bc88291016128c7468041018915ee794864710c915e62f485eb009601345df44ed8af213b43208eef05e63abc78944ed89da15e676c82eb1ddd13b62768f611cc113b67b6857b094615e427682e9010a3ca43658eff0f1a22541a983a31d0d1e3601b863710d2095c77782a3276e146a365c08505d255422bdc57905d23a3477782f50af517f631b8eb9224915ee7308085007253ca2bccf1305e63bba251c10d0216128a276c6eb0dd2128e77f88f31eb91266086850b0dd213a2249c643294d080ea82825483ff1c7c38b862e83f31b443f7416b84464c22000c4a10bc21f3410181f903fe177c2f187d30fae0004382816b092612646eb882b0aa615445d18de309da2ff461883811a2a128c99c87c51bc913b62f1849902d6177c24985e11bae15442a58001094213b227ac65f086113b60fe8726893312642508d1509251266249816b0002178c2f085bd295e12642a8876b1d9235ea24cc4930b7e16f43c6449382d615e20d6cc990f4d05ae000816b0ece06b432087b70e4912463208722887708e41fc41ad82d600040d687670f6e1e320d6c00103531c64312953c830b125c248887a82d700040d4851f030a05ac47541a98bbe17740c28d51035212840d68a690a7a28f20d6c1a9030a06b4108849308761f8c29f8586835b06a40c280010bba128426781ad0de629c42658000835b176c00081a9035a1284267818502d617742658499150906b637a8587041e06b224cc1a90bb612842768587041e35b44a242378b6e18bc22e8588835329b40c2c0011586147c0c2816b0bc212840d48b3101b208ec08141a98bc205ac0c28dad01ca37ea0c2cac30002147c56180010bfa15445a483fe82d70614250816b03521d2c28284990c0608dc2b2449989321f0400044a382621b8444583cd07024ce224cc1850e96232a24ac1af0f2a0f1a22fc39f046a0ff20d4c16b14d906160b58a6d02d614142f084a1030a39b40d4845f092a15946ff8dba892b05ac2f0855d100a2e7222fc16b00021414a5781790aca1dac76441a980021414a5787050fa607fc0fc87cd0bc235bc6c88be50aba1dbc5cb81310352224c6c985bf08bd06a637083cd267106160b585df0bc236342ef816b0bc21e8a0b5c5df02d603640c28495093215440d48d988933177c2ee8b3b14aa365224ac5dd0bbe061424a8d95030a05ac24a85df0bba295a24ac505000252bc24a8185250213d224ac16b04161284301874b0a0a00042ed84950de253920c2c16b0416141400084a1030a154430185bf0e4d06160b58185087614fc0c2816b08761cec3f185db00021bc4108850529ca161a21dc0d9042a176c25087ef0876102c21580010bba25dc32085b6887715242be8496830b05ac06c82150a0a00042ee87e90d9e1b2c24a8549081e1bd424c85510ed615ec0c2843b1ae512663f4816b042a12542a480010dea103c24980d90422141424c946b1e0e1c8a24cc5dd165635cc0c2c5dd1e0e2d4454b84c1132105ae47381850942133c0b584a311d212620b5c8e70942133c28280010ad205ac4ba84a3093212746b6898b8dea132a251c001030a128c250853d0a86262c24787c114d1262e3c485db0fdd25d647385dd14e125164c5849c8947061400084a308ba54f2474c45d081a00042ee8a7112e9128e25084a310f5239e2a885050002239c39346e18b662c5437048e7830a1284aee48cb8a0a1e3639380008af7191c94a80130c5d13d62ef8d1e830b000428294af0bbe061468f44cf8d9e10ac24e443b9e5610ec78b41858a0a061426780011d26))) (q (q (ReplayFast.packedGroup 6 0x292a25dc677097527961f889e4952318ac30c86270812188420789ab152226345478a8b00ce19dc6c18f9a96f3019c1128b7925bd291e205840f148e50f453b49838816103c4c14a018816103c500943d14153646205840f0e621ccc6c848e39006238a6e8c40b081a1284258951514a5220637788809b87036424f4dbd82b2283a6dcc6c30d8a29f46bd8a0e94270cfc0ac899d0376284a6dbc80707fd03d603280f49b5b130452a4d8f87e205644ff4d6b84261fba440c113074a0d4c44093509a3f17842ef84ea97fb08fc01a807928412db6403932a93cb056450249c5900e0fea4dfc6c50d86281c6bd8a628dc3027c19b447d8b22237a037c40d081e01ba0acc15908fa271406b8239137e256c370933707fe1f7c9f982c9137a290450c8a2d10b70f4c42d46e1937e08e400e86210dc2515c97f8285151a4a2a370c09d079a18ac30c8725002a009c4f2814d137e256c204840f137a290450c899f0f021fcc0cc821f0dc214c497480930b1a311a370c21f148257143708a2693cb18ac01389bf12b60d7406b801d0c421a344f2828525160cc43ef932b151b0c1497449e581ae0dac52b94110fbe0c149f949c5935205624dfcb6d25d126a63138b530c321ad24b4c5bf1a7d214e2b0952f0a9111f60ac862b004e008c3139333286e11f41ad884b05ca4fcc3ef8dad250911f6999899b1b5a035c0119437250e08b400e86270c420ffc1fc87df2a524fcc42582e482b335ec4e2858d1302056423e89bd144628d4361885313ae0d1c6c79259199e28b44038fbb0cf20272429c981146a08bc2c686190c4e4ccca2b8a41013a1ccc35987f51af6288c36185e312b6496450c8a2d29022464996484b87b635aa23ec15908fa212c4de88531b6d22c61ba828490a728541c9899e909711f44019333132e26fc11a8d1e88fb11f499989bc895308bca2b447d8c3211f431386b288fb26046bd862b004e102c207895b06ba2854a1e899b114a26f45208a231452275c04e925902be01941c48a2d096611f20acc9c5130212a48d9895b02b2214c50a862b004e0d746bd840b081e50f44cd88a5109601944eb484b8442288c50c8a2913ae02742f180cb07da06640af83891095214e0ac91b312b626046bd8a41143205741f782210b1a06641e98a230bc6032c40c885328f628820acc9811af605640658a2282b346cc4ad89810b1a05644cf862b004e0d7450a868d846a0e4c0b48bfd06f505666bd868d12b605640cc8a188d1b17742f085e314fa26a42a98a7682b3256c0ac899f037628645208969013a1fcc6c2415987de0d844ad82210c56007430c86270c42102c20788b110c205640b18db9050a279434689a11356235c2a482c90fd20cb2346c01d06c2188414281bb0c32005413286210d1a2a324f2c6190c4200544f289b5037609943468aa49b73267c205840f06d61f742a48a28949b10342078a4d071e296a51eca4114561fd41ea8a3c895312a46c74a8d954a275a527c8030f8e0fea254c1b30046005405d84a91389292e525943d151912a659c895b1b7226042c68d7b0812136452784a90142425a527c221004e007401180150816103c5398a6314de293c44587fd0962178c065932d07da0664769892514ce15d46ddd43d148936e66c78d9387ce4cda4c1c983287a26324e2c9c513012a7e4c284090816136c60049c59b26271254dcdb915361ff454f4db98ff21fec54c4db7845e0fe46d6c6190c4e0f943594d99845e0fa49b84d93a6661e324e2c023002a02ec4e24d91937e50f44e44d618fb60ffa5d4c3d3175134fe206840f2a8912a625f84a914f9273e3c08c86938b363c4e2878d1af6103440183e711c64cdc1038d3f15322a545408d6114e527166bd8d8f0f1a200c1f388e3266e081c26c8d3f138a288420684c101424274511844b1455271620689c7138a273c92889cc9b1f186431386b498f3200c1ee8c7926e53636858902d01d247a26c2c3d3279d360e2b690289af71b4c205840d01c6127a6bcc20f041207aa6b7c40908164904808843f245135b607192a49ad749dc9424d6189b249426a6c39507f522961ca873d06f6082497f4321844e0c8445283669a774a2469a4d1f872610023dec7bd0f661fba684c64107790c661e983189a0708e497f4ce5a66e1372660c4832a75140637c8500985f30bc1dd8796994f316419f8c2a99331ed49e941f38e6607ca0b5c1990b560f3c052816a888b1ff433b84449907320c60a833d196d321e2d682231a9930c634d869d0fdd2cce59983fe980b184ca744b018dea1caa097c12f16012ff63ee8400877b4d8431786a1065d0dde1bb83bc97e328cc5c64bbf8d361a849f94ba98fee16b418c4b9d9a6a4dd45ce4ba78c2a536a5d2d5cd07ea1fba5d1c20b0fbe0cba5ced2ad06591c5638a871b0c5d2e661f29364972f082c1974b899aae12fc5894b499a6a4ab259ec73b0e8e0e8259cc3e727ad2cde55985d492d703344b54b1f8d422c7a59ac07901512b0e3128ac29667082c1984b3181b2034c23241b7836e042409d4b1f9d0e0b840448330962b1f04a9e492f81ae0cc229cc6a1061224ba23fc73102be12d436180cb08fe539c29c44758e8e11d256dc23525912b0e16b936291b7236c5764ab988ce54e4558d53712be118a54ec61f0c2e1a1a542c2852542014c1974a71aa3e) (ReplayFast.packedGroup 6 0x26043fb80c912e505564de8a15043e008c1c189d713d251644c08a35013e28f2073c3db104501d640383d907f5010e1ee95e28047288451a80230c32189c07386b10812010c2078c5d00ea009c00a933302a9039e03a862b0c321ca2011c78d0046103c39780750816039c8934023813a1fe40218023081a103c0b5878d03e612f4100819d0b4617bc2b5838f123a27ac4a9847d004602743fc87570cee293223ec38111d106763c6816b03e612f404e87f9008606742f7891d12a6027403a86190c4e102c20788032666174435a83e711d22ce41ff83810ac608243aa85490e0a0cde3f187c884030ce41a2815912fa225450141f38c561864313862103e627cc19c8dbc83e705645078b53067e264a0cec5a30b2e2a4a0b5c78d01cf008c073815914064cdc19c83e713d5039e07393368223490484d846f2465039e30c862707c21ad2037c3ed0ff20442011c78d0046103c71c81f301ce008c805806e81cf008c2078e39137a28840118d3f0b1a25a44c08159014228b44ff89671469010e03a8a2680470fb404e80431456177c3c1833701ce05ac2508027003a008c00a840b081e29cc52887f9137e067433b890111ca0804533943d0aa629144458733125656321fec7f9097505ae0738337094228ac3c185df00860fb404e840b081e0ff45318d7b140e29cc52889870d8a0cfc3fc867702d64a8a1fec4d114c5039e19b8a2b00860ff42cf847d097e135c6bd8b410b3e128404e80e714c228144c287f914a912fe04e840909a22d045298a810cee4f8223eca2b07fa167c19b80430896102420685f924610ff6515807507fa165c51343fd866e128451587830bbe010c1f6809d02b24ccc6c889b911be271c268897b13a2270c3fc833f0cee1b1495143378086345402187c7266d07ce011801501822d4c05d419d8ff2102c20789bf125a05ae39887331b76299a088c6c3120d010e54d83ed013a01d4205840f0222010c5328a6f14e626fc535898709c217742c78783265a0cdc5334043813a01d4205840d081e06740f9816b15122a6454a84e1151e1374021416b833a07cc6bd8a9b07da02740b585df0f060ff45258a0f1b72264c3ec833f098224f447e8a5e87fb1e0c2ef8d7b15360fb404e840b081a164425e85ef12420ff449686bd09ba125a1fec7310e6628044b8898282d701d45418a93141a263c2d184bd067e1b140b5419d953601d40ac847d0d86129c0ce8a83152628344c785a3067e05ae1148bc4822304440f983fd2666056454d847d0d86067454989cd02d62d4c4f8447d95322a5450884a508f90ff62f18a9b07da027403a840b081e29945378a73137e29ac270858f09621e0c533959b066f50f448c8e951489067619b8591094a067219bc3ed013a01d45258959150d07ce54d83ed013a01d453a8a7d150229e453185dd09c212f42c78783148e17bc3998921125a1b140ac8a08822301d4205840f109e1fa489340e78bf235ba03ac09d0222153c19b8a2d00ea1e3452c84bf03e615c44c6822901ce247c41c815914160e4c1fe8d9913de1b844e4457183e604443c682330c56009c0ac8b530d1a21441ae41f380ea0cdc51681110a9e29640f984bf89862a3a0f9c0750222153c5248a59066e28b43c6840908162d0460084bf1af6282c0f989dd10060daa25fc33709a50446205840f097e50f419b8a2d00ea1e342e6840d16822274021857110ca03943fd85cd004e007401180150222541c2f789af0b22222a088c4090816300448c88dd123a254c3fd89a31486294c0ae83870e66567cac6942b11f223ac017892302221dea2b8c7fb0bba1024205927312ae2a7c60089190452268c5308a5b13ca290c52988dd02ba1ccc36180cb103215c44944957aa0e039c4bc48f9844e518a44ec3370f1a26a426e475396a61ad225fc567066f189c31080750ab21864315854b1356296454786770f1a15642e4854b14b22d0419b92e10b9a2a2c204840d097e13445338a77089648ca25fc40d131a2a44033901c866f10242058601180101d603a8559145a01d419b87530ab210242058b4109ba30021fec23510060f9c1fe43378ea601d43c684bf130a039c48f88390452173452d8559004600542068a51167227b405e80a3066e28146bd84d5113a294a25fc985097e2942432c8651ba22982432c4ab2abd1d4e3a980750ab228b23a9c7fb00ea08cc398878d0b9a05645a988510ea64ccc51589bd143227fc6e989ac90a318ac013862707ba2dec9b8839306b5213e205840d1b8501d603a899e8be74eb42f9475387da0fc450145cd8b8634fa03ac075002a009c0a689bd0b9a1d4caae484990064fea3a9c78d08121034207880112d2172451585310e0a286c3a98981299228d45a08a2109a219dc2cf8a230896495a3a9cb79144635ec4ff8a35067e1d4a2e6c78d0942173451685c91a291736250840b081a213c2e6898080eb1e344cf8dd500ea12840fe8a2d10922604427c4bf1441212625081fd145a102c20685cdaa2a4e1203ac15f0f1a17342998dd7145a07f450d884900ea26042688a351472288a424ca1b1092213c42888f9127a255c4328d7b09a227fc51a89810ff20cfcad84dd782be102420787fb044e174ca3187052b5537561c08d988ea71fe43a94dd38d8a28d26c1c3890139297606b8a5c9497102c20787310e66)) (q (ReplayFast.packedGroup 6 0x83410981eb10ae11e40df48578c2217942f385eb1b4636942ca8bec837f17942f58e0f0b1a083410981eb037e14d630885e50bce36fc5fa856d038e3c420dfc66f0bca17ac42b86110bce17ac2b68dc117e6368c36181bf24550e9e3f382130792163410681eb0c2217942ed85eb1c263a0c7878ed51e8a3ccc0e3845117be2fd45de8bed17ee14d41d387fd05da12c436192a28c2318442f285eb11e611ac790861111e617942f584d308de11ac7f98e5891e73c742f285eb09a63d047f984711cad1dee32186b4826b012c0268134817302e46ad459b8dd21bac79288f31df1165e2f285e70b362ffc5fa8597180d166e2f285e70b361dec6d8497f8bca20043c583bc92ef104c208800d25b120162df94c88a6f1fdc29b46c982fe25da2cec51127950f467e38d310b3a354205cd38117ad00864bf83d1078a00841258013100a26344f38a3f07ba0fa436489bb0172027c830498d87a2263451f480583fa0cfc51843d192fe1e644028a1d14621b840fe83d11375264e1268249072e4e0a4c8c7771549263e26e849c931b0f9c1e2405980b22c924c4d42501f9241e05680b1120d261e34f86430cbe225c006800f086a10dc233848f0e7e16dc3f786870ffe124a4c2c637054e3b1ca44825293070434274408381064ad242ac8552ba2419a47ec7e90fbe1de241ec23f2aed198e1128067107a23f21dec6632b4d005600a83bc930300546844715802a1c524bec0152af925ee00a8ac28d07005434141ff802a07fa11bc015046d16de00a85b68e7f005439f4979802a50d24bac0152b5d25ce00a8b5092e30054597472d802a1cb24b7c01528c925a600a8ede910f00544434967802a4f624acc01526c1255e00a941492ab00549b14943802a2552491c0152649247e00a930e8f0f00543c34171802a05c2483c01525191aee00a86ba80530054014462f802a18ba482c90705d62412483d13505de413a475d2ad156249e4ade48e5806e237e375948c91bb042c375950a8893088c224428d85160a3232dc63b0cb522764038d4c912b00d44ba489387262b6a445c6352be5219629194ae81cf0214073400180023baa428c0011e3d213e0008ea4904700047a747d980023d5a255c3ef2a19120625584808f530f4c3d444498fee11223d5c5a90f551e363fd94428ef716c48e6460b8552182a3aac027224244e414c8fa88dc30f941e246c983fa285c16589e68d83036443d426b84d63efa1e2c7a326660f12340c96f288d173630d86230d150f3e2cf88de878b0f144f3824d04961e8c9c383cf19ce1732315d4bd2a5918a6018957a8c4f0e744e241fd93f60924125928b03f90f3e4f38a17079e26ea2bdc24704922a9226cc32b0fbe12ce105840083fb12cc4fd857b03fa1362259c4b313aa27ec9c8824b04920cac10587e50fda1f7c123861b28ae566416044b5a3720e948d444b393f615ec5b086270c5212d44ca84b314fd18a630d86230512091c124868b0d81189e4fd8b6103fa091c1248a9713220d1c13184b583fa27ec2bd84b50c4e264225ac1fd13f615ec26484b514f5189e25889888af7038c369857a8c43091c30d82490c461a2c3bb82bc83fb092c12489fb06564e4410587df1a6a2d8499781fd0b921e8a0fec9fb16c2092469a824b27221f7c195820b265e07f42df87a283fb27ec5b082491a6a092c9c887df0656082c0fe932f2ace175c123861b0c52092c35a87c7062507f626b81fd0f451736123824b0b9a17d430cd04905de44ba2fac2eb05ea418a2e6c247049644ea2d1c7890f9115c62a18436878b091c12583c52ace0c4a1e2cb530f450f0e1e182071ac20f1227ac7fb263d138600a8ab4897f14f40ad44bb878e0f0c35494ca88fb1d6c3b387ee881f195431a82910d010a7614e9128881b13d48e2440b8b1616143c485d88813070c2fa415982ea1d1caad4023a00210fc90b401d802a1c5c38f8ede802b005400e82890c32188451a868b1436260433d80690815007600a8159081a0074011840913ae0e748de440d946a260419f89fe802b10341448159271e0052206c02328b2275a205c40920250e0e1cf8d9886bf1ff447c431d887e47e2100c39d11d106761169564802b008c40380230c3200540ce93fa81a31b24068419d8eee09945524195a33a10fc8cb40e7860a5732021c55d09b9007601181bb00460d7ca2c81590402067400e83810c56186431384090c42102c4ce89b312f21b1426380431332515c4748b99047a4b8c4da8997136219bc2d68fcc808700744d9819d00460d7ca2c8979098e05644ce8381008626840ca831d132e36644da4043803a26cc0ce802306be51644bc84c702b2267406486c5100e08041c0804301ce26d44a1899686bf08040ce861908121884205868b25c5080600e838100461d2c40393fb037625e450989b2833b00744d181bb0045007600e83810339009e1468892803b0564013801c82ab1f943e4402782aa008c315802706ba229200ec98102aa285400e8621050e009c315835f040210247e2840906c63fba100c067143505561c08023100e05541fd416b8e7a0df20aac3810046201c07389bd081e10341c783810086008c40380e707b205ac0aa41f38fee4f0a0ced3a9004505ae207840d071e102ca1e80230086201c0ac8a41145627fc514815f0802363c11e8239145a) (q (ReplayFast.packedGroup 6 0x6ac973832e8fdb18e4ac5405780ae014c10b47eb8066071496944a3894e128a3f3c01f02a51f8629a87d383a6085a3ded0fb21f2141c87f478d8f160f743e44783a7d252ec1cc92d6876f0edc0468e868ec30dd41b985eb0eb3023410b434b8e7a0d2a398d14723d60aa47f6446588ca118c35385868e170c94a3b40598c72250c09e4009801201621dec00907791bee004898688fb002423e46f98012572a378c009283d18ae0048c308a030024280461180121ef22f5c00917490dde00483768bd3002441545e780124ac216fc00905bd179600488a683f300240fc45db80122e822e9c0092b31020600480808b4f002437c45a580121bc22cdc0092839165e00491b68b2700243b0458f8012576a29ac0091c3514b60048e108a570024aac451b80121bea234c0092845047e004811e88c3002443e445180124e521f6c00926f10ec60048922875700243ac438d80124aca10dc0092555086600487ee842f002410d420d8702300c5719402836b00240e9941e82bf002402c8434826b302429a4109821206d409d40cf83860be43e940c58c3e185c345400982be04d41c080cf018a17942f4820d0a3e0ec42af937f0ed604a400485971c2d083609a8381019e03143f085e50bd21fac10688170a3a4e6c89385610ef24a5c9bf420d9c4a057e10c81350702033c06282170bca17a41068031054a0eac0af85050a4214740c885670e963cc431b859b2915057e1d5813504320a9401883810fc217942f487eb0abe15843a5877902f24dfc94b8f310c6e095c437893511520e341b082190c6e04d41c0937f019e03142f285e70b9e17443cc813f0e161b8c1ad815e87570eac09480cf018a0fb43e0876b267d0eae09a838108d1086610c81350702033c0628217041a0eac09481912aaa3a7a1d5c2191cd60eac28d92971d3d0eae10c866f025200242d28e40826b086409a852d1d3e11442c78e41001204a42e941358b1e14b406780c5026a0eac00492dd1c9e51042958fbc87571ddc22885931cf904d62d38031047e163c06780c50bce17ac09484590ba6393c78e840500f20eac28f850f1e623c9431b810d08c2146c09a862a88c317ac2f384591e3a10142308f19009a39e45fe43ab8b1e04a41d545d3819e2d3c06245a78b1e033c06285a702522d3c71245a78b1e385c29680cf018a3864004818d0eee4fd22cbc0cf018a3a44712458f8b1e165a2d2c0cf257203122cbc0cf018a3a442f285eb1e41164e0678e650189163e2f285eb24e61284834456f80625302296c20d042e15bc09481910bca17a429685608adf39dc2b792971e0515be06780c50012392c7488f028a5b033c062851d1e050d46375836306a24aa47634469841a085c0c883b18bca17a41d88560843311a4a4e8ee31c4a086410685e70bd603f472780e908b22c3c5858f1d08962c22180c301268d0eae06783ab018912063bb95b488d3033c55080c488a3033c062851d0bca17a43bb855e87db033c062852d25b90ec6067851f01890e9e0748ae685cb007c1724383801a217a1a2c031054a17f2199c6610d15084e80c846883ef00d4a4641f58c6e50a20f5cacb158a164c563415f8dc61ba4375937b1df9033e06787e1041a0ffc66783e70b4d033e06781b3074d033e0f585e50c2234c406781290c2216343f387e10bd2179c2f581f503ee1ff40af8da11b462e6c2c9858f044e36ac6cf83e91b321f2445c83810e0a4af46d441f78c2217942f3933326a9057e3fe84b102bd07d606786110b1a1f9c3f085e7028e07d41f48383037e1f24320872883eb07d42d2858f1b8907d66da85931b5d057e06787e1041a10041c085e70c224ccc6a3812902be06340fa415f82be23e20fac3b1173d07ae06781290c221f842f285e710ae07ac2288bf5177a2fdc19981f5169a156c5fc81f706860dac5da41f797ee1b7c5f041f58c2217945fa87fd08a2057c47988f8819f18442c68219041a084c2f380cf03d2215c3f683330b2e2ef45fb86c303ea2d341138c29068a03f455f41f58fce169c3f0858d10ae1b0c3fe81f70f92179c3088bf317a607ac2ed81f507ba2f7c1f687830ab627f45fc41f58c222f4c0f5885703ea12042ad8bf889031cc42408be083ef179c3088bf317a6169c0f585db0e0a1c745fc873111e61e342e994330ade07dc49548f38fc208349f345978b1a084c10680cf03d21fb42f3861110ae0ccc2cb85e50bd607142698e588fdb18442f28d308b4f18442f285e70a6a37246df85a117e914d629a8bfb0b262fca2cbc58d0426083406781e910ae18442f285e70bd6165c0678e3d25ba18442f28cb50c723d522cbc3331c1d14d62ca85ad1b8911e61e88d36874f18442f285e71fa1033e2c687e70fc21adc06787c907d207ac067858d27ee179c2f481bf0a063fcc298433389622fdc2ca8dc083d718442f3859703d6169c67f41eb97e6163c5f741bf8c4a185c35a40cf8d6e179c2f593110c2216343f687e7043217a410682130c821f0c35a81eb0c3a189435093f7284a0f242819323037e4b74067826906660e9c7878ed5038e11e21d3c3a70fce084c1e486110a6a15b42ca8ed708f32f7c5de82cb17910e9e3f38213079218442f38bf3196635a467b81c705963b3a0dfc58d041a084c0f585e70bd64c44308866f074e06fc73f8f0d1e6e071ca6141bf8b1a) (ReplayFast.packedGroup 6 0x7ca5d823905c20f341ed89b50c3a19a497792f7093e151a511cbc706722faa510c01f05820ba411c80f727a6165a50ec22d03d1286e3da87bf292a283a50cc01f2b2e0bac7228fd4941f0fb42cb4a0d8a2252820bbc20b02ed186607d80f9042d05de51b861d0b2d04ce31a8132803f05dc174801f1352200c17087b514322d1c4b542ef9faa0bbc50842f5941a0bd41778619141e10fc7d34a199006007c17082e90f6a3d94196832f0432082c1ba84008e831d0410c495185c20ba44a888030f6a25ae196832f00a6284a4a8d3d312d6570a3b0c05305091a362a9843284c30024219425f87e61d820a6c5d90baa143c1c740cd84be09840068950803f05dc17082e9076e26a43df87b50f8e1f0c1ee933326ce3a1c2c4800f002e007c0df953f28aa03343218219163e284c45888a50d1a1d1c9e0814d05bb140c16e4a17a7ee305a50acbb51606313a509c3ed05092846849909b087e3e02507d04d05de44ca506cf7905d61864a778f7494171a743c7862e8e8722bc3a1862e941316b45e74a07923a2284502c09d1722511c6854a038c865502500d58927e527fe38a88fc846b054411a853493f7144c20c49eb823e4dba0bbc2e902ee19141709293001e27ac4d487bf13f63d945cb840093f70ad47b2832c93d7275c1ee8e8693030ef421a4745a1fa3e5c21f90f48e831d143a0862e8d4f1ec410c45638d4e08620c0c18129fd151e5e68d271a464fbc68c45418eba1da410c42dd8a62158a0bbc2e105d20b04163827704e609d41fa83f307363d944f582dd0c863fcc0bb895f0a8105de18a81fd0d4239d431787b507ba22bc0bb42dd85d20b841638f6507360fcc1fa82c104ea09cc16e8981076e0c8c10b89a90f6a0f7410c854702ed27ae4f592e89303257cae8959705d63f52451c6a10c5d05de19183b71d0e085c00f81768c3344dc177905485bb0b7445182c105d23d9430c93f313020cba30cc6430c310b7645182c104ea09cc13b82c705c20ba44fd8f6505ba260607183230a83135c17082e91172347493942dd873a0e6c1f983f5062a07f419786a1076e260410b92db13fa151c2a085eb04320b7404887b5027a161499e49fd842e15942f48177023e14c24fdd2e911470b841748f6513d6228c69149f39d4e568a4f5cf8f27e527263da87bf04310bb63b1877504310b8617082ed138f0ba49f145f593f65402176c2e105da27f42fa82e90c8a4a4c00795e10c9627ca176c5f505c20ba43229293001e57844fe864b05d917d617482e113d60b8415a8d3505d2271c32585f51fe2272490a49c7938e0b8417489eb9eca578c4f549c785d20b8432589fd056a0bb44e389d693fb527417049fb935e1742115c22b03cd27ce84582ef235d27c65d5813a93df1ae43c2862e89df13bc64449ed814a028c55e49eb87f2275c5cb402380464842336c66d0f0d0bdea06929285db0bb417b906493d3023ca9d49d78c8a39d24a8c613050922c633488b08ba32734359440b881617422e5c171042d11a62a6815a85e72df419642e185e6254417082e91eca1adc69293310d6e137426b80bd017e08c42e5895f01c600e46bc84690a71270e3f187db0ef126f68b08faf088245924a8c2f305d21adc99d930505c117d606b8bbf13ad0bce4de82f3138617d230cc6a105d21ad22facce505e6186417b9055209e17d4179861905ee254482a49818c8226044e886b28c330bcc30c86a105d21dec8aa49e78c82354a4f2c22b11b1277632186b885e726f417949d7968a0cc21aac3550c5d275634389cd92ea0ec2179c2e913760bca4e3c8031eca2cca179c9c70d420bd417982e9139927463db85a4939b1dec84549c785c20ba44e382e112be135c71a89c9a66e49ca4e3cbbf168a4fca1b8c3710a35270e31c82e92a7e18624dfc5a50c5d26d61438597034650924d1c5450865186630c82ed05ee410a4a8d04f1eea1b5c0788b228ee71b5c59142e185c225447228ff30ee5254617082e912a20bb417b904327f2003cadf904a92a30b84174904905de44bc8aa895127f11dce8aa82ed226117d62208f7485c30b844df89a305d218e411c933107fe4f4c3b9868685c326fc4d182e9137618e417985f505d21a8417093f9003e2b3c4da8e74937f26f44df82e9137526fe17989a305d217d49fc86a1003e022404682e1137e08e499883ff042e1acc3ed8617078e0dbc1ad49bf85e60ba42fa93f90d420b8400f801713460ba45678391136a4f4c14382c0937b4cc44d449b587223d944da49bb95fe02fa4dcd3d3050d26d6401851b18f126ce1b694ba936318e4a9f49a393460b1c15e866107f6201ca8049af8d3a0e324d6d5f70d0d26ae1f6828693530ba435b49a388762b3a4d0c119005106b60cd877f0359267e3238519160126765868aa702622aea4ccc09d1f262dca4cbc1c5125621c24cac6bb0a9126363da852c930f44fc83a82f92385250e9d4868e8b0716dc2c1492b806621144188f0a82d705ac1be865d0d0d248e31b8ebc88af0bd4491860708ad248e07780352af223ca22bc0ef00f2115c4794905823a085a479c035166922e6a078093120a44fc17891a88a37146c1ad485f9b4e217a453c5b70b1121f63c481b090bf348c68c84b11a41215e83991cb08da4722415cff3020903fe4b780fe902f082c96847ef8466035c10b41ab85ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28c45d84a7fa12e11bc9174a7d9a2e3574699440f8f864cc21d7c40f0c6a0eba51dca3b2a7911460fc8ebf08a129ee00f8c8294f30ec44e483c494ef272499847538ea61ac253ac807199d0cee19d8c4515a20cfc613433b94ea0cec1a38ce294eb2c4c19e8afc94b7007c52d4385870a2dfa3b4cd3316121324698475d8ed21d72539d1fb20fd2986530890894df1ffc3e44a6b973a25ca425c49518f2212c2ea4a679a76469a532c7f91b59298e4af93671ad9298630e86150d15068e0d1808c94bf435428691e092e754dc24a94ce8e071c0c4b94a5b95de30541a38cb694b318e4345861d1bcd29562c98de694a7007c6408efb182529464b9849c949b31446bb86791ae928b65fb867917f10f3e32087b7079d220e121888329611d763ae862b03fd115e23684568adf0aa42b746c98a161b2200eca4b00390056525801488d712842354177864605da084c033021120ee00f883a92f718544bd46df895a1b7a4b4ca4b12d12556525895485f7007c17d4349803e0d2237fc6ff14591ace3fc86b293af088c97c41ab8606275a06dc0db03551e36401878c900b200440243b7860e0eda525cb61004129262028bfc8faf1fe4a2646218c421f5a222c4c30889102601b84088b271a6c2c94449a3364664236905885b734dc6878d3108922f3a0d3c1a705b5285650a8c6284570f14443822a8f2715ec3c9446b88d6277a523c509247d29167fc82a12299290e2c58517114d0b6e1e282db0791285650a8c689347069c30c4135826a268a520c3c512dd28fe8fb91bb055e3fd2173c0d305cd0f1e7d291c086ab0c44995434186820534a13416f86ae05bc1ac42db85b60d541e345a78b4e160a51ed4bb0581023604682e69473490c9c587bc86830d042ea4a37aac2464a51ac67319391d0e3a1821894630f4c224428d804e44e47d582952245009e013828d05420a7c7e04a2d876a0d62515c057050528a61da85da944f1e2410c4a239446289c8ae82a5200d289e15382b11f59288e8fb914b05523fd250cc43d22bd27f61f6828093c313e44f049e388ea4fa4a1e49e1a7d2518421849dfa46e4d5c84c49d9a2b64014154922086ff05c4014821702420dfa4e3d04922b211c48ad49b9a3a630f2068c0d1186d1506320813d0a8111ae238846b212926de9838c3693634b8c61b49a398ea167c5db420d841a454a4c6caa5186d261e7e5913c8a6b00e429a4951806251a24a1d1fd1fee1104900415982b2159a391c6130c3e1c8a364c02f0d911d5e323889681a330fc6198c271886034461d472f802e09fa1b9c0091346085a1a1c01f130d04f63da813c85e72f342d58d2085c30a1c64c89aa817325bc7824059826a02e200fc2e905c2007c397863900b22b3c3ab894305e60e545be895085e7250c02c872f05d20b8400f8757159e201c200820b275e0cba02cc2e9003e0bcc17083cb073a18e415e805906850bce4a1801f056e0ba431c82f306e5250e00f82e913611cfe39f912691cf0234a4843738e5e0dca3abc8e70f7e250c473472f8eae007c3bb872e85eb18e417a472f8e5e1a3c00f4943931a4e32446c52d25f91e4e4ec89e313be11244db4757803e250c397d459003e0b8417483ca8e4b1fe43ab46b38ff61fcc70446838472517a2d2c63b0f62174a2c4c63b0b4a1c922b8c61507190f6e706934f05790f3e31586b4879718e4a8093d30f7e1ed42e9434396fa179a041c6190072020a19cc63913590ca63c787930d050bde8fe875124750bd631586b285df1aec10b42eba7f60b7e40186b685bb19045d386b28183020406041cb8ae218aa0c7c18f031a07a2037c1cb050d007e1748aff003e0dcc00f82eb00de0b74805823928122e3c0828391077501be00f837305ba007c17082e900de4fec40183eb05be0bae4fe834306510b7e9fd87db047203f480582e905d60b1417b859680df0b7411c80fd01aa402ca048b8f003e0b8417483f513520f7416f806f2aae271c17a406f803e0b7417482e113520fd4a2c82eb0c960b74082900b047250245c784d305d23d9400f82e107ba0b7c07e80d301aa12843da953b04322604a35872f05de288c1e5833900de33d21e5cd751ace360467983cf1b2d01be19c8ce919da33ac677859f00dd0eee9e084d286e72234aa342f782ee184c30f82f707950bd617a87b513010bae11c80fd01aa0ba416082c7050e0fd464c83ec85bb007c17082e907b60bac567839103964f0401d8fd329c20d2c05f9271274202f411781df010e389c9a784010102224c30b87db02ea162416e434b900e0d2a175d49d05d22bfc1ed81cb003e0eec11c83db039626e417493f7003e555c17594251eca0b841fa8373144d0bae1758103007a25ba4dcc1fd0af60ce44f043bb95c627f21b9c8b105060dcc10c80810c320eec43e8c2e87b73fcca4e801f05c20ba41ed8acf05820b1c1f983f514320a1c1f687b507b6007c56782c1058e0b8417483f31372286600694e100ad1a3634684d287b7007c1ed955714324fa4513caa513f9288602b827e93fb309c19c8c4485d7286400f82e9137a4bb4175861d29964b3a1edc01f05d20b041ed9333284a0a1c4dac6132bed0f6e00f82c1297628641749459058e0e6c17083f5049208e451080f907b60fac05680b103ae079410b859700ae1aec309861f0e4a27f21edc2e91eca) (ReplayFast.packedGroup 6 0x11d4195866d024a176c5bc89f70a621af4247858d08911be63b49275098212f45904449889235cc6ba8a9524fd01ce35784dd0daa2aa40ac885d0f9211ac13e8a9500e51b564aa93e882df0c0c18788030d5a0f14357856715ee0cdc1ff820b041213741c882b5065619b436a86f902de123c02f88571a2d19b635683c50d5e159c57b866c8dab14f429887030da92e5654b839118b52a5e26e8a7f152e30da19bc80307fe081c99984dd2ad620749cf8515256e0cdc1ce8e2f062654dc235876917290cde19b880309ba159c0aa845918bb11ac68b466daab619b262dc4dd058229fc6908b831a4633ec04e826913e6472a224c44910ae0a5c91c4c3f961234cc19f8cdc956b220455a4a3d872228f254bd5a52395282e2bf94b6834f0c0c32283c514160f0c0d3835a85b70b6c04e86b3187e2a5c61995a30b52342a61fcb8b17ae34446ad821f01425142619c5ef152e2464ad188ab1a162f2c46b8cf897532c5c5888abb17522c12618d1dd214a03a48114a65813a33845eb8d571a6229945884c17855e0a8c7d74ba79f3e03a481e41ed847603f406a8ba6811b07b49b4808c981308ec8d24c079a4e345c2da8bcc980734d449784d697ff257ca9b8d6c97fb121410240b9a01602e47a84277849609dc19289cc87330b041cc94ba97e744f48e882a91fc51cb60a5872c97db550c60286410996065c24f475daa8630143ae8a3a97d7305cab58115022e18625efc2c1072e52ea381c7b30c8a091c381861097a7287406c95349793257c06b9510978f14f427f495592be57444aa959506552f160c695e680e7181420680728c0b473c3029072977b0a1c1cc8282976f084410581e6975717545cf40b98286052c05c4ba7980a0a0a0eac1d504fd2e96ad28ba1a27e477c1548fe483ab07549624b9fa286479c1548fe889f325bca0843c1811654ea02ac43113c2166c27c84330c3e01541e04b9d976202845684b9ba6a64f223aec75d2791014e9f4827f232a014c24f4b97951e48e25bdc6c512591fde35987f70ffa382a267cb7b04310b6e59a82da82ab05543e48a27099e10ac06e885d092d2e567e8923682ab1f7c0aa407380e62ed219bc7dd066d11667e4845892670fb44be40f599b62e0c6918b0719f630dc11280f4890f24cc2434b7996f231425c4cd23160e130468b46d58f6618441de86d48fcf003c3f34b7b87da1b525bccad718b22ecc62d8a6518552d8632e8610840719541014b0d8a5a4e32562c09d17a22c3466f8d4314ca34aa3e4c3c50d5e1e1c3e4466d878a1abc33643c1842e0f04562466d8f921f943364b51838642ba5a7c6370c6a49125a3c0192a512c765ca8c5500ca2c725a2c3d11ab516160d28584968319e43eb4b3b8246434259acd37179e0f4c6874abf86b234e437c4a2d987202845d84073945a2f2455f8bf700e62fd2599c7190f5a0ef44be4881a36a47b4917888124692bf62c9890895ef1f8c3f4874295cf0ef43174a7f94fe1da2572d15b216a07148244adf97b2357c1e98d1294ff29fc5c448879eea0ac482a487d910e4dda354c28107da1e2c140827f14420fb400b801910f9179604e8c95191a19cc5b343bfa02a48b421f924485cb1aa41df82e50bc9162e2db858a8eb32bdc0508bc0811302243ac4a1994323eba56dc1190bb5236e46d935c8d931d4431986c895b3150c56d49ed8aa210ca46dc9ed11b52b561068a80890f121c10b453782ba14da55bc4950b9d05ce5738bb5013e2b6202ec17300b929ae18b8afc81c32b7c55b8ae514622b52048c09114d50176070805c863b480418e8ff6965f318c6348bb51462313a593c14303a6002401447218e321c8431740bb810202ea581cc4318922ec45818c34964b0a7c1558fb2963f00ec9a4472d82861cb2589c00d086d2c3e33d8cd495833dec0058fe681472c3c05280a315812c3e5f7809f164d2c2e1f68a2a86fb57441be4b0182420d6a577c7c50bb1241e0ef83c5120d1d567be90870552411a149d5b9004d0a3689f8fe5054a46fa013c755051a009c1494947a0de251c8df437da0ce10c427c866706f92b9e05280a3156d2a163308a8495b708641de874893eb005c0d880568e27086c4fa470d8e2618243864acf9d6a000a0eac1d500ad2b2e2d08b3a958f1b146144ac582420d7253fc4c1097a2c424efc51f0bb11d063a0843688d711ac53f89de958718ac484446da06e11b48754abd8ffa1fd46fa4ab5a4264854236908a8e831e5c1de41dd8f6e1eb43a041d983ba076410b4aa7896e31da550c4b71aad274e00f89d2953f184c9d24385813a0e1404e8c33070e2d6205ec0bb173202f24fbc35d1a72176a4e9c1fd13a60cf44fb4a9b803e3032523cbc9067a2fda252c4a519850f3e1e786b69473086c0a947bd94721ef42868a46953322441a44a81986a2a046214a9797222d2c5818b808713349c6868b0317990e161c48384952b35d4628833d19d52a4e1f281ee9523304c656867919551afe31a86bf04a92416309861d0ea504860908904951f02745478c370cf2348a547c67d18e12a2e33c87d72a0d293652691a118ca19dc63345638ac6119a4cec99d068e2fc23bcc7ff0ef129de37b872a944f200c51346a396a63d9453b45638d46158a544cdc718ca130c6314a879872337419e8d32894f31142538c3a95072e9ca9e4a819892)) (q (ReplayFast.packedGroup 6 0x18dc0cad51d04aa21b44488349062e06547e24265a5d2402c11c825b980a0d9202ec04504722d4c039932b266e1f743ef825b061e0c2405a8c05015e02cc07c93f32a8601741cd839316020a041e1844880bb0f1499b84d32a864fcc07c8239094209941d081710c3201742478567141650f202ec3c527d201741bf4265a66e0b041c88a3d04d22c0401183c304c9017602e856684b70114114d3370d05068626893fe80db00c4036405f8466402c5c780090d19011602f8777008a017c31c86870cba0f9c1fa8ac282ab178ca1f405f80e60114183805f1802038c983833b00e60114183805f1802038c191405f80e60684114805f06764b8a02fc39d00e608a497181a1067601cc26b81552a86301426e804504524b8c0d0830d0582017c9a183d907e60f941c8867106ca0a1c10782110706127c34f8487167614c43de8ac4845306840228311061a08a4a8f837927d2096a1bcc1a1008a0c8e1868a3c85b711d44f0422983420554022830706220c34a5382290daa096e55294d10676081461c422982aa1ac426e81a1008a0c3416094bb06ea17fc31541a1a76201120aac3e7008b01143bb81550ba601120cfc6cb0d61055602291b1266e01143bb8155008a19bc1c0933310060e441ff821d0b19055602282b90eee4f7c0a6c3310416238a022d3370089038e4af866c81bf335c06f80e3086501160a68a7500e613746009307008a0554187837882ab011403984dd260e0cec0aa8313029a333c3ed941900e61374117918b18020084174839b0722096c2b485672aca14f42e281a1033e25e41ab842d095e118c4404155808a01cc26e8c01260e0c0c1bc404580e61374983814d00421ab41818309008a300420d8b2b2b4a425c6228ad1188608a404e4045999e1f7c11782d507360b046a285690ace0c8c48f872d0089053603982db0d5a1374983870b00e6137498382db0d5a0cec03984dd23160b6c356815518020e0451e839b0722096c0a686f907321acc983414d80e64c1c3568c01147a19141c094a7165605321ccc3990bb505360a686b282ab01cc26e930705b61ab40aa870b873a0cea0aac07309ba4c1c16d86ad067601cc26e8c01260e0b6c356802100be28f41cd8803061e15a42b38b330a7a150c308815508b211ac61f470387860f243c7835a8df32e6c1e192eb1e96552a359c09d0bb62b7c3598677067e1f5ca2e8ce08d5b257c26d8c010cdb2554ae886132ac508a611480e908890e662638ade84cb02740b786b305b20f4c1328d6485b70c0c03984dd260e300416d866d07320cea336c073060613744de83091656425c8c582db0ede48ec44a886d11224c1cad28315073a28b41a442db860601cc26e930718020b6c1bcca3d06750b6e03984dd06062cac98395a518020b6c1608b9685b70b4c16a84dd059209a4ae8815b0e164a9c2a19537144e2a045d4827307360b6a039c0730eee174c6c9807306f214aa0edc1db164d17be1cf839b0d1d176e5888b17157628c4582428b852a0a2c7d945d38d9624221bcc07306f21ddc347877707ce200c1ff830926624ccc105821d0cde0e041c882b90656163653f809d14ca1fec2fb891d0fae254c27a8d0686f301cc8d883e710064cc40398639073a0ae415d83130b1a13742e98d170f160de4235458d900618e43d985d2891f03e4a17445f8f5a1edc2e943799692533a18fcacf00e101ce0399337047a0c3418883e7063e4ba48058c0506ca07b44c6431f80e6496499b830d060e0f9c1ec831f160e348c61b834717e50c7e5c48b6507222f3440482c104d20dac6938b83013a2c1c6918cfb1a1a1fcc112837907de1ccc0ae87810332336c4af831f1a310d3e2d785b117b901ce039834f062207c406a900b25d20f941f983d907ce0c346028365050611265528a8086cb0e442cb82c0869f01cc1f283d907ce0f3437c8d271a422f344e78d0c866f0b041348184863f178c7eb426584ca28c450342d997962d2cad18bd684cb088c2fb41a7974e4362039c07316a64cac60287df034e0e4c52b8265061e0c249f98281131909963418072834f01cc99587df16a630145b68683061e0c2405a93f3034e0b044c641a7834e0e441b683c328fe2a3c90b41a784d208e42cb80f7094206166908b83013a568c67d416f99f22e04ad18d1082b305645eb83d31ab5056604e85ef1866247448c83a5114222ac1b28a051d0a2f2a07ad00b0b2d01ce0398b3908be295c6938d211a2e2c1c6918c37151e16a41a3831e80e70f14039875d00e6550c60286f902b22274403839d07fe082c54b8645002a03d20acc073180a13740b785670ad22e5418786450d62529c0cb869d034e0e84132800d02b214f421a853110f606145db85d482b3056462e41a780e60ba45ca8645294e0c0c18785692a86301437c84dd0722345c0d3846b06b2143c55a416f869e01cc37c84dd1a2e349c69085a9246d01ce1e286af0d5a200c1ff820900e61dbc2b3856915ee2ccca24407380e622741ce86f910060ffc1058a9706061abc132800d12da0cac07a407390060ffc104820726661ab435786f909ba0f142b3856915ee01cc4ad8c790f164dac3c6874306060c2416c858d2ab6170c35e8a3d262621742248b7880e715a440186af0ace0cdc1ff820b04124ccc37c84dd172a0c3c181816f04ca0e84007801100e6) (ReplayFast.packedGroup 6 0x8cc0c780c1007a1a3c1db43dba512014c4588ab90afe449a1dbc01f05072a3c8e8418f8282011c119839b031e040ca8d8816831f0e6c0a080f9008e08cc29a867118d9050611981410aba517a0a0c18f2782063c2a981050bf20e5c347818d27c608cc07e80d901aa10cc06b80d32016011c0bc93fd27f2050435b81bf136a54eca35828309f62a943de89a10e1231521cbc671031d09e692f9023248e182c8bb42138f721ebc6b5416faa424b320b5c24900b600a20b4d1592436400c305921882cb160423341498b02158a0a0c955008f011c10980d1816a2bfa036c6a50431011e036855b0d1e084c068804700da0e4c5a9935b08764f341ec8ad481a3011c0b482130466153c449804680db011c0b48233042602041cb93891326259c13c82c51c1a05aa023c04728da01b4068804480db011c9eb86b6808f084c351830b076e15642ad8b5307b2011c3478ad4808f059435183d91ab2084c1db8b530a4205249488559061608cc0a080d10a0a05e407282891a7a0f6c4ab89f5008e15ac036816782ce05bc25741679a6e2824698406da02247bc91e916300da207ca874165876e0f34109938902ca059c2ac86a316a60f644ab8d3d0c421e4a351c3b705d5153e0a480c0876f084ca4e80d1008a153c1db839b042603441198559031217bc0ca86190fde2e3c6008a2114a62a9462b8c5318562ecc62c84b104462b1a1dbc54f042652741cf839b01a201141db80f70ab21adc2f784d3136a06fca12895f05061d2421b8aa50d4626c24f0c7b1153d1b7e36f8d28939f407c5488b63161d1c26acb8fd505e2284227ac24709f1123e160824909f1051e0918146842715640c7c23328bd008eacb8a1105f2008a0a3c08f0afe084a068c18f09ea02b4058814701a208cc38493be831f123c27a823301a2063c0b3816512ae186c9df448f89ea08cc068818f0ab231fc71693bf0c265534ac4848e89eb08cc0689409031f14940c840d19fe6034428e900b031d03460c680d0895f2f742d58d5a832712bc27a40d19fb6064c082803d01ee08cc98181030a2206242ad80d105121a3c552824914424a3c4b740d1832608cc2a7810301b24c0c2ac8393073603424decaa71b8d064e2ad823303260a24347934d07262a947f98327a0164ba451041938312156c2ac854f07020e4c1cd86830942024c30c8193137a4e743f8809d17622a3c6218223064d26f61e68c4318724f445d849a1a03e306c4d049a38c861ad45be89b52b7e1a7c00693dc894b30b46398c4d06d231aa251ccaf0946129466849a1a49e492c881894f22d11d765e1875c89eb2f5c6a8859f1a610c9e2fb8327123a312c4a984f49333305cad4498da02e45124aac64112a925ee1398d3492f32bec00f93c719a917ae35285ea92eb18ac5734955837e1ca214ec29d1f6924ce8578f870552414a267c62b099d0b6616c8b44920b17742f085e31bb10a3614687fb964a29122c8c76d274d11e638a897503f10f462578bd686ff1e043bf8d6885b311e41e885911aa905be2d485b517ad056604e82d902de05641e987fb1ab503be61880ef06fd1ace0a9948f0d650a8e15182af1f1901c6412800500e115de2bb9517256e2172455c7190f5a1edc49948a394324582031c80100c51da63ed87688fef17b43fb4177842205da440ca4b12f5215e12689a08fc3092c45147b38622286a3c7c0b5146d16de2db8a428b4b1eec2d241ad8b4206b2331c0390fc106d610381b4898f131c33147698fca28a23aeccd3199a16845e0472d926a1c32385c3fb17460fe237fc3fb07f21f7ca3946f98a2a2f1a36ac01f278a325a077c0f101de3e1a359c1150a911ab64cc8fff067e4642346c0a115e519b65ff849514c5174e17282188b4720042df85a28b8b027c64844b5896a470a17bc2f72471169e3fc86d8824304841ab459b9f06002c810458d8c3e169a257cfd10b2216ac5ea4487975a0112029d2891ada014a231ca5f23b9112637f83b3141d10b67c890db087e434a1e1c8010f0e018a1ccd3fd00890dfe7f480eb20f10de694f804486ab272460243238a2a4c32130cb0703db348c19f8cda8363155c26e41a1806a5612048c0910625057e6c486791b1504d6a5b831280e718d4761405f8f6e2cca02ec5450acd01160f6805d008a01cc971930700be1dd40af8134832b2e3c130415f847613442a889ed0862166c00b801901aa0024602897f0f1250b40d8413580be1dd402283550645017e02e8073260e4b8c022813500be24140d0405f80ba01cc09a8189008a08cc98392e300be0c3c1848311016a03e40718bdf27d22a940ca954307262c041e18a8080bf4c1c02f92e2826b04d4aa9807300ba4b8c9838045026a134411d900b120a057a09ac05d00e64c1c97180450ace1514191830f06120c4405a80fb01f2038c1e284d3085a255c5a989a3147a22149f485d5154a473c09a8b2e86471a0c022405d80ba1ddc022805d0c721b2c3a942659002532202ec05d00e601146008195180a08e4976405d80ba07b6295819596a6011202ec04501ca01cc174805d16a608e45b6839d072a0c3418883072812402c97481f1171e28845528c050a76565c7ea81952b2e1dbc5a7405d808a017418882392812402c5c792e9060e0c345a980e500e60ba4132868303da1e8c602875d154a057c1df95971faa))) (q (q (ReplayFast.packedGroup 6 0x18e44ea43e3953e54021efc03504a90f6e0188b76879732ac57684c919510c7e017831e8783112c91843bd97fe1cbc23343b7a04e002c7c3439786ea0a021bcd0451ef60aa483d4369893e19b44b9406d86ea01b21b2c0d513110b6e9f482da86ab077c5f54191a8b2011a058c03b1029011e02380b1252e064209ec01f275604f2159c15d043e1fe459440f58c3a15c2058c0b1008e0acc4da865704720e4407a42b386f2011a119c3e502a108a610c8375135505a66628677198d02c60b482b3056a05a41e28047007200ec07c80fb17d606d410b80ad0d764cdc05841918c7201144d64169808e077c01d8311142d011e023877703221a0c0b493368323011c3658de7008e4edc0224169808e05a4a2c8b53079505de7298317153221da0b4c52b008d056667e8d291a5a0da466e413d9fc6358c4c3412784760364268810281ef1f54a4340c1818212e455040c19a62130c6994047832204140239333008e02d435b4047808e4cc406040478182064402382c10f7e1ed41f680f704724c141b240c18322011c0608127027a08e41c883ff260a4bc416080f70fb653540bb83c8827b08cc093c0c10322011c160836d04724c1411440c18722011c0608191024e5164160826918fe03dc1c0803b01ca08e499b9305171e059c51e84bb10be05640b44127808e03040c8945901ee0b0411c9337260a015c51e813c81830e441e68191008e049c1f5823907ea4c1416080f7147a283c3ca810301b231fc060803d1802151a093c191008e5164160824918fe03dc44c803b04720fd41ec930525e20d9402b89ab12de1e5c09384f309ee159215ac82b00890a2e321804484b7477c89f8fe50c16475207ad2e901e906460c882b3032208ce0238b53008a190c60295430fc24efc18941918722096c4da82332016011c16081910472165a119c19104b6011c07d86b705820e44119800d0f650646974804704b618c40c884d301ae1adc07d81bf1602257c63c853884b70c1c02382c106222f241c8804504660034adf4233a5760a1c334835481eb03d4160419183224cda0ebc78b00c50646268823b008e08cc35b89b50f7e1ed412d804709a2075c00f80e51fe60b04ae8819083af134411986b70f7e1ed44da823b008e075c12dd1a50582402c26783750b2d075e26882330d6e1efc3da8047058209a412d84cf06ea1d8c0eb425b89a2011c16095d104d23fcc11986b70f6a039431881d705da3d940c842338476011c188900b234a2d4c12d422b92ee152c7bf422987ea11220ebc09d0076323464b8b672afe323a0c8d1d11fc644f430591c6827f3f647dc901d1f420f7c817413d849202cc057803b0ace1aec4ab82870cd213ba073c7e501ce4fca023d49d008d02c601d856681074b8c68d40478452011c805830d0c8a192c96d92930a6200445be86b7037e1ad409e89c90d3e14fc58c4047808e402c50e9409045a2e3ca9a8104808f516408294a12016091c01d8569047613442ff85f901fa01144da8645078214ec9498b7d114e004428087bd170e011c00f819125c6345a023cca5145e1d1201dc03b008e08cc11580b1027e0a2c01d822b015a02c404183c509c1020e01d822b03ca075c145804701064f2c05680b10466205c27088d90c5a1734a0289eb0ed61ef4512428b8bde020a115c083072e1a3c2e6877700763c14a0480d301aa21f2041c2b50456020c01d80b5046626d4976422b810600ec0238233056a02c41db828b027f04fc11543b7837600ec15a80b50736020c02382fd180208cc9818a5305050ad6041810481a31dbcac14083807603440414145856a4d1a041c03b076e051409f80470106361c30d84f883c70f8c55b408380760edc0418f0501b2078a041c3b7030e020a1dbc03b1e0a402c5e9422b920e08aa145c817274508ae33194ad1481078e145803b027e05141198f05201613e406980d50456274c2bd89db03c60642145c03b027e05141454083807604fc0a2828b010613d4247428b807602d437084f8846b0a2c262418f877a10da0c4c47528c210e20a0c99917e500ee0dd8235031e00ec0a0868f03120834185946c84bb26f4544423583124d6c0a0818900762d4c21d820587b22a020c7c1050376063a0c8c0fd078208120c7c18926b6062401d80470466134c636945f01b202cc11a4165893e023c0b28d6a82931dd43b1849f05da023c0a441898076011c1cc41418466515c0a080d901ae035406982150076011c119839b03224d6c69e855f031200fc12e885725224b5c0c782c526da1b2c39f418f850e5744334912683130b1c0afc2bd0cc254020a0c03b282202cc0a08621015e0e6c27080470469050601d814128220c2c52b414187360b1a040cc6f1bee057a01dc1bb031e05049a3803b08760f3442493c1031e0504023868f05fa08349fb8081184630645d78c21183e309460a87070f5502069e088490bb2007c9368727137100ee0a082330312020401d80c08103063c347808101ee08cc981818f072628841db8aa518190ede119808101ee4c0c0c4818f0282030401e83b707262884552801f136d0ede0c7868e8103063c0a09347031e1a3c0a080f9031208cc1c98081076e0f6c2689337284a303455288b10bd625b21edc3b70282062430c823301020e4c0c78047284a1a3c2698c0d07b62a921dbc1410312) (ReplayFast.packedGroup 6 0x2a94974900b14550d467f98044857f00c401b8f9c81bb458431a9238813f2c1c04f8bcc809f2004308860280531b3c36092a70daa1b3c36092a706761b3c43d820b092e10ac21780290a5e4f02014c6cf10f603741058497085610bc36085310a5e157c311856712ce19ac333804f0cbe187c15f8aab005214d428288e314ae0dac5cc83d90fb60d6453f8ab3166e01641a845358c3e2ce49a545318d9e21ec10594568a5f515c471839b0aca159c99b8d150bf60f642de87408a5704145914529890654d21dfc63f077d0a3e14790fe871b1e1c1c644f389e61ada27cd397258e11ea147c529051e14ac9db84f1222a041459544f18d06137211bc4f1046d0a3e2958fa31fb64304147863d0822225c00684f9009a441432f84370a9a1a1a147c52b1f4618f4144828f0666431227cc52b1f464edc820852f0c7a3f6c86094bf05d20bc427c452f81ca03ac26e91148a5314ac31e8897001e4edc8208411175a14442ab911d22321a1c608865d180a4ccc4e490f30b46072442e8529221914ae7d190dd0a563fcc820452ba23e007c01680e90a5e14c48868079015220c44388ea10a5514be32185310a5e4432298d11f01d2024c00f853114e244144d3852a8a63445408284410ee514be237882f223914ae7ed90c08a03120c98044f9aa7e432a27bc3b724c610fc92444f58c724f7c3438b61180913ce99988da87d727241f54135aa6e04d2270c30d06061c2a02dc64100b619ac21b8543086a09243b3862b0c5e1bcc37b88af0da61e0a068c527031a03440a844c78b5a2b2a0a7c521029d117e320845e85eb18e49e982f50d0d056653e815885eb1dc43af82f4898b20d49cc4351a4be4984903911123e20d448cf44af83220b1a246d1f524361d4490e447f91620e5ca1292e888f700d417894d288eb1a7c3bd41dd8c3a184c0ee8a9e88cb2dd45d841cf8f02087c0cc85b3039d11262da88ca872f1f8c3ee83ed072d0dc63ee8370855728fc15682ab200d103e374864e87b713442b4418b8f82147c4f394fd27a61a6ca72864108fa1a744f74187841a198401340bb8076062c0c380ba877f0adc19941d5857207521c1c63b29e1095e31b8031054a095a1bec7c305b90d7e01782a90bf90d56a9394f9084a109c23f94e2864f3fcc26e804527810c8e18480e285df1ddc4e242db8c6a0aa421f804d07b5098e0e28bb8849b01149f142358c7e0aec9ea4233991a323c64d8c9515d214dc5b3421b8f020f4c64340b9878a02e20f8c04b051e0f6a0efc63d2185076e20884130c262c4a0eac63d0665074e0358b66836b257c2468228822b045430c419586fa50f20c1c6372956095a0bac76f27c9054e3468cb0828700ec09e86f08223185c3098b472a45010e01d8042820708d413140f9876a0faa06ac6eb021627c2064c0c90d8a0cfc26340d381ce0c9a056c69f08f5009601283c5027a08e401d83ff100e03e405680d301aa035c4b7885702360442056c23901fa02b40e982ee81f308e401283ff100e0f1409e814312de040c07e835501f1050e11c802507fe201c99b803b0a5d009600d83e503be3cd40128153028603e411c8395064e26420a9c23903be03f400d813d12de188c30d944b0af5009601d823903be03f406c80d501a64ba41f28f35003604f4012815312de188c30d857b0a9a1a22012c857004a046c0a189e303aa0e84552936d095d006e00d8c368223278c1d040f98076159202ac2270be6060a00dc13d047200ec00d852128ea54240a981e104364ba406c8db702e9006e00d88091a2a08e401d840f2016006c68a8809253e03e4347803b027a13449748175074208e42a580550296544497180d308ca04420bac14b07422f142b282db2879052e28a948e8223011400f868f022229ea07cc01b101200ec2ab815100bb336457f401b847200ec00d805d100e103c02e876f0ec61ddc1ca88070036128409e8239070200ec97481f10422085406c83ff01f215343598151046614ec07fd33327a503e611c8129007615840ca84490a4a0efc971801f09c22d4c5ac893706be23e43e7879f18f5017600d813d0076159c2b483a1064605d402e92e927d211d4126814b1e95017601d80f9036a186200dc03b260a006c34785670ad21494600805d27d204f411c803b074211d412681191e9625bc3e980fe803704f411c803b072a1ddc26285250a9a3004279801b00320e0c07f801703b513ce11c803b0866036498c86f103a617a2262c7630eee0e54403813d025208e41c0803b29b215843f384c502a2247c3598cd901b2138429d801f0c26361c983435580760d541e2814a89c300ec5aa8c21181e307c0ae835e829700ec09e82390296050c1d0896f100e03f4207c35507fd0d7e261835e827b0104022813d03135164023840f05b904f62708041008a00ec1d086b7001e00e497493f9201608e4a048b8f007e0104008800d01ca4cc440183dd0f861ed496d89f7161a2c2c0c48aa52a7604f460a8111939e044209ecaa50279138601c84e1201608e4a048b8f020a00ec0a884ef8aae134a09ec709027913860209333099f011435b44c9a8b21c9c02344c5802600940a9414b8286052c11c803b12de03f40da80ad0b9512ee7b285d0895f1cec4ca44a58cbe2942247c3050875014632c805102ed112e01a8d01014d11262528c568873)) (q (ReplayFast.packedGroup 6 0x1543a583a1003e04fc0a18f650a5e1bb465d825f2661050e09f833516a634da09fcc3900aa19e43fc83a30476009419a92e9012608e406b874b0742292c18a801f0f3232445c2942d016602bc13d8b35179e050c0b88957043e22145588d2f035a19443828d31266e049c9e683050a8e1a3c035813e84f708e46a2827b0fbe4a2c18283fe847730e401d832080ab0cd404e805502b31ddc9d44055813a0dfc0488055066a05641e581530076009406b823b024e155c60495d10e260bf405782bf26ea0c941f88b4d17260a5c3a243f19a2e009418a801f00d61d147ea900d110615ac2eb829517ee2fec5f7867b0b3240aa1e5c025003e50dc648437f866a0094048837f16d60afa1bfc33525d2009215fc02527e60c145b64159866a05642ab8c510076009400f8c15181208ec06b942d176a2d7462f871305fa04c43a2855101bd056619a815918d2009406b801f182a50b45da8c630b5a31943fa93f3280e0b2418c8c4e82b30cd45b5802480ab01540ac82bf066b30e4190cb09068e34ca15fc7ff004a24bc5a9933304724ba49988d0306ca039c50942ab841a0bfc1554159803e056465c40559eca01540accdcb18ce0d1c5a98b2c80ab009436686d11eca1f9452589ff0e2a1abc02284110a3a0f9c5374025987e007c648802500aa02e605a80b880ab01545e740b987ca02e202aca8700762e14a2c809d1a6602445a9802500aa4d6c4a08d1707020e4469b86770ff205641bf8cdd19fa34bc36285df0a6105662a585bd1a2a13440ac40559a622d4c69b823919ba287c02a8cfd07220fe41ec8a311a1d01564eb891d12a61b1449089190b5a17743fc838706421ccc0ae89f32b1a520494c83f100aa195433a877d11b9009600f8c91004a2d4c15f4025878e29ec19a8b5307ca49645cc80250f1d0f1e00f9459078e4ccc393809103222e621e3d45900762ee45a68bef17f22d4c5fd870702a21c9c710828e866b291c5da42bf836600ec14b803b02a208e415f828f0f22515c54342bf84721c9c41a94572752340c2c8828102a630e214bcb85052b04c469541dd866a3e820a9c153154a0a240ee82af052a4d348ce41dd82a62a9414481dd052e4d347e241dd954a0a249a69012831b06340a98aa50512077414b93bb1eed07760c68aa505124eec7c4418d82a62a9414493bb20bd054e0c68289154a07740a9429b8dea27ea0eec2b10532463a0c6cfeb154a0a247df829b02a709341e3414b831a052a048c01f192100a68738ff3266e00a427890ec8053433c8738ff3206e07748788f9501d24cdc048801f094204149398477079643ac014807903ca20a445d9397218e054c98b830305120afa1e5cff30942041486790371f2a03a404883c50df62c6c21e90e8857f115c85a41dda1ce4cdc0ee8ff3206e0244867801f1f2a03a415f844121da29c47ed90eb216a23cc4168f3e857f433c7f990371f2a03a4048801f057e43b426e8fdb03ce328215fc4a10dae14aa0eecff3206e433c00f90e91f2a03a44d38fdb2169054e1e5958115f102468738ff31fb6054c189864328e2439c7f98fdb02a60c4c3508643112e004481b8411078a0afc877847108de151487690eb0e4212f438c871d26fa02440ee835a857f054c8738ff31fb60c4c0f386430822170c2e4953709ba0afa2a2c15321ce3f6c7f981e7206e11c423790ed21d613742d1813482a7439c7f990370c86104428e90ef08de11d487540a38146054c5dc43f187e22dea294c76d28b5122e8ef865323a910ae3a8828e8817019c56e42139b0e185c73841d982fe071400140438bf2147c02195350916122429485f90a3e14f42a285430856084c205855b2652076423e83c50f5e173c320858a8ab7147c2fc85290a7a54d424485430426102c24589e48427084ca9840438abe010c2b0454f8a7a53da29dc7510562549a126d34d0499146628c8b568a6f520c0088ffc82eb147c0ba417781d205da29ac7a117b901a661c95b700d201ac556453187de4c52053c0e9014d14be7b293f314f512c60268659052a394a236c46d038e0714847446d96a248820b7c10d02dd0ece375932686af071c0e190b0857f11b487641e5805a15e20f0c4b12a0d053e15f90b9005e3eca08ec35707662afc08e8b8e822b17e40f2811480e300dc491949300e221c208bd493000a254208ac7c513bd02ee01c81e10176053c08b81152a0502ee0f08039017512f612488aa85cb1f6c17243718fd20dc21c7ca3d058d0dde3d18bec85cb1f9417242e7a66e212a0f3c08d062506ae3b78190833b12f469141738712348207dc173177255cc566408d833a023411d80fb0d6e023411d819d01ae14bc98180fd0bf21e3429c40fb86124692046c19d25d2079c0d5819d011a14bc18480fb06ca26d41738d3509a50b9e184949d0d42379c257853901f6035c142837718f1079e982819c83571adc18386a103cd06760ce81ab0d6d08b66138bb116b2311462186c5043e30a20f3c41f03c7011421d41ab83560c1c21d41ab833a1a840d1c28b0d6106765a9852f26421e34498408da66650e40d5822d0d4239140d1819d276a02340f386b1180a550c35b8909051650b41638105166217e42e782e71456078c1c7927d0232419c9b7419d8d42068c72293b5033914be32086a10ea5125e4328044885f147468a43598472) (q (ReplayFast.packedGroup 6 0x9f64e284f4831b1e840e4818c81eb1a7407a427b8136393211bc24b049207f472383171c8501de022850500ee293c4288b99293501de04d808f000239341748f27003a16bc2d880451e0208dc74e829f02e221bc45983d71e120c1c7688077089603a47114237813600047938e4d003a11bc78d80450c8a23a4a53418d85d221cc45a81711d3a0c341eb8f0882e318dc14f83de800305c40c6809b011e0ba42f185df0bba39240008e99046e09ec776846f1dce3b8434f8a710c864ff420a8e1f1dca14147398917038a21a4438880d122610942dd8ef10f32242213dd4d1000108de174827b1dc2190c9fe84150a0a39cc4cb8916831b026c04680e505d23924766818d061a3a6413e8ee71dc21a7c598800101ca190c53884931c3e402c77287bf0f8e1ed44d38ef111a614b49e5800f0026544411b885c84fb178c27c846f04f73b845d68eec831b023418981719fb63b8204dc09b02e23fcc193885082e302e404dc0950bba26ec7f9809b0d3e4c0497a86b50c8a06344af817110a10636000809b0d3e1ad432292f5260226ec7f985dd0a0213442578e1f25c63bc474c82a918ad05c600f84d1095e2eec668409b93761adc7f9803b01363b8400f933302e24a745ad8e7a82e3178c2f0817109a2152c65e41718bbe17842ee8cc90d32333204dcff310a1023e0478e671fe63cba04ac08d061226ea047c171011e3ac47ed8f2e811f023c7a6869f1c6e1f6411f827b1dba0234a5995371e7a3cbc0c680950136269c7b792f51212137418385a284f701dc11f8f2f031b023c7a68e37005a1f6494f93fd14e20a3c2828f3d080601340c684e5021a2042047c5df1e5e4a7c32193fd1fb60a3c2828eb102e211bc7b595bb1ec6139420488f11e2a233caa4827a81173304241808b011e0a5c269427b869a3b720f1c01f054209520c6c5111ec505c600e8ef482d34fcc2578280828b1adc1e7877881ef16443dd80f681733fcc18881e28167496457f408399be08e406b80b30106201c1ff80fd062202e209bc7f528a102e605c823901ae516407e880707fe039c97f83ff2b22525408fc057142502e611c80d728b203f440383ff01ce4bfc0068a13060102ce01d8a39007203f2041c0d7047200ec5c381fd02d202e407e8083091e2802041c23901ae03f405780b3286e256c0418727007613241d0846504f605c44ab8885023e05c411c80d701fa024c981803b05a606341ba827d07b604dc2b240b982d21adc041c1450e0a2d4c01d933316b6007c5f8933107ba200c42480d7047203f498183650322039c37680b908fe11441f68219292a1af401e8bd110763504a9282d3010505165a9933326620f7442480d7047203f437681450f8600ec5ad801f0322119452a873082d30afc0b4838110920bf46a141699a86035c17e884926624ccc190801f1eca05a45dc8cc727e624bc159825f193d0c8699888490f860b4c86d819101010c06046832a85fb00ec649801f0ad21c9c14795c927820b4ca6390da85a7064434742bf96a602345df81a314010a5e3008372852b415c0e2918484770bc412142158e2218cc31b918320aa42fc3f5917e840745f40e290ba83f754b40188a6881130224ae6418196e219dc5b7416982d232920a1c01f19022bb419f8caa827f02745748c8f192e32341fe8b66826f04dc2a4821713f210d209bc2152ad103de44687b10b2102e61f48055017e00ec09b8c39170a03dc3bb8c39003a02e209bc3e9017e509402a866f07d20fcc4018c391a66054c33c809d072a284c07386a881ef015401d801d170a1a3c05ccfeb00d6345a02ac39b170a015499980b901ee34cc9998bcf073a02743fc81371a56322c3828190826f08e400e854b25c2345c69684d10dbd03de1ce809d026e03dc6994137844e087c5fa40f78702007469880911a2d02e61c88cfc812304dc33b84c301ed01561c88cfd07362e141ce809d1a66050c584401d803a0242012c63504050076012801d00aa06cc05c83c6804b00740128b5300aa266c4ad813f28b22e1467e809d1a6e343c3c08d330fea07ec164823901ae2f3c0c0885b266e34c20fdc73307de009406b895f27e60cac69486bd04d2178c3404181803a2a34012401d827e01545c28b0903020e7400e418180aa00944cd8cfd013a34cc0a1c3fd1a2d04fe02a839b027d007600f801d1732324200ec13f003a201c0a1401d827e00740a1cb8527820154012899b013a34c467e8a7f0ce5007609f8b85179e009402a899b19fa4f046988b0918c2024447480250802082c02a801d0d0a550c4b4401d82ba0244474802512b62c24200820b07f62cd49e080551a2e07ec0338143003a5114183832e82870a546d98abd030104fe012801f027e256c648413f803e32445cc805506d6200c338803b1a6e29fc6988d0f04362f3a02ac13f00aa1d2c012801f0286305452d852f25d21a3c180820c8287050c01282bf052e08ec16982fc852f04fc5cc423b86420b2415f84a10476050c09f80550e9623a414b8a1486430afc0a1802505fb257c26942bf804a4c1419a42978d1e0aaa11dc3cd028604fc21d8a7f004a0f3409f870b05920a5c4ad93652bc608ec0a18a1509c20a3214bc13f0876296a11dc3cd028604fc0d6c43b09b9050e9e0813f812234cc09f802512b6343a09fc3a30476009419a92e901ae) (ReplayFast.packedGroup 6 0x1a743e0851f08fa124202fc05f028e39ec05481250002178c2ef85e10bba02ac0c68f27038a2f8c5f48be713822f84268846f1e36117432094a70f6e1e240d0418d815217e405580010a3e1774000814700be39ec0928be903862bbc78440ab815202ac2fc85dd1a4102ae0a380a9024a178c2ee8f27015606346bf84831e3611bc6b9418d828e3c9c054805f024a178c2ef823103d206946be84831ae211bc78d40ab80be00042f185df01564ccc11881e9042206941bb8d7c8157017c2ef85dd1b2a069411781e881530004432885080bf00040f2812500be010c0c6405f824a000420b85dd00be3a7443393371a41017e01a8247000219040c684171e4e02a478d84831982529c4f4873509ae003c02f9333007615da054c04505d200042ef85dd00f211bc22a88d5106602ac0548f091e5a3b447708883067e4f046cd42478002063420b85e30bba023c6548ca30906122424d84f282e311bc0b8418d8002063420b8f16831b00040c681e5882e21420c6c001031a091c31d824b03ca3c6c133c69f294e2c543d687c30f6e0f14296898b0996116424289d08497021c7114247831a3cac21088c310e6209c000864103ca3c6c34f8e23009a1ad400082e91d423a749dc828929ba3b820f2c001117e233c46188730bc6177c03c8455069a116c2378ed10c0e1a4c793826713ce3a741748f688343135c99984850e862f920c6c4170001044e37781131a3d051e4328000824b00044328e4c81371a741d5404380860002043c5e30bc2243a042c77705a501de043808500ed023e00f8ee0801314f42418433120a051c300800880ef3b441a68f1a800300040928851011e01dc13d809b1c9a063473d81a11e4e11bc22a88d511a223344198813117a091c0f28f230a0e138a0f2c85103ca3c5c125863905fa1084795424b90a2079478b85e30bc209f414b8422848f092c12380211da23a74072847a84fb21440f28f1704fa0afc17a42fd8c720b8217ac85103ca3c5c317869b0bea0b86795843f1c450afe2f185e10c9a0ace2148297809a388a13ece230c2e189430f843f1e562a7425d8ee083cb046c28a8e710a7a079430f86250c2e18b421884fd091216344e685ff0abd09ee09280771e3508de31c86b7136a2df41c641e5a9fa39c20c6c12500ee3c6c04781250136000403b8851031a143479381a18bf2177411b8ee0831b063472680790bc6177c0d0886f11a211541a6845b08de3b4434981e51e4d06864288e4d0bba24440d08f271dc217e411bc01f192907960f28f09112a3a7432286b483cb552432285b88343177c2ee846f2bd506360c681ad1cc506360d0818d1e9206b631c8de7136a2df44d741a18a1a3cac793863909ea0bd43af89b516fa29e20c6c0791e56178c2ef86b71bce1e6434986cb08b61d2c39688d0824b023c04d8001024a01dc0c694d71fb6068475680f51bcd06860d08923122e0a2400f8a591de10686437893510d222ec9fe85050c861dec35b953f0f321c343a586cb1e920d3476d418d831a4a7c71d418d8c86178c2ef8fdb082a3a3c7408e691bce296403c86372a7e1a4c1448e6f08b60bc40d088d4824b190c03b809b253e04947408e3b031a11bc4178e8a831b00747394125811e026c03b93fd0a0a3f6c32180010bbe17745d6812503ca063475181ad1d5107962ef85dd1c5238c40d6c46f099906362ef952d10d223b424c81ad0bbe21a447684991176115423785111eb5049672a8e3f1c2a54b443488bb069a54fc7234077800201dc23a885080ef000403b92f30c863b8203bc0010d3e1ad4a8f8645003e379c2f185df0bba01dc65f8ccd08ce2ffc26885ff0c02005c605933708020e4417082c080ef000434f86b52a3e3d9400f85e10d6e1e2403b85ff0bf2168c10c812509a2063457a8ccb067e32141ee8a62831b13447b287890bfe086400f85510aa61d1c09f41258bc6178465e853f08b101de000801f0bba3252000c09b00ee190c0c695bf27fa003c42e851d0a22000480592b7294d0006047809b000201dc0c681250c8656fc9fe8511046e03a42ee81e5162108de0058e2a83cb364ca534125824a0ba411b8e1514e23944026869f0bc61784adf929f1fb6003c71d8e3f2a76245c2428869101a109c2148e630c9a10e4484418d80ee023c04d82e9253e3f6c9fe8505031a38ec71f891710d223b427185111cb5063603b808f27fa14147ed929f05d206347408ea3122e21a447684e3035b14447a1418d80ee023c00093fd2b7e0074237818d001638ac28b8e30831b00742378643253e3f6c9fe8505031a14444178f5a831b01e417485e30bbe138c47b88f1108e21cc467834d08b6181c0c68e6905420f7a0c6c2e91d6e245c74d83071d2d0496174812482e301e422a92c703c9049632193fd112e3f6c282802b109e18dc12c886911da138c288882280ef214413e827b008a01dc00082e9011e3cac7808751031a0c341838e9d1da200d40b8898511be21a430786e91dee21fc9af8f23074604920c6c08f000201dc13d80451e023c240c68f270bf206b213ec27b008a01dc000808f1e020a5c784818d04fa3c9a0c6c5df0bba1e840e4818d122a16ea14bc01d0c720ba418682971d3a3c9c0b8846f10d221bc78d88ed126a529c271879907c23c8c0fa81251ded0a5e31c87c709ea1ac43af87710c55))))) (q (q (q (ReplayFast.packedGroup 6 0xffc11c8207250a4cdc0dd804f01b6021c14280190e06420428d849526e6014c5d540878512054c066880707fe08e41059285266e06ec02787390cca0fb4977832f05ca1e2c02982e7173d01969398ba080a7025c3ae818d00ca3f847d482f91289013e4038289009e05640a98249014e3d94043805325120334106814907fe081c10582391816257c53186ab08c20594317811106d105960a9828925123d9439c85d306d105269448f6507e6034c531828114420e5c30e821102c9034e02983dd01a6257c07cc281144230bc4fe40d38d56239c1dc811e810f029c7b28159100e1cf41a58395114a22742c78087263a03e2053c1590512029c1a58395114a227457183d90a6d029e0ac8153009e0a24403805302920fb411783e707b21e5c2c080a7030e0fcc02b8a2101a607740cd40a7814e3aca0eec1b1037605240c38807199e05640ee422f809e0524367815902a60a249448807266e0ffc995820b131d0526144815902a6013c1408a67100e4c6c403828902b2013c0a9828112be08bc36982850ec24a241f9814900ad08be1fd83cd055505660ac822f047a1374117823d04160564010804f05121ddc0628a7f0ff618fc252868a845f201c3bb840083bb20740ee421784724694042830501ce25aa0eec99d054607720fecd23068e2c1a0b4c01f18fa325a027c289003e201c0b481fd1eca1adc10b93e3045e128c11e8763009d08bead2956d0205085e14493fb278249cc9f187fa83fb05a440381fd27f64f041fd9273061a1fea0fec289008a0a2c9a68ff3020a07ac93995a50902040a0f5c4871a2905a6269823d25fe0a2426993c1266e22dc26b81691b260c446028afd06b105a6046828914b21adc4da8f6502a61f0c0b441e5a7f64f0426d41d1877a014a0e6d5e1001e13b20d7c06b1fd5069e04693f280e318cc1548070834b477c1588fe483430a8415791688337299c13f418ba57e5164a1d40858cb61f7c04293fa806f00dc0c5418d83d6131c59f85951685062e4918871108a21a447685fd09321684969416d9b1a069c0b6892310d223b40b8810d0dd2253c27381792ab905c68f180e9215105b682980e9228503f65b48cad193a568c654405d9012017462280fd024e30ec361816c81fb03f45a98c0d003e00ec5ac8809047a1e2440285bf09a230dc1b293c11302006c8d892e3085a119428885c70ef503f65d88b53181a0294622803b16b231042cf819b01fa309c0b887f9013a155c61b8c3d0972505c0e640fd976231042cf823d2606035c99b80fd09a230ec47592db1fe60f020b8d5ad188a1b145d8819b0b3e2d4c60680a5003e00ec5ac821f047a074442c8889127a0bec36e82cb094230d49708265273e0f74232802882db4cdc1e68bb1189216d462287f500762d6410f89a9181a250461a88cb0f52049c4b28465094e24f42ab8a8f0db1051e0d7826d092a11cc1b7821716620d043e54125838a4352091c31503fa2562000c001261504560008690822700042ba4101800212aa06cc001290102ee00088628153000440c409b8002218204ac0011259023e0008928810f1eec35340778202036442f405f838a435a021c63b137d002631d865f29e10006092808700be000400494791e2d002605480090136025400085e1028e010c7958e9d1e023c9c15480771e46144c29e854f097e13fc1618ebb02da3bdc1b18c4a80ef051c795809b012a3a74154863500123c040478e7b00ee046477b811311ea54b203bc001028e39ec293805f00723cac04d80951d3a0aa400485dd2a5a21a445d88ed00ee044c0b58ef70586252c0598c42811f05fc08685092925002604d809500021dbc0a388511e563a7402180d11e4e39ec0048f23031a23dc439808e8013010c00086f50a2614f42a7800909f6006409193eb0e4610da04dc05f000251e4711408f811e3a8204ad49d00bd022e04587c3012a0f144b8408b8f463014045409588be1eb41d5408b92e218eca80809b0c5d021e0928087028e0b82043c0bb010e051c7914087828e388c04388c3103622fc467814700021bd402f8ee1012a3b44258834d1d763c6c12494b70d3e132c2be808b07d902ee02f80bb007a1d5c00040bb8002045473d85270175045608a81a509c9045642880010bba141405d8171021a142479385f903ca3bdc37b818b0342388c46188c1005e21cc4098d1f0c12045474e84191e0205fc5c54115822a09620c5c505017605c442885091e4e079477b85f9021a178c2f0822f1d3a04540c5803704b221a440688ed1a3e1834159418b8c6a049479541158002214402f8115078a0ba40c5422f80021bdc2f085dd0c921ca42aa8d4883cb0004428805f0a0a02ec0b885091e4e0454784810d0dde044c47b889b06a60e8c1d285391da1068642885f90002178471184271e561dac99440bb90a2137c20d805f0176068408981a591de22f471180010bc61784026842708523cac32683828343017c01c80010bbe17842ee8ef723fe3cec4a5943d28ce02cc6fc417180be00043808e7a824b0004055c76b08be0f8a053c2ff12bd022e32087b70d61017e00088650002017c795863b10a2099c09280ab1dc23c9c78d846f003900b600f802d014d017e0558f2710a2017c0928e23087e3c5c0458f1b1dc2007c0b8418d8a121392055c0010c821f04aa18b15032e) (ReplayFast.packedGroup 6 0x2f3c238846f013e29c485b40059d8a071c3198bcf20aa11c4237917914e245c2000c1ef080e190c44b800f1fb649ac9fe8505076e0004829915b217a46148c18eb7038604343748633107e2f3c476849909ce15ac299885d02b645bc8958079089e025a000d26b0836000401489d92446488408689230bfa1ba431b886910de524c47689350932139c207877f28de1d3c9ac88fa800300041479269216204340394001a4d6106c31b8001021a00147618843215e21bca9640018dd249ac81e911b05f20aa40fb89850bfa1d3c3a680530f320004a3881ef207a0be41898bb8800317f43ce8799207a225443488ed10fe0be47448637038206e41e98ef321be00b4003810f28e2432416882cd0d2a0c5400089b306364172016d03d0c6e1ba427484e70ad614cc42e815b221641740258a48800b1ba4203810d25a63adc0db813908da06f472e893302f654b41af886907aa23b4a46849909ce15aca37885d1206428403d809a80074ff42828643112e57b494f80a71fb62194002926522fa498c1db91170c6654b44388845005a07bc001921e805b029c00290a9253e445c43292651fb645f49fe85050c86225c1db95ed24c654b44388845021221bc49a8825055218cc7ac8011005a496c0758441022e1e6caef912d02fa05ec9058049234602a40ad95d11232152c02f81f32bd22c8202fd17d042a07d4371952323e500b6053800521524a7c88b886524ca3f6c8be93fd0a0a190c44b83b72bda498ca968871108a042441882a90c663d64009926b094229c4045848924a605c48f1840500f2045c00f802d02fa05ec0958a490c5201ec03091a30152026c335815b123224342c185430a9617c46ca89c90ae63672001d0a903863b0c0018007019e019c5e64005a7fa1414af6929f014e3f6c432805f215a40ec82890ab1f0a18cca9682a910e221bc4358845126a203c03f90a308820314044908d0f42071c10a8bcf089a1834002867f09823f2a044c0a727fa190c44b8011001a022483e87691a2e301c17987bf0a96063a044c0a727fa14147ed90512bda42ac43290ad1f0a2f34a96886f126a07d42da8088818b428c7c2903b036611340028fcb01e241da03fc0a710ca017c8568fdb20a23e14af690ab253e40eca968871108a0aa43198643112e00449fe850514e2022c244807f036607bc2c2844d0006042c0bf933320fa420c3b4837105b217fc10c407f811611dc02f80a714e2427c43290ad1fb641447c295ed21564a7c81d952d10de24d4438884510d222ec43a86330c86225c009801127fa14140629077003a03342cf85b5042a07d430786e320fa116c03f952b20d5033683b801f055211340018bb9021605fc183907d210641ac071826f1366416a062d0ad20a23e14855903b2a5a21bc49a8871108a21a445d82a90c66141484687a1038e08540fa844d0c1e1b8c83e800708b615ac0e383d10a6a0d744bf83c280bf3f6c94f926b27fa1414af680a700be11c423780c501a629c488481c50199034e8ba9021221e18d415481c52a5a11344388007106200b48ed40cda7fa141494f80a71fb62194538901b22da44248ec80cd0c6a007c074844d000e112a062d25d14e2495202fd5ed014e00748f280c5014e4a7c00e80d300be2f3a069c0d3003a4ff4282929f014e06cc0f790d7266654b4501887123560bc449540d3803a029c7ed9140819b0a2415482b1230242ec101829d229e4a24989836107664522062c01d0c86225c05388651581029e29e851103b5027e0a790b91d8a456203dc04900f620f204ac9010129025e1208bda811708ac2694077847201da044c01d20ed021e31c89a480db0ca42f3406582b60af2029c053175a4382029d0cd00a640d487290e1003a11bc871847511d2124a02bc1a90115014e7f990e0804f0c341be4019803e00640278c0c803355bc013801f299a006400f92e90d1e4d1c1068c0c803300ec11c8019004e007c1c08053260612846068c95003e2d9c545809c80a7007c0b48c0c8033014c02b802715360d1c99b93c1101208f47b2801f0d1e273c0a98065025e2a8c576839315d60334944801915e212b4aba873302c6231420e81a080cb00ec9f980d704be0e8202bc027181600ec1d6405382f22a6c99b93c110123d941d0956f02d2049c49792e927e6039c0364027803e325a011c4c32b39005e00b81530eee0a240a98157004d0066032928901a6298a00bc289100e005c00c83f300ca03343bb805300ae284c00680230aae104c0a0402380a6005c144880700320fcc032805705da1b4c02780cd0eee217c011406581f24ccc35440578422083c3f28089065d014e144801700320fcc0298057050a201c08f80ff0fca1d8c1f540538512005c00c83f300ae0a141ee93d28047134c5d04019851203349448017100e100410682072b724a8400c8053004603141ad4053a782201c9fd8a6324e607941464023a542008c3f283b91509008e48d85e6802f0a241778153019a4a2400b880707fe08e499b804f00464654531927327da2e82011c807138a1d8c315828905de054c066928907020ffc11c820b250a4cdc0dd804f00a602fc1bc806504662774011809e80cb4a2451381d109a9014e24e8064802f27143bb880707fe081c144815300a60a0413f861d002e0064171870280a70a240a980cd100e)) (q (ReplayFast.packedGroup 6 0x128400340338ca61afa017c63b0d0d00268e58bad00120304019802f23c201c4163876b0c76499a038d1cb005e47843b780090c8e1462017d1cb00660a2404b90d5227e248c435880f10d2203431b91dd0a1a3f94017800909be3ba403b91d500f2477c03f8071087e564c213842529f21b9c372874f28a61b0c04a40798b3a0022019c009006616748e54033806601de00091ca8067026c019807721aa477c89f8635047e2e947f291d5087e0134201802f0012137c774952d04b607ec434887110d60894096817b101a2094407880b06aa031c03e80790175026e8ef80330a0a00247f28077227e2e94018809b237e472c020821323aa10fc06280a78ea2564a04dc077174a026c02089b680ff3f948ef913f2a5a21ac4078871104a21a44068635006208fc5d2800909be3ba48ea848b04b6100c21f9527084a53e449383550e9a1d3c3638697022900ce00491cb141a00cc86a807f239601048ef913f014e46fc06180c58eae4782061c63500123f9412b875110de21ac49a880f290a14ec8dc86f923a9029e01990d52396010404dc14b001101fe019807f21a900ce7f280a702fe46fc04d87770066027e32f950080673f94053817f237e026c0bc81290012027c9a680330c7e030c9ed850f020a2c7204fcfe5014e05fc8df809b0eee00248e581790a2252940ef81050206102c58e409b9fca029c0be817b0012137c77491df019a44fc04f80c510864754245843f2a5a096c2b78869101a109c2129453019623fc48188390136042407940cda69a472a062c0c52372002429e91df1fca029c0bf91bf02f244fc04f8635126a472c28885650e961dbca4291e0818b033c00440a780123f9401780a7108601dc09c810b237203140668008819f14f427f80cd8a22472a038c43f00e1031661e92eb02060db41464033963e00ca053c077013f21bc7f2913f013e4784a9680a723bd027e89f886f12462e94081809f0519030650691ca814f1dac34740098012029c8f085232395029e0048fe5014e01dc89f8257237e472c29290d512460a245d280b982061ddc0ef40a7814e01de7ed91ca8067477486a80770065029e89f91cb0c6e3f94018886f126a21c4422886911da476c37480090a0a149428e90d529ea4772004d1db1fca00248f086e9014e44fc0188637012e4354086850b017221a4438886f11da211449a8983027644942b581b30b421e642eb91dc8173025c86a80a7227e00248f08fe504ae248c8df8289174a040c04fc77703be472a04bd29f239500260538009012d01fe94b91ca80133f9489f803100120a348df817f23964f2c8ef888b10e22094a7d800123a9002600491db1fca034486a802f021a14248e591dd0c8e4f2c9a0926f02ea477c83a80b9013e0d0c8dc913f174a3a8412281330c6a21a44388ef310620e8c25a8e1d23ae4ab4a678001234d0026004828901820314081807f1749031606890d50c92030c05cc09f017103060048fe5237e0a340d282990ed646341448649218500260048097a1aa105c8e54009a3b604347f2802f018246fc0bf81391082210c410886f0012477ca9691cb294244fa004d3cb0012025c7f240c1a3b6472c06093cb23bd03068e594a1227e1dbc32393e523721bbc7f2952d0c6a21a455788ed013e52a49de91dd059e475a019c0b923c241d4019812923ba118c06091c30f42093415d91df0c6603544e591b923b60e4497540c1a3960c3432540b98ede009c14d91db01724774284812903de2f442918605179d02e628f80a7a942472a04fd075025201dc0e191dd2682470a04bd3db29c64752045cbcf0dfa2ee2044c0b9020901fe330838280f7293434791ac80ef049483a4073813a31146918b8d00d6355c0609507123a231c22340619abe02746a187270e0e40ba02fc74b1b06087c03592c280af039400f86d50032325c5b3899b07fa3232024d5cf2ba900b631e8897002600b44b8804901ea107a024c63d112e004c01689710822015c0078fdb276e01244be86610cba300c4e481e729da075c26e40498c7a225c0098236805b18f420888970026187c54e87372a860ec40c581b0805342148419089006e411a003c007085e3fcc03b4007885e29fa002c05d187100067f98bad2bda4a7c0538fdb10ca190c9fe88970a0a00340098001000a0edc0148a0301c6001c01686b7180a0ba421b854b0a9a05b41fa82c707ee2e641ec945f01c100b614493e91f6d001e3218897001a004c0008029000d00163218897001a004c000800500531efc3da818f0a8625d41f381be800b190c44b800d000a001e60281cb0d61001635b8643112e0034009800127fa029c2498c050b0610dc2a5805907ea2e62001c6a1060e1ad2000c0030c86225c0078fdb253e49ac9fe85052bda029c4328001000a001c014863725061e84762894d0bfa21cc44a8f73055240fa014c28f06ae043409d884310de00a401684091ee215ac42e893a805b3e2c15490b2805351f448582f92165001e4328fdb253e57b400180a7000200140f78643112e00349fe8505005204340039091244a40240e2863505521132003c5052bda3f6c01b828914463f0c458951902b6152c0b38a27032500160f78007000a41245728bcf08de271c5389156800f0a3c14a9057179e11c4237917b14e245ca002d26b000a42fc81886330392) (ReplayFast.packedGroup 6 0x44c492406d94fe017626e8008808323a4530403f8c720cca01cc07d007201e4082803f00822b8c02e88e9173201b4039895b067501e601f804115c601744748b9900da01cc1ec804680e74f04540405f85922c0a020c06d00824ebc02f868e80db017401f8041057a0b1c04386612a02017c47481968083010403e93c0808301f401f8073058e057c01c80410942041453f404180e600fc163800d057a198414383150512007c02080390056003c03682c912be038c03c84db00fe403c074909680ff136c03f90970106023631b8085815648ea041c25510d254ec43f823b245d01fe4518b0680db00fc03982c7001a0af43308287008201b44af807909b646d203cc085034d01b602e8073007e0b1c342800d057a1984143806d28e101ce006805d00fa00fc03c88e927822e64039820528d901ce006805d00fa2e64020803f00f201fc1c288e90f9a00e40078c37273e0c744a18cc100e501fe4e293a9289e0c1c105896d06560cea03ec05d0082011203cc29315c501de38d847880e729cc00e406d85ae09da02ec01900ba0b7c1b5405d80323d9401f806d058e0af4330805d2a02017e403889d114a163c1da8ada80bb00fc00c806d058e0af43308f650026003c006828700ba515c105805f065d017601f801900da0af413493c100b901b6011813d0da901ae00f8978806b458401a9096808f4cdc02384dc80c31d2431540238046015e00c801f073a0e6c647809d003e015c574405d803e2d9c646809d192a27cc64b40239eca006452e803b003e017411c8061004601e400f85e50031018601193c080bf01b499a85e680bb516400c40478876001600280231fb60112011c00503124f8a00bc01f191d001600b800509420ad2002c023008e4cdc6908017008e079c057809304724cdc002806100be1fd4039808d00462d4c03f809d17ae34c40b3821f28a234444ad8ce10d8a223c6828391028e310c2ea833d173d011e02f801707b2008c0398061000a0fd403e806b008e34440468bd7013a19dc3fa8b53070201dc0b38d84808f027433b83f516a600ec02383a10106025402e4083803a06bc61c4047813a0f641e687f50722020c3fa838100ee011a041c87919f1011e3c080470f4901de4b1896512a624f439287d50b4d01ae0028017013a0fd403e83d9079a018402f87f500e602340118b53179a3434690821f00d60e4467d8733180e232c623895d0126036446486c31a3101ae01d83a1012a30da002c06100be1fd40398017011a008c5b683cd07b200145e68d0d1a42073c2ab8d1a800b201c00b8b6d072a51640308073004600146218d05009e19ec0358feb042e4a841358ce0800b51640308073000a013c33d806b23623faa02fc06100e6005c046802316a601dc11c805f0e9651641ca8b6d100e31245ee8d271ab60f64027867b00d6025c04d8fa91fd63e447ee80f7026223947f6405f8046005c5a9805f266e356a02fc06100e6005c046802316a60fd403e8d271ab602743fc867700be0e4443c8d0a80bf349c33b87f917ba3124093806b174a017c69b95351fd6353c815833d0a960d3c041409b823a035c0904061802e2d4c6af80730046355c04d8017011a2d4c1c093371282348c5ec807f013a0f34689821f0fe61e040308c450722341c3998d330b6a02c4023c705008d02c63f981610f4d018604e867d00d64b0c030854b1a95026e00b808d004651646228d231aae013c03580971f22155c5194097802e02c4046c3e5011901ce01d8b8d00e6005c5a9803b012e516453a8b6d079a0f645ac8b9100762e14027803b0db624e44a48b8108922d2a04bc023002e2d4c01d809707222e2c99b925912822e141e6809b00762e4204dc09d0fea00ec5c08b4b16fe16d4399831911960b244ae80d90d7a1b149f98b72812f005c11c809706a2517a04bc68f0076005c5a9880907422d6404acaa506ea024631581a280e700ec5c14023802e2d4c01d8381004601cc04e8b83171a2e442618677012a2e12039c017004601cc2f68b5300760e0403f809d1a2e349c691819d15c22d0461b8391066d01ce011809d01360e0404884b715c224744508097004617b403f80730722341ca0d944680e700ec54780728123089c1c0801d012234ca04dc2270046005c5a98381013600746e680911b9d026e00b8b5300461fdc25b94ff070202746af80978cee1f5a04ac7d715c1023605a81e68047005c53a802316da0f34a2c8b53186e349c6918bcd009e1f4468b4023802e2db41ec8a75072a51645a9803b00462e345c88b4b1702130c10d4023844e006c011891d109a023404a8a3118922b4c685409597962b4c5d8408d986a2b4c67c401b97b2344c5188d5e802f01dc00d9459072a005c606401b803601fe54e82d327661694998407989425004251401b870201dc00d807f0312006403c401b80ee4cdc404807d003601fe14489cf00323fac01d81d3191d01f616985a50a52162200dc07d00ee08e4082900b25d217e403f8019139e006c86d907b23ce07a4131407f90124cdc11c8391008e0b042cb89e1141d01f603b8ff3031200644e791d080f300ec60f8c1316aa308c6108227012101de046801f05d208e401d8189136a1adc999836500ee0e5400b8285186e311461c928b09720174116407785d2062452a801f151e26347f991d080e3))) (q (q (ReplayFast.packedGroup 6 0x60433b806715f500ee1348019003e050c13980fc806f219c008402d800a0baa015c009002600a400c40138026002400c80030572007435b92f52666212403d40138012006400182b9149e1ada007c2570109002e13a936c8007002400c800b0006001415e400b8012006400282c4800718fca9f900f0c7e466c0048f65236a0cb418b93450012007c84b8105074d00065d680011fe600140618003005a3f6c9fe95bf0a220edc0078047001640a47da82a71ff5003e0168058800700047f9864327fa225c288859a80033f6c9fe802b00264a7c00180011fe6001428285110a3a56fc007803722a2307402b4037a4d6001401e8037230a00ec8c3403d800a42fc85e803b8562015a01bc17f006e41448bf916704060ac421f80ae806f05fc364816f230615ac2b6885d22e100ae009929f00063fcc00293cb0b3a29b44698fdb005a1414038800f005645ec8ba914d209e42e48bb817f08de05bc8b5856b10b9004e002824f002600dc9e5802d00e20a3201bc0050026093c60e40138b82004c9fe4029800a0b1a009c24f00060014014803b058e000c01480710a0a00c494f8ff3000a234c0168013046e0ba41288871108a00f40268053006e4812026c04d2072443c2378345220e1e64249404d806e0764851403d851e429c0ec9208805314740388029000a013402a803d24d200b49304055a4c600b492d404da41a00b4903403d8dd218dc28e80710a0a00a494f834504ae1e6443789350e1e1d2c01e925f2236024c0bf9492807b190c0cf402980624a7c00180011fe6001433782a90c6a01742e093fd0a0a147402a95bf007a0134374802904ae52247634029849e014c0148099155d0176154866f049e0166001800500af0b1c01d4055a41e4934037828e809b00f40268053220210fc053404d847e248c0268868807b00f490580a724910136203810d0d92202c0269202808f02043aa404589b20cb2021c7dd29690046807817f21ed001e9e08005800a001c53f80110736001c1ce8569008e00140228fdb175a190c7f98865082a144400088970086003c35b809701621b2c2e38059019901160228047000a0044267805500864ccc3e080ad00f5011e00284dd000f001c30a80970c82010a003d3370022011c022830d03d600b402b819103561f0c0034057808a0044186802d0582225c006830709ae0f9c4af8c05177a01a2023c0bb0d6e010e0238045000a015c99980bf00220e6c1c8839d266e1f1c68a8055037e26d426b805d13921d242a5881d008501767b28bfc8087159426b81bf07ba1ed43e3880313922b6429f8a630f7a2e1c66f80a30086325c6528cc701922bca02bc047008a001453f84dd00ae0022023cff30c86200c0088fdb112e003c02388e307ce082c24387c90f1a187c4b494ec808f001400893fd073a0e4402384dd14fe190c7ed8ff32a7e0e7400288b90149011e401823d0a96238c3bd81bf136a0182008c00500ba024405a804705160d4402283e70732225c008807f00c6168c2ab854b0f0a031203fc497008f01fc05a804680ff01740489333000a02fc03f8019017902d602e855d00ba15641cc93fd003202d2048c6b7073201742ac86b700ba02442ab83988123024424b86b6812302441cc86b681231adc02e8809000a00841458351008a07ac04895bf0926550c602819709ae1f8c59e800d0022063c24f82110b6e0316281868f151e0124814800b1f1103060748ad680bb093406280c1000a01741a8804509ba121c5d28009003a000401d80cd81de09e202ec0c1000a0172063c037214503162c98909000a2954022802d03aa4ebc060814d06760022061c64300e21042060c00514fd010e00f82e9017e010a05ec55700874ff4839402f80861d9401740bb8f861ae434d87c30a820b72059c8072a25028615380311d4207c41d78869070e09c2045c31128bd020644382a7054a3e2203fc08b2bb201fa03dc0bf08d500ee01d9333007602cc62485a9188500ee5d8803b0b6a312201dc0bb188601e405e823d176216c44008add18aa028401d855d16be11940a880671ee602fc1cc840080771a3c040803b00f502f62ac855700f502ee2d58bb0816f23a400c405d8032017205ac68f050502c654980b706a202f2057c04d063d02961cd8391027d026e3a8917a80ef1ffc03b40378a0e00da04bc1a30d6d025601881e2807b00f427b4093805a561a012c2910049020e18683f8807700ec9e0407f8b8a2c2203ed5d715f60294564403ba66e00ec1cd8c3900fa00641ec83e7173a020a03ec03b00fe4cdc1cd839f20f603ec1f3807d013a1c9c41b91ea81072b446248bb1188a30d4110813680ff00ecaa980be80fb156403dd3c1008f0014547804700930124ae98c36808f1a3c7f5801900f6011c3478feb000a006403d8feb06764ec400c407b800a40940f58a7e80f3202400293fa80df10fc3cd4069800e0b0426b9471180a257c0374007950612ba001c00710ca190c2088fdb105e4a7c7f9802d0006402c2578a1d179e01a42ab868280d30074526807b23cd000e94f80070c8620bc7f98079003a225c208851110ca2b040068fdb005a137426b85ff0ab2152c03482c70582000c4af807d083e065c34e822880fb135c3218897001a0f9c3da81b5134501e600e840d03de2f3a003c01d0012190c003841080e7) (ReplayFast.packedGroup 6 0x1d7c3b880171585008e00282c5002200240058c0102b6016c0594017800a23a2006c00d001d0056013895f001a006418987cd1fe600541918012801b009c002803b006e003438b871f024611f2006c00d007600dc00c88e9106a201c1fd847d0da652e41838044801b00ec01b803908fa003400993c12a65003601d80370ece005c0118a13001a1d5a011c039007600dc3ad876703f211f43668023004a191c53b88a4802f00e401b803b0032220400b8d3503761d9c01e803f133e4f04200820910a500fe01b8767007234d40f2801280771f6c3f2803b09660cc201ec5230a9a13bc06f8012807700e401b803b007a148c23484ef002500f601d8015007602dc01b80390de61f6c262872b2972191c009403b816e00dc01d91a708d228ea01dd3c1001100de01c88fd138600645cc88e912b6201c027834b278225ac16480368073006401f8d35173223a44ad804f27820114229805e806f09745814035806a444a019c03322f100d621580528067026c8a6400f801e01b2018c00f00f9005e00b8076805f003c356402d801e176a015c00f14fd00a60078758804f003c19d4025802e27fa011c01703fd008600780be802f003c0104009801e1372001c017212e000c7ed904e8007429c0019039212e4ff400490970a3a144406390a4802f219484b4015800a0eea009cc010023003c00881fd186d00460098017002a009c0084013802e266c1c893c10025005600f8015266e0f646474015803e004c4ad8ca88023005c6908011002e005400f8d19191e2c1c6918d0d013a009467d80cb1b26089436187f9179a349c0cc8781020100460088b82802f008c00b8015002209845c1895b044e00a41f7815d1a322c1c6918d0d013a032c0f086c30ffa1ccc48e89191142023c05483a906cd00a64cd8cfa8047005c00a85ed24e6004400f814316d232b4011899b1469005e00f8c8f00222e0c1ce89c528ae087425480150bda49cc130820107b234645838d0d179a266c69380cb033233ec039893e802b007c6478017002a009e5b28d20802b005c130895f059234d4134896112f600440128d2119f62e0c686809d179a364ca238d27002a227a012d2591a41005e130895f059234d4134896112f600442f68a7f030a29d41008388802b22b446b4011803e323c008836b1006295c338839b17320f64130895f059229fc0b9401186d619c452b81bb002e004413040139b362c8419f8cf0802349cc1cd8b9910060f6404e87f113362f346908d27044633ec2fb89190e66346469181551a19003e00280790472212421d808b0d6d002e432800080074a7c001400980063f6c1448003174a02e41464003801e000c3f68014800700ac00780150702009c15b8065004a000c005895f05aa0b5c95386d3001e005480780090702009c15b9161011a025443488ed0cbe004c0108533005e48ec014816b020e004408c811b23da48d437584eb0ad62ac2008c381004e0094001800b12be003c00a82b722c2197c00980210da60b5c017923b0012007c0084029801e005432f80130042009400586d30006257c16b802f24760e0401382b722c2002400f8039002343dc008894f097e48d2005c00f002a00941c0800b004f009c15e40258026002419d802522c20024015829f003e0054046825310de22a401680290702003c80782bd00ce52ec1b0838a805b00a4001802b07024f045cc88e9002a19bc007841b00262c5c55d8b11127e247446384428053004c58381ed0011009600a800f004a08d48fe4025801e005431f958b002a0adc8cd8003201e004c004802506160bfc84b91b501d229aa012c3810049009e007801500060c34177809e802b48e400780030012007c00a83150052425c00291fd01c60ab4181916101ba009c1294029802a003c1918002804b295c31383fb07f2010c3564015802a48e40128003061a00148fe8013001223a40418a570c4e0fec10486ad0fba0dec47094df247500960148015a472003c00980030012007c9f4900f2336054c0258655188a00148fe88e917324f0400a916101ba00c401280a1067e19dc07080750139005602593bb039a425c0bb91b4801f003c0018005002a0102007c00523fa00540078013001248e460082ad194e2b5a015c00523f9005600a9227201e0a240098021000a021c055923b0056458415e9267006219843a587710ebe18ac31786e32946060a015c00300120efc18783032336425c8da80e900a100568078013000600246008005058e0c3c84b80e9160d003e002800309c200ac00a91a7000a47f48b083150006002400f900f058e003c434887f06124c048da8243245d00ae015900f00260122015c17922c2002400a92270006007c80782db24724ebc184863906660cb200ac005002a00ac016868f180100b60159161001247f414f909700260304807402ba2c247f401a9097058e002414f802a802b002400f9161006a47f414f874b002a458400491fd053e00d484b802b862a007c0468255004f21b4448834901d2403a00ad2272472300401940138112000e004801900065164004802b201e19140098003001200ac00291fd003e06ec4e280371545004e0749345212d000e01680090032000c015900f002619140029239278200eca36836b10ce009c3df881705ee53f49e9801500d500ee00f8c970076)) (q (ReplayFast.packedGroup 3 0x4002800d11d22a0a000c009002e003400280010c72499a000c00f002a0c440158003000a2e641ec88e9001a0044183802d01da03a404e80011802106c0719571088a006a00ac00d000a51b42b38569002e003c00888e90056002c6029501013a300429e8015032a250c1638384802b002c0088c010a7a0014019848d0a0a0fec3ed83f9040e2e6437f81350ad6161c29080150612000c01a81c308122f6433b925c802b0014474870b071e005200bc00511d20c343228009002e529c37f401786060c3c00284e1061a51b40418207001e003400483fb0fb60f242b388e917322154017894700590036006800f0046) (q (ReplayFast.packedGroup 1 0x7c0088003192e2ee401480310b5619dc527925e801700140068015058a00040078009028a1cec0ad800b0025005600081ac801b000400c800e8003) (ReplayFast.packedGroup 0 0xe000435b8001000a4ccc005800f0056002419c8021003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31348 : (runProg 6 (evenMask 217) (s31348,get4 s31348 0) p31348).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6657 := (m.poolC false [40, 45] [30] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h26 h34 h68 h88 h90 h96 h100 h102 h108 h118 h120
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s31348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3293 127),(R (R Z6829 u34 34) u68 68),(R u1 Z3 1)⟩,⟨(R u15 Z735 15),Z4320,(R Z7649 u34 34),(R u15 Z735 15)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),Z5178,(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u108 Z2498 108),(R Z5861 u120 120),(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨(R u65 Z221 65),Z3521,Z6975,(R u65 Z221 65)⟩,⟨Z965,(R Z4640 u120 120),Z965,Z965⟩,⟨Z2002,(R Z5317 u100 100),Z2002,Z2002⟩,⟨Z2671,Z6139,Z2671,Z2671⟩⟩,⟨⟨(R Z403 u88 88),Z3722,Z7141,(R Z403 u88 88)⟩,⟨Z1108,(R Z4810 u120 120),Z1108,Z1108⟩,⟨Z2134,(R (R Z5515 u26 26) u90 90),Z2134,Z2134⟩,⟨(R u113 Z2958 113),(R Z6455 u34 34),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z3996 u26 26) u90 90),Z7282,(R Z587 u44 44)⟩,⟨Z1394,(R (R Z4967 u26 26) u90 90),Z1394,Z1394⟩,⟨Z2341,(R (R Z5765 u100 100) u120 120),Z2341,Z2341⟩,⟨(R u63 Z3128 63),(R (R Z6721 u34 34) u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3352,(R Z6863 u68 68),(R u65 Z29 65)⟩,⟨(R u15 Z760 15),(R (R (R Z4388 u26 26) u90 90) u102 102),Z7727,(R u15 Z760 15)⟩,⟨Z1786,(R Z5205 u120 120),Z1786,Z1786⟩,⟨(R u113 Z2532 113),(R Z5984 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨Z262,Z3575,Z7012,Z262⟩,⟨Z982,Z4734,Z982,Z982⟩,⟨Z2030,(R (R Z5373 u100 100) u102 102),Z2030,Z2030⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6200,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u65 Z449 65),Z3762,(R Z7174 u88 88),(R u65 Z449 65)⟩,⟨Z1155,(R Z4864 u100 100),Z1155,Z1155⟩,⟨(R u108 Z2175 108),(R (R (R Z5547 u26 26) u90 90) u100 100),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3008,(R Z6544 u34 34),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z646 79),Z4076,Z7380,(R u79 Z646 79)⟩,⟨(R Z1444 u90 90),(R Z5028 u102 102),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2358,(R Z5790 u102 102),Z2358,Z2358⟩,⟨Z3196,(R Z6745 u68 68),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3413,Z6900,(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4420 u26 26) u90 90),(R Z7763 u34 34),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1837,(R (R Z5230 u26 26) u90 90),Z1837,Z1837⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6036,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨(R Z298 u102 102),Z3647,Z7052,(R Z298 u102 102)⟩,⟨(R (R Z1019 u68 68) u88 88),Z4761,(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨Z2046,Z5393,Z2046,Z2046⟩,⟨(R u63 Z2811 63),Z6264,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z489,Z3831,(R Z7209 u88 88),Z489⟩,⟨Z1194,(R Z4898 u120 120),Z1194,Z1194⟩,⟨(R u108 Z2219 108),(R (R Z5568 u26 26) u90 90),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3057 127),Z6604,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z685,(R Z4150 u100 100),(R Z7509 u88 88),Z685⟩,⟨Z1492,Z5084,Z1492,Z1492⟩,⟨Z2378,(R (R Z5808 u102 102) u120 120),Z2378,Z2378⟩,⟨(R u118 Z3220 118),(R Z6767 u68 68),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩⟩,⟨⟨⟨Z150,Z3463,(R Z6932 u88 88),Z150⟩,⟨(R Z912 u90 90),(R (R Z4580 u100 100) u120 120),Z7829,(R Z912 u90 90)⟩,⟨(R Z1918 u102 102),(R Z5280 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2624 113),Z6088,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3683,(R Z7108 u34 34),(R u79 Z344 79)⟩,⟨Z1071,(R Z4781 u120 120),Z1071,Z1071⟩,⟨Z2084,(R (R Z5427 u26 26) u90 90),Z2084,Z2084⟩,⟨(R Z2885 u54 54),(R (R Z6363 u34 34) u88 88),(R Z2885 u54 54),(R Z2885 u54 54)⟩⟩,⟨⟨(R u15 Z525 15),Z3875,(R Z7250 u34 34),(R u15 Z525 15)⟩,⟨Z1341,Z4931,Z1341,Z1341⟩,⟨(R u108 (R Z2290 u100 100) 108),(R (R Z5586 u26 26) u90 90),(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨Z3106,Z6664,Z3106,Z3106⟩⟩,⟨⟨Z715,(R Z4242 u120 120),(R Z7551 u88 88),Z715⟩,⟨Z1535,(R (R Z5148 u100 100) u102 102),Z1535,Z1535⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5828,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3251 127),(R (R Z6795 u68 68) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u127 (R u96 Z3300 96) 127),(R Z6838 u68 68),(R u1 Z15 1)⟩,⟨(R u79 Z743 79),Z4340,Z7672,(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5186,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2511 49),(R Z5870 u120 120),(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3531,Z6981,(R u65 Z232 65)⟩,⟨Z970,(R Z4664 u120 120),Z970,Z970⟩,⟨Z2009,(R Z5324 u120 120),Z2009,Z2009⟩,⟨(R Z2695 u120 120),Z6153,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u1 Z411 1),Z3738,Z7146,(R u1 Z411 1)⟩,⟨(R u118 Z1112 118),(R (R (R Z4817 u26 26) u90 90) u102 102),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2143,(R (R Z5519 u26 26) u90 90),Z2143,Z2143⟩,⟨Z2986,(R Z6495 u34 34),Z2986,Z2986⟩⟩,⟨⟨(R u108 Z601 108),Z4018,(R Z7308 u88 88),(R u108 Z601 108)⟩,⟨Z1414,(R (R Z4974 u26 26) u90 90),Z1414,Z1414⟩,⟨Z2345,(R (R Z5771 u100 100) u120 120),Z2345,Z2345⟩,⟨(R u127 Z3153 127),(R Z6728 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3372,(R Z6871 u68 68),(R u65 Z34 65)⟩,⟨(R u15 Z767 15),(R (R Z4400 u26 26) u90 90),(R Z7737 u34 34),(R u15 Z767 15)⟩,⟨Z1791,Z5209,Z1791,Z1791⟩,⟨(R u113 Z2536 113),(R Z5999 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z270,Z3585,Z7023,Z270⟩,⟨Z986,Z4738,Z986,Z986⟩,⟨Z2034,(R Z5378 u100 100),Z2034,Z2034⟩,⟨(R u113 Z2744 113),Z6219,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z459,Z3771,Z7182,Z459⟩,⟨Z1174,(R Z4872 u102 102),Z1174,Z1174⟩,⟨Z2179,(R (R (R Z5551 u26 26) u90 90) u102 102),Z2179,Z2179⟩,⟨(R Z3015 u90 90),(R Z6556 u34 34),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z657 79),Z4092,(R Z7404 u88 88),(R u79 Z657 79)⟩,⟨Z1466,(R Z5048 u120 120),Z1466,Z1466⟩,⟨Z2362,(R Z5794 u102 102),Z2362,Z2362⟩,⟨(R Z3201 u54 54),(R (R Z6750 u68 68) u88 88),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3432,Z6906,(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4448,Z7783,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1871,(R (R Z5234 u26 26) u90 90),Z1871,Z1871⟩,⟨(R u113 Z2576 113),(R Z6047 u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3656,Z7078,(R u15 Z308 15)⟩,⟨Z1023,Z4766,Z1023,Z1023⟩,⟨Z2050,Z5404,Z2050,Z2050⟩,⟨(R u63 Z2826 63),Z6291,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z500,Z3847,Z7221,Z500⟩,⟨(R Z1203 u32 32),Z4905,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2241,(R (R Z5573 u26 26) u90 90),Z2241,Z2241⟩,⟨Z3068,Z6619,Z3068,Z3068⟩⟩,⟨⟨Z691,Z4168,(R (R Z7523 u34 34) u88 88),Z691⟩,⟨(R Z1497 u95 95),(R Z5093 u102 102),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2386,(R Z5813 u102 102),Z2386,Z2386⟩,⟨Z3226,(R Z6775 u68 68),Z3226,Z3226⟩⟩⟩,⟨⟨⟨Z160,Z3488,Z6939,Z160⟩,⟨Z917,(R Z4602 u102 102),Z7850,Z917⟩,⟨Z1923,(R Z5284 u102 102),Z1923,Z1923⟩,⟨(R u113 Z2635 113),Z6103,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z365,Z3691,Z7119,Z365⟩,⟨Z1076,(R (R Z4785 u26 26) u90 90),Z1076,Z1076⟩,⟨Z2108,(R Z5444 u100 100),Z2108,Z2108⟩,⟨(R u49 Z2920 49),(R Z6373 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z544 79),Z3879,Z7262,(R u79 Z544 79)⟩,⟨Z1366,(R Z4942 u100 100),Z1366,Z1366⟩,⟨(R u108 (R Z2294 u100 100) 108),(R Z5675 u102 102),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨Z3110,Z6692,Z3110,Z3110⟩⟩,⟨⟨Z719,(R (R Z4260 u26 26) u90 90),(R Z7563 u88 88),Z719⟩,⟨(R u96 Z1542 96),(R Z5153 u100 100),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5834,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3257 127),(R (R Z6802 u68 68) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3323,(R (R Z6844 u34 34) u68 68),(R u65 Z21 65)⟩,⟨(R u79 Z748 79),(R Z4360 u120 120),(R Z7688 u34 34),(R u79 Z748 79)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5196,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2524 49),Z5918,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3547,Z6991,(R u65 Z239 65)⟩,⟨Z974,Z4688,Z974,Z974⟩,⟨Z2016,(R (R (R Z5331 u26 26) u90 90) u102 102),Z2016,Z2016⟩,⟨(R (R Z2699 u100 100) u120 120),Z6160,(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩⟩,⟨⟨(R u1 Z423 1),Z3746,Z7154,(R u1 Z423 1)⟩,⟨(R u118 Z1122 118),(R (R Z4822 u26 26) u90 90),(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨(R u108 Z2164 108),(R (R Z5528 u26 26) u90 90),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z2990 u26 26),Z6512,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z612 u68 68),Z4034,Z7340,(R Z612 u68 68)⟩,⟨(R u96 Z1425 96),(R (R Z4978 u26 26) u90 90),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2350,(R Z5777 u100 100),Z2350,Z2350⟩,⟨(R u127 Z3164 127),(R (R Z6734 u68 68) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3378,Z6884,(R u1 Z38 1)⟩,⟨(R u79 Z788 79),(R (R (R Z4410 u26 26) u90 90) u120 120),(R Z7744 u34 34),(R u79 Z788 79)⟩,⟨(R Z1812 u100 100),Z5220,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2541,(R Z6015 u68 68),Z2541,Z2541⟩⟩,⟨⟨Z284,Z3596,Z7033,Z284⟩,⟨Z990,Z4746,Z990,Z990⟩,⟨Z2038,(R Z5383 u102 102),Z2038,Z2038⟩,⟨(R (R u118 (R Z2800 u102 102) 118) u120 120),Z6231,(R (R u118 (R Z2800 u102 102) 118) u120 120),(R (R u118 (R Z2800 u102 102) 118) u120 120)⟩⟩,⟨⟨Z472,Z3794,(R Z7192 u34 34),Z472⟩,⟨(R (R Z1180 u88 88) u95 95),Z4883,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2187,(R (R (R Z5555 u26 26) u90 90) u102 102),Z2187,Z2187⟩,⟨(R u63 Z3024 63),(R Z6568 u34 34),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z669,Z4108,Z7437,Z669⟩,⟨Z1478,(R (R Z5059 u26 26) u90 90),Z1478,Z1478⟩,⟨Z2366,(R Z5798 u102 102),Z2366,Z2366⟩,⟨Z3210,(R Z6756 u68 68),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3437,Z6911,(R u1 Z104 1)⟩,⟨(R Z885 u26 26),(R (R Z4556 u100 100) u102 102),Z7799,(R Z885 u26 26)⟩,⟨Z1886,(R (R Z5268 u100 100) u102 102),Z1886,Z1886⟩,⟨(R u49 Z2596 49),Z6067,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3666,(R (R Z7085 u34 34) u88 88),(R u15 Z320 15)⟩,⟨Z1048,(R (R Z4770 u26 26) u90 90),Z1048,Z1048⟩,⟨Z2065,(R Z5412 u120 120),Z2065,Z2065⟩,⟨(R u127 Z2850 127),(R Z6311 u34 34),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z508 u90 90),Z3858,Z7234,(R Z508 u90 90)⟩,⟨(R Z1259 u26 26),Z4917,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 Z2274 108),(R (R Z5577 u26 26) u90 90),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3086,Z6632,Z3086,Z3086⟩⟩,⟨⟨Z695,(R Z4180 u120 120),(R (R Z7528 u34 34) u88 88),Z695⟩,⟨Z1509,(R (R Z5108 u26 26) u90 90),Z1509,Z1509⟩,⟨(R Z2396 u102 102),Z5817,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3238 63),(R Z6781 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨Z165,Z3495,(R Z6948 u88 88),Z165⟩,⟨Z941,(R (R Z4610 u102 102) u120 120),Z941,Z941⟩,⟨Z1939,Z5296,Z1939,Z1939⟩,⟨Z2653,Z6112,Z2653,Z2653⟩⟩,⟨⟨Z372,Z3701,Z7125,Z372⟩,⟨Z1082,Z4791,Z1082,Z1082⟩,⟨Z2115,(R Z5469 u100 100),Z2115,Z2115⟩,⟨(R u113 Z2940 113),(R Z6391 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z555 79),Z3883,Z7269,(R u79 Z555 79)⟩,⟨Z1371,Z4950,Z1371,Z1371⟩,⟨Z2315,(R (R Z5756 u100 100) u102 102),Z2315,Z2315⟩,⟨(R u108 Z3114 108),Z6708,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z723,Z4296,Z7614,Z723⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5159 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2476 u44 44),(R Z5844 u120 120),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3264,(R Z6814 u68 68),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3327,(R Z6852 u68 68),(R u65 Z25 65)⟩,⟨(R u79 Z755 79),(R (R Z4376 u26 26) u90 90),Z7698,(R u79 Z755 79)⟩,⟨(R Z1763 u102 102),Z5201,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2528 113),(R Z5960 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z256,Z3559,(R Z6997 u34 34),Z256⟩,⟨Z978,(R Z4712 u120 120),Z978,Z978⟩,⟨Z2025,(R (R Z5338 u26 26) u90 90),Z2025,Z2025⟩,⟨(R u49 Z2719 49),(R Z6179 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3758,Z7162,(R u65 Z440 65)⟩,⟨Z1135,(R Z4835 u120 120),Z1135,Z1135⟩,⟨Z2170,(R (R (R Z5543 u26 26) u90 90) u100 100),Z2170,Z2170⟩,⟨Z2997,(R Z6536 u34 34),Z2997,Z2997⟩⟩,⟨⟨(R u15 Z621 15),Z4058,(R Z7354 u34 34),(R u15 Z621 15)⟩,⟨Z1429,(R (R Z5018 u100 100) u120 120),Z1429,Z1429⟩,⟨Z2354,(R Z5781 u100 100),Z2354,Z2354⟩,⟨Z3177,(R Z6739 u68 68),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3395,Z6894,(R u65 Z66 65)⟩,⟨(R u96 (R u79 Z792 79) 96),(R (R Z4414 u26 26) u90 90),(R Z7751 u34 34),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1817,(R (R (R Z5226 u26 26) u90 90) u102 102),Z1817,Z1817⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z6028 u68 68),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨Z294,Z3620,Z7046,Z294⟩,⟨Z1005,Z4752,Z1005,Z1005⟩,⟨Z2042,(R Z5388 u102 102),Z2042,Z2042⟩,⟨(R u118 (R Z2804 u102 102) 118),Z6252,(R u118 (R Z2804 u102 102) 118),(R u118 (R Z2804 u102 102) 118)⟩⟩,⟨⟨(R Z483 u26 26),Z3827,(R Z7203 u88 88),(R Z483 u26 26)⟩,⟨Z1186,Z4893,Z1186,Z1186⟩,⟨(R Z2212 u44 44),(R (R Z5559 u26 26) u90 90),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3049 127),Z6588,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z679,Z4132,(R Z7494 u88 88),Z679⟩,⟨Z1482,(R (R Z5074 u26 26) u90 90),Z1482,Z1482⟩,⟨Z2370,(R Z5803 u102 102),Z2370,Z2370⟩,⟨Z3215,(R Z6761 u68 68),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3455,(R Z6922 u34 34),(R u65 Z129 65)⟩,⟨(R Z889 u26 26),(R Z4568 u100 100),Z7816,(R Z889 u26 26)⟩,⟨Z1896,(R (R Z5274 u100 100) u120 120),Z1896,Z1896⟩,⟨(R u49 Z2610 49),Z6076,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3675,(R Z7091 u88 88),(R u79 Z335 79)⟩,⟨Z1057,(R Z4775 u102 102),Z1057,Z1057⟩,⟨(R (R Z2080 u102 102) u120 120),(R (R Z5419 u26 26) u90 90),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R Z2880 u54 54),Z6336,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨Z512,Z3866,Z7241,Z512⟩,⟨(R Z1283 u90 90),(R (R Z4923 u26 26) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u108 Z2281 108),(R (R Z5582 u26 26) u90 90),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3099,Z6657,Z3099,Z3099⟩⟩,⟨⟨Z707,Z4206,(R Z7540 u88 88),Z707⟩,⟨(R u96 Z1528 96),(R (R (R Z5112 u26 26) u90 90) u120 120),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R Z2400 u102 102),Z5824,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3247 63),(R Z6790 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3505,(R Z6955 u88 88),(R u1 Z201 1)⟩,⟨Z951,Z4632,Z951,Z951⟩,⟨Z1978,(R Z5310 u120 120),Z1978,Z1978⟩,⟨Z2665,Z6128,Z2665,Z2665⟩⟩,⟨⟨Z383,Z3716,(R Z7131 u34 34),Z383⟩,⟨Z1093,(R Z4796 u120 120),Z1093,Z1093⟩,⟨Z2125,(R (R Z5509 u26 26) u90 90),Z2125,Z2125⟩,⟨(R u113 Z2952 113),(R Z6412 u34 34),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z565,Z3976,Z7275,Z565⟩,⟨(R Z1388 u95 95),Z4962,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2329,(R Z5761 u100 100),Z2329,Z2329⟩,⟨Z3119,(R Z6716 u68 68),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4313 u26 26) u90 90),(R Z7643 u34 34),(R u15 Z730 15)⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),(R Z5163 u102 102),(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨(R u108 Z2491 108),Z5853,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u63 Z3269 63),(R Z6822 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 (R u96 Z3294 96) 127),(R Z6832 u68 68),(R u1 Z5 1)⟩,⟨(R u15 Z737 15),Z4324,Z7656,(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5179,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2504,(R Z5863 u120 120),Z2504,Z2504⟩⟩,⟨⟨(R u65 Z225 65),Z3524,Z6976,(R u65 Z225 65)⟩,⟨Z966,Z4656,Z966,Z966⟩,⟨Z2004,(R Z5318 u102 102),Z2004,Z2004⟩,⟨Z2682,Z6140,Z2682,Z2682⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z3724,Z7142,(R (R Z404 u68 68) u88 88)⟩,⟨(R u118 Z1109 118),(R (R Z4813 u26 26) u90 90),(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z2135,(R (R Z5516 u26 26) u90 90),Z2135,Z2135⟩,⟨Z2961,(R Z6456 u34 34),Z2961,Z2961⟩⟩,⟨⟨(R Z588 u44 44),Z4000,Z7287,(R Z588 u44 44)⟩,⟨Z1402,(R (R (R Z4969 u26 26) u90 90) u100 100),Z1402,Z1402⟩,⟨Z2342,(R Z5768 u100 100),Z2342,Z2342⟩,⟨(R u63 Z3140 63),(R Z6724 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3355,(R Z6865 u68 68),(R u65 Z30 65)⟩,⟨(R u15 Z762 15),(R (R Z4392 u26 26) u90 90),Z7729,(R u15 Z762 15)⟩,⟨Z1787,Z5206,Z1787,Z1787⟩,⟨(R u113 Z2533 113),(R (R Z5991 u34 34) u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z263,Z3578,Z7016,Z263⟩,⟨Z983,Z4735,Z983,Z983⟩,⟨Z2031,(R Z5374 u100 100),Z2031,Z2031⟩,⟨(R u113 Z2738 113),Z6203,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3763,Z7176,(R u65 Z450 65)⟩,⟨Z1167,(R (R Z4865 u100 100) u120 120),Z1167,Z1167⟩,⟨(R u108 Z2176 108),(R (R (R (R Z5548 u26 26) u90 90) u100 100) u120 120),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3012,(R Z6547 u34 34),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z647 79),(R Z4084 u100 100),Z7384,(R u79 Z647 79)⟩,⟨Z1447,Z5031,Z1447,Z1447⟩,⟨Z2359,(R Z5791 u102 102),Z2359,Z2359⟩,⟨(R Z3198 u54 54),(R Z6747 u68 68),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3417,Z6902,(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4432 u100 100),(R Z7765 u34 34),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1839 u34 34) u44 44),(R (R Z5231 u26 26) u90 90),(R (R Z1839 u34 34) u44 44),(R (R Z1839 u34 34) u44 44)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6039,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨(R Z299 u102 102),Z3651,Z7064,(R Z299 u102 102)⟩,⟨(R Z1020 u68 68),Z4762,(R Z1020 u68 68),(R Z1020 u68 68)⟩,⟨Z2047,(R Z5394 u120 120),Z2047,Z2047⟩,⟨(R u63 Z2814 63),Z6268,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z492,Z3832,(R Z7211 u88 88),Z492⟩,⟨Z1195,Z4900,Z1195,Z1195⟩,⟨(R u108 Z2223 108),(R (R (R Z5569 u26 26) u90 90) u120 120),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3061 127),Z6607,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z688,(R Z4152 u100 100),(R Z7515 u88 88),Z688⟩,⟨(R Z1494 u95 95),Z5087,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2380,(R Z5809 u102 102),Z2380,Z2380⟩,⟨(R u118 Z3221 118),(R Z6768 u68 68),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩⟩,⟨⟨⟨Z152,Z3464,Z6935,Z152⟩,⟨Z913,(R Z4592 u102 102),Z7837,Z913⟩,⟨(R Z1919 u102 102),(R Z5281 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2632 113),Z6091,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3684,Z7110,(R u79 Z346 79)⟩,⟨Z1072,Z4782,Z1072,Z1072⟩,⟨Z2104,(R (R (R Z5428 u26 26) u90 90) u120 120),Z2104,Z2104⟩,⟨Z2912,(R (R Z6364 u34 34) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z531 15),Z3876,(R Z7253 u34 34),(R u15 Z531 15)⟩,⟨Z1343,Z4935,Z1343,Z1343⟩,⟨(R u108 Z2291 108),(R (R Z5614 u100 100) u120 120),(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u108 Z3107 108),Z6671,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z716,Z4250,(R Z7553 u88 88),Z716⟩,⟨Z1536,(R Z5149 u100 100),Z1536,Z1536⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5830,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3253 127),(R (R (R Z6796 u34 34) u68 68) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3317,(R (R Z6839 u34 34) u68 68),(R u1 Z18 1)⟩,⟨(R u79 Z744 79),Z4348,Z7674,(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5193,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2514 49),(R Z5872 u120 120),(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3536,(R Z6982 u34 34),(R u65 Z233 65)⟩,⟨Z971,Z4676,Z971,Z971⟩,⟨Z2010,Z5325,Z2010,Z2010⟩,⟨(R (R Z2696 u100 100) u120 120),Z6155,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩⟩,⟨⟨(R u1 Z414 1),Z3739,Z7148,(R u1 Z414 1)⟩,⟨Z1119,(R (R Z4818 u26 26) u90 90),Z1119,Z1119⟩,⟨Z2146,(R (R Z5520 u26 26) u90 90),Z2146,Z2146⟩,⟨(R Z2987 u26 26),(R Z6496 u34 34),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u108 Z604 108),Z4022,(R Z7311 u88 88),(R u108 Z604 108)⟩,⟨(R (R Z1415 u26 26) u32 32),(R (R Z4975 u26 26) u90 90),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2347,(R Z5772 u100 100),Z2347,Z2347⟩,⟨(R u127 Z3154 127),(R Z6730 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨Z35,Z3373,(R Z6878 u68 68),Z35⟩,⟨(R u79 Z785 79),(R (R Z4404 u26 26) u90 90),(R Z7738 u34 34),(R u79 Z785 79)⟩,⟨Z1808,(R Z5212 u100 100),Z1808,Z1808⟩,⟨(R u113 Z2537 113),(R Z6007 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z272,Z3589,Z7024,Z272⟩,⟨Z987,(R Z4741 u100 100),Z987,Z987⟩,⟨Z2035,(R (R Z5379 u100 100) u120 120),Z2035,Z2035⟩,⟨(R u113 Z2745 113),Z6220,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z460,Z3773,Z7184,Z460⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z4873 u102 102) u120 120),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2180,(R (R (R Z5552 u26 26) u90 90) u102 102),Z2180,Z2180⟩,⟨(R Z3016 u90 90),(R Z6559 u34 34),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z658 79),Z4098,(R Z7405 u88 88),(R u79 Z658 79)⟩,⟨Z1470,Z5050,Z1470,Z1470⟩,⟨Z2363,(R Z5795 u102 102),Z2363,Z2363⟩,⟨(R Z3203 u54 54),(R Z6752 u68 68),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3433,(R Z6907 u34 34),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4456,Z7784,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1873,Z5241,Z1873,Z1873⟩,⟨(R u113 Z2577 113),Z6056,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3661,Z7081,(R u15 Z309 15)⟩,⟨Z1025,Z4767,Z1025,Z1025⟩,⟨Z2051,(R Z5405 u120 120),Z2051,Z2051⟩,⟨(R u127 Z2846 127),Z6292,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z503,Z3848,Z7227,Z503⟩,⟨(R Z1207 u32 32),(R (R Z4907 u26 26) u90 90),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u108 Z2269 108),(R (R (R Z5574 u26 26) u90 90) u120 120),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3071,Z6620,Z3071,Z3071⟩⟩,⟨⟨Z692,Z4169,(R (R Z7524 u34 34) u88 88),Z692⟩,⟨(R Z1499 u95 95),(R (R Z5102 u26 26) u90 90),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2390,(R (R Z5814 u102 102) u120 120),Z2390,Z2390⟩,⟨(R u63 Z3234 63),(R Z6776 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨Z161,Z3489,Z6940,Z161⟩,⟨Z922,(R Z4604 u102 102),Z922,Z922⟩,⟨Z1926,Z5288,Z1926,Z1926⟩,⟨(R u113 Z2636 113),Z6104,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z366,Z3696,Z7120,Z366⟩,⟨Z1077,Z4786,Z1077,Z1077⟩,⟨Z2109,(R (R Z5464 u100 100) u102 102),Z2109,Z2109⟩,⟨(R u49 Z2921 49),(R Z6375 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z545 79),Z3880,Z7265,(R u79 Z545 79)⟩,⟨Z1367,(R Z4943 u102 102),Z1367,Z1367⟩,⟨Z2295,(R (R Z5753 u100 100) u102 102),Z2295,Z2295⟩,⟨(R u108 Z3111 108),Z6699,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z720,Z4268,(R Z7565 u88 88),Z720⟩,⟨(R Z1551 u90 90),(R (R Z5154 u100 100) u120 120),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5836 u120 120),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3258 127),(R (R Z6803 u68 68) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3324,(R (R Z6845 u34 34) u68 68),(R u65 Z22 65)⟩,⟨(R u79 Z750 79),Z4364,(R Z7689 u34 34),(R u79 Z750 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5198 u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2525 113),Z5922,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨Z247,Z3551,(R Z6992 u34 34),Z247⟩,⟨Z975,Z4696,Z975,Z975⟩,⟨Z2019,(R (R Z5333 u26 26) u90 90),Z2019,Z2019⟩,⟨Z2700,Z6167,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z426 1),Z3747,Z7155,(R u1 Z426 1)⟩,⟨(R Z1123 u88 88),(R (R (R Z4823 u26 26) u90 90) u120 120),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u108 Z2165 108),(R (R (R Z5529 u26 26) u90 90) u120 120),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z2991 u26 26),Z6520,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z618,Z4036,Z7349,Z618⟩,⟨(R u96 Z1426 96),(R (R Z5012 u100 100) u102 102),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2351,(R Z5778 u100 100),Z2351,Z2351⟩,⟨(R u127 Z3165 127),(R Z6735 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3380,(R Z6887 u88 88),(R u1 Z40 1)⟩,⟨(R u79 Z789 79),(R (R (R Z4411 u26 26) u90 90) u120 120),(R Z7745 u34 34),(R u79 Z789 79)⟩,⟨(R Z1813 u100 100),(R (R Z5222 u26 26) u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2543 49),(R Z6016 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z285,Z3602,Z7035,Z285⟩,⟨Z991,(R Z4748 u120 120),Z991,Z991⟩,⟨Z2039,(R Z5385 u102 102),Z2039,Z2039⟩,⟨(R (R u118 Z2801 118) u120 120),Z6232,(R (R u118 Z2801 118) u120 120),(R (R u118 Z2801 118) u120 120)⟩⟩,⟨⟨(R Z480 u26 26),Z3800,Z7193,(R Z480 u26 26)⟩,⟨(R Z1181 u95 95),Z4884,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2189,(R (R (R (R Z5556 u26 26) u90 90) u102 102) u120 120),Z2189,Z2189⟩,⟨(R u63 Z3025 63),Z6572,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z671,(R Z4112 u120 120),(R Z7444 u34 34),Z671⟩,⟨Z1479,(R Z5063 u100 100),Z1479,Z1479⟩,⟨Z2367,(R (R Z5799 u102 102) u120 120),Z2367,Z2367⟩,⟨(R u118 Z3211 118),(R Z6757 u68 68),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3451,Z6913,(R u65 Z126 65)⟩,⟨(R Z886 u26 26),(R Z4560 u100 100),Z7804,(R Z886 u26 26)⟩,⟨Z1887,(R Z5269 u100 100),Z1887,Z1887⟩,⟨(R u49 Z2597 49),Z6068,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3668,(R Z7086 u88 88),(R u79 Z328 79)⟩,⟨Z1051,Z4771,Z1051,Z1051⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),Z5414,(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨(R u127 Z2852 127),(R Z6312 u34 34),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z509 u90 90),Z3860,Z7235,(R Z509 u90 90)⟩,⟨(R Z1260 u26 26),Z4920,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 Z2275 108),(R (R Z5579 u26 26) u90 90),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z3092 u44 44),Z6640,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z702,Z4190,(R (R Z7530 u34 34) u88 88),Z702⟩,⟨Z1510,(R (R Z5109 u26 26) u90 90),Z1510,Z1510⟩,⟨Z2397,Z5818,Z2397,Z2397⟩,⟨(R u63 Z3239 63),(R Z6782 u68 68),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨Z166,Z3496,(R (R Z6949 u34 34) u88 88),Z166⟩,⟨Z948,(R (R Z4612 u102 102) u120 120),Z948,Z948⟩,⟨(R Z1948 u54 54),Z5299,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2655,(R Z6115 u88 88),Z2655,Z2655⟩⟩,⟨⟨Z377,Z3703,Z7127,Z377⟩,⟨Z1087,Z4792,Z1087,Z1087⟩,⟨Z2116,(R (R Z5470 u100 100) u120 120),Z2116,Z2116⟩,⟨(R u113 Z2943 113),(R Z6392 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z556 79),Z3884,Z7271,(R u79 Z556 79)⟩,⟨Z1375,(R (R Z4952 u26 26) u90 90),Z1375,Z1375⟩,⟨Z2318,(R (R Z5757 u100 100) u102 102),Z2318,Z2318⟩,⟨Z3115,(R Z6713 u68 68),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z727 15),Z4298,Z7619,(R u15 Z727 15)⟩,⟨(R u96 Z1644 96),(R Z5160 u102 102),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2477 u44 44),(R Z5847 u120 120),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3265 63),(R Z6817 u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3328,(R Z6857 u68 68),(R u65 Z26 65)⟩,⟨(R (R u79 Z757 79) u95 95),(R (R (R Z4384 u26 26) u90 90) u100 100),Z7715,(R (R u79 Z757 79) u95 95)⟩,⟨Z1765,Z5202,Z1765,Z1765⟩,⟨(R u113 Z2529 113),(R Z5964 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z257,Z3561,(R Z6998 u34 34),Z257⟩,⟨Z979,Z4716,Z979,Z979⟩,⟨Z2027,(R (R Z5339 u26 26) u90 90),Z2027,Z2027⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6191,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u65 Z441 65),Z3759,Z7167,(R u65 Z441 65)⟩,⟨Z1141,(R (R Z4859 u100 100) u102 102),Z1141,Z1141⟩,⟨Z2171,(R (R (R Z5544 u26 26) u90 90) u100 100),Z2171,Z2171⟩,⟨Z3002,(R Z6539 u34 34),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z622 15),Z4060,(R Z7355 u34 34),(R u15 Z622 15)⟩,⟨(R u96 Z1437 96),(R Z5021 u102 102),(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨Z2355,(R (R Z5783 u100 100) u120 120),Z2355,Z2355⟩,⟨Z3183,(R Z6740 u68 68),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3397,Z6895,(R u65 Z67 65)⟩,⟨(R u79 Z793 79),(R (R Z4415 u26 26) u90 90),(R Z7753 u34 34),(R u79 Z793 79)⟩,⟨Z1824,(R (R Z5227 u26 26) u90 90),Z1824,Z1824⟩,⟨(R u113 Z2569 113),Z6031,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3642,Z7047,(R Z295 u102 102)⟩,⟨Z1011,(R (R Z4754 u26 26) u90 90),Z1011,Z1011⟩,⟨Z2043,(R Z5389 u102 102),Z2043,Z2043⟩,⟨(R (R u118 (R Z2805 u102 102) 118) u120 120),(R Z6255 u34 34),(R (R u118 (R Z2805 u102 102) 118) u120 120),(R (R u118 (R Z2805 u102 102) 118) u120 120)⟩⟩,⟨⟨(R Z484 u26 26),Z3828,(R Z7204 u88 88),(R Z484 u26 26)⟩,⟨Z1188,Z4894,Z1188,Z1188⟩,⟨(R Z2214 u44 44),(R (R Z5562 u26 26) u90 90),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3050 127),Z6592,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z682,(R (R Z4134 u26 26) u90 90),(R Z7501 u88 88),Z682⟩,⟨Z1483,(R Z5078 u100 100),Z1483,Z1483⟩,⟨Z2371,(R Z5805 u102 102),Z2371,Z2371⟩,⟨Z3216,(R Z6763 u68 68),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3456,Z6926,(R u65 Z130 65)⟩,⟨Z902,(R Z4572 u100 100),Z7819,Z902⟩,⟨Z1897,(R Z5275 u100 100),Z1897,Z1897⟩,⟨(R u113 Z2621 113),Z6079,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3677,(R Z7092 u88 88),(R u79 Z340 79)⟩,⟨Z1058,Z4776,Z1058,Z1058⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R (R Z5421 u26 26) u90 90) u100 100),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R Z2882 u54 54),Z6339,(R Z2882 u54 54),(R Z2882 u54 54)⟩⟩,⟨⟨(R u15 Z517 15),Z3868,Z7244,(R u15 Z517 15)⟩,⟨(R Z1285 u90 90),(R Z4927 u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u108 Z2284 108),(R (R Z5583 u26 26) u90 90),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u108 Z3100 108),Z6659,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z708,(R Z4218 u102 102),(R Z7546 u88 88),Z708⟩,⟨(R u96 Z1529 96),(R (R Z5113 u26 26) u90 90),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨Z2401,(R Z5825 u120 120),Z2401,Z2401⟩,⟨(R u127 Z3248 127),(R Z6792 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3506,(R Z6956 u88 88),(R u1 Z207 1)⟩,⟨Z960,Z4634,Z960,Z960⟩,⟨Z1990,(R Z5311 u120 120),Z1990,Z1990⟩,⟨Z2666,(R Z6131 u34 34),Z2666,Z2666⟩⟩,⟨⟨Z394,Z3718,(R Z7133 u34 34),Z394⟩,⟨(R Z1100 u54 54),Z4797,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2130,(R (R (R Z5511 u26 26) u90 90) u100 100),Z2130,Z2130⟩,⟨(R u113 Z2953 113),Z6416,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z567,Z3980,Z7277,Z567⟩,⟨(R Z1390 u95 95),(R Z4963 u120 120),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2330,(R Z5762 u100 100),Z2330,Z2330⟩,⟨(R u63 Z3125 63),(R (R Z6717 u68 68) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4314 u26 26) u90 90),(R Z7644 u34 34),(R u15 Z731 15)⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),(R Z5164 u102 102),(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨(R u108 Z2492 108),(R Z5854 u120 120),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 Z3270 63),(R Z6823 u68 68),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3296 127),(R Z6835 u68 68),(R u1 Z9 1)⟩,⟨(R u15 Z741 15),(R Z4332 u100 100),Z7667,(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5180 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2509 49),Z5864,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3525,Z6978,(R u65 Z226 65)⟩,⟨Z967,Z4658,Z967,Z967⟩,⟨Z2006,Z5321,Z2006,Z2006⟩,⟨Z2688,Z6144,Z2688,Z2688⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z3733,Z7144,(R (R Z405 u68 68) u88 88)⟩,⟨Z1110,(R (R Z4814 u26 26) u90 90),Z1110,Z1110⟩,⟨Z2136,(R (R Z5517 u26 26) u90 90),Z2136,Z2136⟩,⟨Z2965,Z6460,Z2965,Z2965⟩⟩,⟨⟨(R Z590 u44 44),(R Z4012 u100 100),Z7289,(R Z590 u44 44)⟩,⟨Z1403,(R (R (R Z4970 u26 26) u90 90) u102 102),Z1403,Z1403⟩,⟨Z2343,(R Z5769 u100 100),Z2343,Z2343⟩,⟨(R u127 Z3151 127),(R Z6725 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3357,(R Z6866 u68 68),(R u65 Z31 65)⟩,⟨(R u15 Z763 15),(R (R Z4394 u26 26) u90 90),Z7731,(R u15 Z763 15)⟩,⟨Z1788,Z5207,Z1788,Z1788⟩,⟨(R u113 Z2534 113),(R (R Z5992 u34 34) u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z267,Z3579,Z7018,Z267⟩,⟨Z984,Z4736,Z984,Z984⟩,⟨Z2032,(R Z5375 u100 100),Z2032,Z2032⟩,⟨(R u113 Z2739 113),Z6207,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3764,Z7177,(R u65 Z452 65)⟩,⟨Z1168,(R Z4868 u102 102),Z1168,Z1168⟩,⟨(R u108 Z2177 108),(R (R (R Z5549 u26 26) u90 90) u100 100),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3013 u90 90),(R Z6548 u34 34),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4086 u102 102),Z7392,(R u79 Z648 79)⟩,⟨Z1452,(R Z5044 u120 120),Z1452,Z1452⟩,⟨Z2360,(R Z5792 u102 102),Z2360,Z2360⟩,⟨(R Z3199 u54 54),(R Z6748 u68 68),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3418,(R Z6903 u88 88),(R Z87 u68 68)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4436 u102 102),(R Z7767 u34 34),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1843 u44 44),(R (R (R Z5232 u26 26) u90 90) u120 120),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6040,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩⟩,⟨⟨Z300,Z3652,Z7067,Z300⟩,⟨(R (R Z1021 u68 68) u88 88),Z4763,(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z2048,(R Z5400 u120 120),Z2048,Z2048⟩,⟨(R u63 Z2815 63),Z6272,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z496,Z3842,(R Z7212 u88 88),Z496⟩,⟨Z1198,(R Z4901 u120 120),Z1198,Z1198⟩,⟨(R u108 Z2224 108),(R (R Z5570 u26 26) u90 90),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3062 127),Z6608,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z689,(R Z4156 u102 102),(R Z7518 u88 88),Z689⟩,⟨(R Z1495 u95 95),(R (R Z5088 u26 26) u90 90),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2381,(R Z5810 u102 102),Z2381,Z2381⟩,⟨Z3222,(R (R Z6769 u34 34) u68 68),Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z158,Z3465,(R Z6936 u34 34),Z158⟩,⟨(R Z914 u90 90),(R Z4596 u102 102),Z7839,(R Z914 u90 90)⟩,⟨(R Z1920 u102 102),(R (R Z5282 u102 102) u120 120),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2633 113),Z6092,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z353,Z3686,Z7114,Z353⟩,⟨Z1074,Z4783,Z1074,Z1074⟩,⟨Z2105,(R (R Z5429 u26 26) u90 90),Z2105,Z2105⟩,⟨(R u49 Z2914 49),(R Z6367 u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z539 79),Z3877,(R Z7254 u34 34),(R u79 Z539 79)⟩,⟨Z1363,Z4937,Z1363,Z1363⟩,⟨(R u108 (R Z2292 u100 100) 108),Z5649,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨Z3108,Z6672,Z3108,Z3108⟩⟩,⟨⟨Z717,Z4252,(R Z7554 u88 88),Z717⟩,⟨(R u96 Z1540 96),(R Z5151 u100 100),(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5831,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3254 127),(R (R Z6799 u68 68) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3318,(R (R Z6840 u34 34) u68 68),(R u65 Z19 65)⟩,⟨(R u79 Z746 79),Z4352,Z7682,(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5194 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2515 49),Z5890,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3545,Z6986,(R u65 Z237 65)⟩,⟨Z972,Z4680,Z972,Z972⟩,⟨Z2013,(R (R Z5327 u26 26) u90 90),Z2013,Z2013⟩,⟨(R Z2697 u100 100),Z6156,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u1 Z415 1),Z3741,Z7151,(R u1 Z415 1)⟩,⟨(R u118 Z1120 118),(R (R Z4819 u26 26) u90 90),(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨Z2155,(R (R (R Z5522 u26 26) u90 90) u100 100),Z2155,Z2155⟩,⟨(R Z2988 u26 26),Z6500,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u108 Z607 108),Z4028,(R Z7313 u88 88),(R u108 Z607 108)⟩,⟨(R Z1418 u26 26),(R (R (R Z4976 u26 26) u90 90) u120 120),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2348,(R Z5774 u100 100),Z2348,Z2348⟩,⟨(R u127 Z3162 127),(R Z6731 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3375,(R Z6880 u68 68),(R u1 Z36 1)⟩,⟨(R u79 Z786 79),(R (R Z4408 u26 26) u90 90),(R Z7740 u34 34),(R u79 Z786 79)⟩,⟨Z1809,Z5218,Z1809,Z1809⟩,⟨(R u113 Z2538 113),(R Z6008 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z275,Z3591,Z7026,Z275⟩,⟨Z988,(R Z4742 u102 102),Z988,Z988⟩,⟨Z2036,(R Z5380 u100 100),Z2036,Z2036⟩,⟨(R u118 Z2788 118),Z6223,(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨Z463,Z3774,Z7185,Z463⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z4874 u102 102),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2181,(R (R (R Z5553 u26 26) u90 90) u102 102),Z2181,Z2181⟩,⟨(R Z3017 u90 90),(R Z6560 u34 34),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 Z659 79),Z4100,(R Z7408 u88 88),(R u79 Z659 79)⟩,⟨Z1471,Z5053,Z1471,Z1471⟩,⟨Z2364,(R Z5796 u102 102),Z2364,Z2364⟩,⟨(R u118 Z3208 118),(R Z6753 u68 68),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3434,Z6908,(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4476 u100 100),Z7793,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1875,Z5243,Z1875,Z1875⟩,⟨Z2594,(R Z6063 u34 34),Z2594,Z2594⟩⟩,⟨⟨(R u15 Z315 15),Z3663,(R Z7083 u88 88),(R u15 Z315 15)⟩,⟨Z1044,Z4768,Z1044,Z1044⟩,⟨Z2052,Z5408,Z2052,Z2052⟩,⟨(R u127 Z2847 127),(R Z6295 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z506 u90 90),Z3849,Z7231,(R Z506 u90 90)⟩,⟨(R Z1208 u32 32),(R Z4912 u102 102),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u108 Z2271 108),(R (R Z5575 u26 26) u90 90),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3073,Z6627,Z3073,Z3073⟩⟩,⟨⟨Z693,Z4172,(R (R Z7525 u34 34) u88 88),Z693⟩,⟨Z1500,(R (R (R Z5105 u26 26) u90 90) u100 100),Z1500,Z1500⟩,⟨Z2393,(R (R Z5815 u102 102) u120 120),Z2393,Z2393⟩,⟨(R u63 Z3235 63),(R (R Z6779 u68 68) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨Z162,Z3491,Z6943,Z162⟩,⟨Z927,(R Z4606 u102 102),Z927,Z927⟩,⟨Z1928,(R Z5289 u120 120),Z1928,Z1928⟩,⟨Z2645,Z6108,Z2645,Z2645⟩⟩,⟨⟨Z367,Z3697,Z7121,Z367⟩,⟨Z1078,(R Z4789 u100 100),Z1078,Z1078⟩,⟨Z2110,(R Z5465 u100 100),Z2110,Z2110⟩,⟨(R u49 Z2930 49),(R Z6387 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z550 79),Z3881,Z7266,(R u79 Z550 79)⟩,⟨Z1369,Z4948,Z1369,Z1369⟩,⟨Z2300,(R (R Z5754 u100 100) u102 102),Z2300,Z2300⟩,⟨Z3112,Z6700,Z3112,Z3112⟩⟩,⟨⟨Z721,(R Z4276 u100 100),(R Z7590 u34 34),Z721⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5157 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2454,(R Z5840 u120 120),Z2454,Z2454⟩,⟨(R u127 Z3260 127),(R (R Z6805 u68 68) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3325,(R (R Z6847 u34 34) u68 68),(R u65 Z23 65)⟩,⟨(R u79 Z751 79),(R (R Z4372 u26 26) u90 90),(R Z7690 u34 34),(R u79 Z751 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5199 u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2526 113),(R Z5955 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z251,Z3553,(R Z6993 u34 34),Z251⟩,⟨Z976,(R Z4700 u120 120),Z976,Z976⟩,⟨Z2022,(R (R Z5336 u26 26) u90 90),Z2022,Z2022⟩,⟨(R u49 Z2713 49),Z6172,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3749,Z7157,(R u65 Z434 65)⟩,⟨Z1129,(R (R Z4824 u26 26) u90 90),Z1129,Z1129⟩,⟨(R u108 Z2166 108),(R (R Z5530 u26 26) u90 90),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2992,Z6531,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z619 15),(R Z4038 u120 120),Z7350,(R u15 Z619 15)⟩,⟨(R u96 Z1427 96),(R Z5014 u100 100),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2352,(R Z5779 u100 100),Z2352,Z2352⟩,⟨(R u127 Z3166 127),(R Z6737 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3392,Z6889,(R u1 Z41 1)⟩,⟨(R u96 (R u79 Z790 79) 96),(R (R (R Z4412 u26 26) u90 90) u120 120),(R Z7748 u34 34),(R u96 (R u79 Z790 79) 96)⟩,⟨(R Z1814 u100 100),(R (R Z5223 u26 26) u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2545 49),(R Z6020 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z287,Z3604,Z7042,Z287⟩,⟨Z998,Z4749,Z998,Z998⟩,⟨Z2040,(R Z5386 u102 102),Z2040,Z2040⟩,⟨(R (R u118 (R Z2802 u102 102) 118) u120 120),Z6244,(R (R u118 (R Z2802 u102 102) 118) u120 120),(R (R u118 (R Z2802 u102 102) 118) u120 120)⟩⟩,⟨⟨Z481,Z3823,Z7195,Z481⟩,⟨Z1183,Z4890,Z1183,Z1183⟩,⟨Z2203,(R (R (R Z5557 u26 26) u90 90) u102 102),Z2203,Z2203⟩,⟨(R u63 Z3037 63),Z6576,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z676,Z4120,(R Z7446 u34 34),Z676⟩,⟨Z1480,(R Z5064 u102 102),Z1480,Z1480⟩,⟨Z2368,(R Z5801 u102 102),Z2368,Z2368⟩,⟨(R u118 Z3212 118),(R Z6758 u68 68),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3452,Z6914,(R u65 Z127 65)⟩,⟨Z887,(R Z4562 u100 100),Z7805,Z887⟩,⟨Z1893,(R Z5270 u100 100),Z1893,Z1893⟩,⟨(R u49 Z2598 49),Z6071,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3670,(R Z7088 u88 88),(R u79 Z331 79)⟩,⟨Z1052,Z4772,Z1052,Z1052⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5415 u120 120),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R Z2855 u120 120),Z6320,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R Z510 u90 90),Z3861,(R Z7238 u34 34),(R Z510 u90 90)⟩,⟨Z1280,Z4921,Z1280,Z1280⟩,⟨(R u108 Z2278 108),(R (R Z5580 u26 26) u90 90),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R Z3094 u44 44),Z6644,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z703,(R (R Z4198 u26 26) u90 90),(R Z7532 u88 88),Z703⟩,⟨Z1520,(R (R Z5110 u26 26) u90 90),Z1520,Z1520⟩,⟨(R Z2398 u102 102),Z5819,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3241 63),(R (R Z6783 u34 34) u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨Z167,Z3498,(R Z6952 u88 88),Z167⟩,⟨Z949,Z4624,Z949,Z949⟩,⟨(R (R Z1950 u34 34) u54 54),Z5303,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨Z2658,(R Z6116 u88 88),Z2658,Z2658⟩⟩,⟨⟨Z378,Z3704,(R Z7128 u34 34),Z378⟩,⟨Z1088,Z4793,Z1088,Z1088⟩,⟨Z2121,(R Z5471 u100 100),Z2121,Z2121⟩,⟨(R u113 Z2946 113),(R Z6399 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z557 79),Z3885,Z7272,(R u79 Z557 79)⟩,⟨Z1376,Z4953,Z1376,Z1376⟩,⟨Z2319,(R (R (R Z5758 u100 100) u102 102) u120 120),Z2319,Z2319⟩,⟨(R u108 Z3116 108),(R Z6714 u68 68),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z728 15),Z4300,Z7636,(R u15 Z728 15)⟩,⟨(R u96 Z1645 96),(R Z5161 u102 102),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2478,Z5849,Z2478,Z2478⟩,⟨(R u63 Z3266 63),(R Z6818 u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3335,(R Z6860 u68 68),(R u65 Z27 65)⟩,⟨Z758,(R (R (R Z4386 u26 26) u90 90) u102 102),Z7717,Z758⟩,⟨Z1770,Z5203,Z1770,Z1770⟩,⟨(R u113 Z2530 113),(R Z5968 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z260,Z3572,Z7009,Z260⟩,⟨Z980,Z4718,Z980,Z980⟩,⟨Z2028,(R Z5342 u100 100),Z2028,Z2028⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6195 u34 34),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u65 Z446 65),Z3760,Z7169,(R u65 Z446 65)⟩,⟨Z1153,(R Z4861 u100 100),Z1153,Z1153⟩,⟨(R u108 Z2173 108),(R (R (R Z5545 u26 26) u90 90) u100 100),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3003,(R Z6540 u34 34),Z3003,Z3003⟩⟩,⟨⟨(R u15 Z634 15),Z4064,(R Z7359 u34 34),(R u15 Z634 15)⟩,⟨(R u96 Z1438 96),(R Z5023 u102 102),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2356,(R Z5785 u100 100),Z2356,Z2356⟩,⟨Z3184,(R Z6741 u68 68),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3399,Z6897,(R u65 Z68 65)⟩,⟨(R u96 (R u79 Z794 79) 96),(R (R Z4416 u26 26) u90 90),(R Z7755 u34 34),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1825,(R (R Z5228 u26 26) u90 90),Z1825,Z1825⟩,⟨(R u113 Z2570 113),Z6032,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3644,Z7049,(R Z296 u102 102)⟩,⟨(R (R Z1017 u68 68) u88 88),(R Z4758 u100 100),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z2044,Z5391,Z2044,Z2044⟩,⟨Z2806,(R Z6256 u34 34),Z2806,Z2806⟩⟩,⟨⟨(R Z485 u26 26),Z3829,(R (R Z7205 u34 34) u88 88),(R Z485 u26 26)⟩,⟨Z1189,Z4896,Z1189,Z1189⟩,⟨(R u108 Z2217 108),(R (R (R Z5563 u26 26) u90 90) u120 120),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3051 127),Z6599,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z683,(R (R Z4136 u26 26) u90 90),(R (R Z7502 u34 34) u88 88),Z683⟩,⟨Z1490,(R Z5079 u102 102),Z1490,Z1490⟩,⟨Z2375,(R Z5806 u102 102),Z2375,Z2375⟩,⟨(R u118 Z3217 118),(R Z6764 u68 68),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3458,Z6928,(R Z139 u68 68)⟩,⟨Z903,(R Z4574 u100 100),Z7820,Z903⟩,⟨Z1911,(R Z5277 u102 102),Z1911,Z1911⟩,⟨(R u113 Z2622 113),Z6085,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3680,(R Z7094 u88 88),(R u79 Z341 79)⟩,⟨Z1063,Z4777,Z1063,Z1063⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z5422 u26 26) u90 90) u102 102),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨(R Z2883 u54 54),Z6347,(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨(R u15 Z518 15),Z3873,Z7245,(R u15 Z518 15)⟩,⟨(R Z1286 u90 90),(R Z4928 u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 Z2287 108),(R (R (R Z5584 u26 26) u90 90) u120 120),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3101,Z6660,Z3101,Z3101⟩⟩,⟨⟨Z713,Z4232,(R Z7548 u88 88),Z713⟩,⟨(R u96 Z1530 96),(R (R Z5114 u26 26) u90 90),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5826,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3249 127),(R (R Z6793 u68 68) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3510,Z6965,(R u1 Z212 1)⟩,⟨Z961,Z4636,Z961,Z961⟩,⟨Z1998,(R (R Z5313 u26 26) u90 90),Z1998,Z1998⟩,⟨Z2667,(R Z6132 u34 34),Z2667,Z2667⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3719,(R Z7134 u34 34),(R (R Z400 u68 68) u88 88)⟩,⟨(R Z1102 u54 54),(R (R Z4799 u26 26) u90 90),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2131,(R (R (R Z5512 u26 26) u90 90) u102 102),Z2131,Z2131⟩,⟨(R u113 Z2955 113),Z6428,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z576,Z3992,Z7279,Z576⟩,⟨(R Z1392 u95 95),Z4964,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2338,(R Z5763 u100 100),Z2338,Z2338⟩,⟨(R u63 Z3126 63),(R Z6719 u68 68),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4315 u26 26) u90 90),(R Z7645 u34 34),(R u15 Z732 15)⟩,⟨(R u96 (R Z1655 u95 95) 96),Z5167,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u108 Z2493 108),(R Z5857 u120 120),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u63 Z3272 63),(R Z6825 u68 68),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u127 (R u96 Z3297 96) 127),(R Z6836 u68 68),(R u1 Z12 1)⟩,⟨(R u79 Z742 79),(R Z4336 u102 102),Z7669,(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5183,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2510 49),(R Z5866 u120 120),(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3528,Z6979,(R u65 Z227 65)⟩,⟨Z969,Z4660,Z969,Z969⟩,⟨Z2007,Z5323,Z2007,Z2007⟩,⟨(R (R Z2694 u100 100) u120 120),Z6148,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩⟩,⟨⟨Z406,Z3735,Z7145,Z406⟩,⟨(R u118 Z1111 118),(R (R (R Z4816 u26 26) u90 90) u100 100),(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨Z2142,(R (R (R Z5518 u26 26) u90 90) u120 120),Z2142,Z2142⟩,⟨Z2977,Z6491,Z2977,Z2977⟩⟩,⟨⟨(R u108 Z595 108),(R Z4016 u102 102),Z7291,(R u108 Z595 108)⟩,⟨Z1404,(R (R Z4972 u26 26) u90 90),Z1404,Z1404⟩,⟨Z2344,(R Z5770 u100 100),Z2344,Z2344⟩,⟨(R u127 Z3152 127),(R Z6727 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3359,(R Z6870 u68 68),(R u65 Z32 65)⟩,⟨(R u15 Z765 15),(R (R Z4396 u26 26) u90 90),(R Z7734 u34 34),(R u15 Z765 15)⟩,⟨Z1789,(R (R Z5208 u26 26) u90 90),Z1789,Z1789⟩,⟨(R u113 Z2535 113),(R Z5996 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z268,Z3581,Z7021,Z268⟩,⟨Z985,(R (R Z4737 u26 26) u90 90),Z985,Z985⟩,⟨Z2033,(R Z5377 u100 100),Z2033,Z2033⟩,⟨(R u113 Z2743 113),Z6212,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z455,Z3765,Z7181,Z455⟩,⟨Z1171,(R Z4869 u102 102),Z1171,Z1171⟩,⟨(R u108 Z2178 108),(R (R (R Z5550 u26 26) u90 90) u100 100),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3014 u90 90),(R Z6555 u34 34),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4088 u102 102),(R Z7400 u88 88),(R u79 Z656 79)⟩,⟨Z1456,Z5047,Z1456,Z1456⟩,⟨Z2361,(R (R Z5793 u102 102) u120 120),Z2361,Z2361⟩,⟨Z3200,(R Z6749 u68 68),Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z88,Z3420,Z6905,Z88⟩,⟨(R u113 (R u65 Z847 65) 113),Z4440,Z7778,(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z1844 u34 34) u44 44),(R (R Z5233 u26 26) u90 90),(R (R Z1844 u34 34) u44 44),(R (R Z1844 u34 34) u44 44)⟩,⟨(R u113 Z2575 113),Z6043,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3654,Z7071,(R u15 Z302 15)⟩,⟨(R (R Z1022 u68 68) u88 88),Z4764,(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨Z2049,Z5401,Z2049,Z2049⟩,⟨(R u63 Z2820 63),Z6280,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z498,Z3843,(R Z7214 u88 88),Z498⟩,⟨Z1201,Z4904,Z1201,Z1201⟩,⟨(R u108 Z2225 108),(R (R Z5572 u26 26) u90 90),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3063 127),Z6616,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z690,Z4160,(R (R Z7522 u34 34) u88 88),Z690⟩,⟨(R Z1496 u95 95),(R Z5092 u100 100),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2384,(R (R Z5811 u102 102) u120 120),Z2384,Z2384⟩,⟨(R u118 Z3223 118),(R Z6772 u68 68),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩⟩,⟨⟨⟨Z159,Z3467,Z6937,Z159⟩,⟨(R Z915 u90 90),(R Z4600 u102 102),Z7841,(R Z915 u90 90)⟩,⟨(R Z1922 u102 102),(R Z5283 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2634 113),Z6099,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z359,Z3690,(R Z7118 u34 34),Z359⟩,⟨Z1075,Z4784,Z1075,Z1075⟩,⟨Z2107,(R (R Z5430 u26 26) u90 90),Z2107,Z2107⟩,⟨(R u49 Z2917 49),(R Z6371 u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z543 79),Z3878,Z7259,(R u79 Z543 79)⟩,⟨Z1364,(R (R Z4938 u26 26) u90 90),Z1364,Z1364⟩,⟨(R u108 (R Z2293 u100 100) 108),(R (R Z5669 u100 100) u120 120),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u108 Z3109 108),Z6691,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z718,(R (R Z4258 u26 26) u90 90),(R Z7561 u88 88),Z718⟩,⟨(R u96 Z1541 96),(R Z5152 u100 100),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5832 u120 120),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3255 127),(R (R Z6800 u68 68) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3320,(R (R Z6841 u34 34) u68 68),(R u65 Z20 65)⟩,⟨(R u79 Z747 79),Z4356,Z7684,(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5195,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2518 49),(R Z5914 u34 34),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3546,Z6989,(R u65 Z238 65)⟩,⟨Z973,(R Z4684 u120 120),Z973,Z973⟩,⟨Z2015,(R (R (R Z5330 u26 26) u90 90) u100 100),Z2015,Z2015⟩,⟨(R (R Z2698 u100 100) u120 120),Z6159,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩⟩,⟨⟨(R u1 Z421 1),Z3745,Z7152,(R u1 Z421 1)⟩,⟨(R u118 Z1121 118),(R (R Z4821 u26 26) u90 90),(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨(R u108 Z2163 108),(R (R (R Z5523 u26 26) u90 90) u102 102),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R Z2989 u26 26),Z6504,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u108 Z610 108),Z4032,(R Z7317 u88 88),(R u108 Z610 108)⟩,⟨(R (R Z1420 u26 26) u32 32),(R (R Z4977 u26 26) u90 90),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2349,(R Z5775 u100 100),Z2349,Z2349⟩,⟨(R u127 Z3163 127),(R Z6733 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3376,(R Z6882 u68 68),(R u1 Z37 1)⟩,⟨(R u96 (R u79 Z787 79) 96),(R (R (R Z4409 u26 26) u90 90) u120 120),(R Z7741 u34 34),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1810,(R Z5219 u120 120),Z1810,Z1810⟩,⟨(R u113 Z2540 113),(R Z6013 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z276,Z3595,Z7031,Z276⟩,⟨Z989,Z4743,Z989,Z989⟩,⟨Z2037,(R Z5382 u102 102),Z2037,Z2037⟩,⟨(R u118 Z2797 118),Z6224,(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨Z470,Z3793,Z7191,Z470⟩,⟨(R (R Z1179 u88 88) u95 95),Z4879,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2182,(R (R (R Z5554 u26 26) u90 90) u102 102),Z2182,Z2182⟩,⟨Z3018,(R Z6567 u34 34),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z660 79),Z4104,(R Z7434 u34 34),(R u79 Z660 79)⟩,⟨Z1473,Z5057,Z1473,Z1473⟩,⟨Z2365,(R Z5797 u102 102),Z2365,Z2365⟩,⟨Z3209,(R (R Z6754 u34 34) u68 68),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3436,Z6910,(R u1 Z101 1)⟩,⟨Z864,(R Z4480 u102 102),Z7795,Z864⟩,⟨Z1879,(R Z5249 u102 102),Z1879,Z1879⟩,⟨(R u49 Z2595 49),(R Z6064 u34 34),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3665,(R Z7084 u88 88),(R u15 Z318 15)⟩,⟨Z1046,Z4769,Z1046,Z1046⟩,⟨Z2055,Z5411,Z2055,Z2055⟩,⟨(R u127 Z2849 127),Z6308,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z507,Z3854,Z7232,Z507⟩,⟨Z1235,Z4916,Z1235,Z1235⟩,⟨(R u108 Z2272 108),(R (R Z5576 u26 26) u90 90),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3082,Z6631,Z3082,Z3082⟩⟩,⟨⟨Z694,Z4176,(R (R Z7527 u34 34) u88 88),Z694⟩,⟨Z1508,(R (R (R Z5106 u26 26) u90 90) u102 102),Z1508,Z1508⟩,⟨(R Z2395 u102 102),(R Z5816 u102 102),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3237 63),(R Z6780 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z164,Z3493,(R Z6947 u88 88),Z164⟩,⟨Z940,(R Z4608 u102 102),Z940,Z940⟩,⟨Z1933,(R Z5295 u120 120),Z1933,Z1933⟩,⟨Z2647,Z6111,Z2647,Z2647⟩⟩,⟨⟨Z369,Z3699,Z7124,Z369⟩,⟨Z1079,(R Z4790 u102 102),Z1079,Z1079⟩,⟨Z2113,(R Z5468 u100 100),Z2113,Z2113⟩,⟨(R u49 Z2932 49),(R Z6388 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z551 79),Z3882,Z7268,(R u79 Z551 79)⟩,⟨Z1370,(R Z4949 u120 120),Z1370,Z1370⟩,⟨Z2301,(R (R Z5755 u100 100) u102 102),Z2301,Z2301⟩,⟨(R u108 Z3113 108),Z6707,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z722,Z4292,(R Z7593 u34 34),Z722⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5158 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2475 u44 44),Z5843,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R Z6808 u34 34) u68 68),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3326,(R Z6848 u68 68),(R u65 Z24 65)⟩,⟨(R u79 Z753 79),(R (R Z4374 u26 26) u90 90),(R Z7694 u34 34),(R u79 Z753 79)⟩,⟨(R Z1762 u100 100),Z5200,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2527 113),(R Z5956 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨Z255,Z3557,(R Z6994 u34 34),Z255⟩,⟨Z977,(R Z4710 u120 120),Z977,Z977⟩,⟨Z2024,(R (R (R Z5337 u26 26) u90 90) u120 120),Z2024,Z2024⟩,⟨(R u49 Z2717 49),Z6175,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3756,Z7159,(R u65 Z437 65)⟩,⟨Z1130,(R (R Z4825 u26 26) u90 90),Z1130,Z1130⟩,⟨Z2167,(R (R (R (R Z5542 u26 26) u90 90) u100 100) u102 102),Z2167,Z2167⟩,⟨Z2994,(R Z6535 u34 34),Z2994,Z2994⟩⟩,⟨⟨(R u15 Z620 15),Z4052,(R Z7353 u34 34),(R u15 Z620 15)⟩,⟨Z1428,(R Z5015 u100 100),Z1428,Z1428⟩,⟨Z2353,(R (R Z5780 u100 100) u120 120),Z2353,Z2353⟩,⟨Z3175,(R (R Z6738 u34 34) u68 68),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3394,Z6890,(R u1 Z43 1)⟩,⟨(R u79 Z791 79),(R (R Z4413 u26 26) u90 90),(R Z7750 u34 34),(R u79 Z791 79)⟩,⟨(R Z1815 u100 100),(R (R (R Z5225 u26 26) u90 90) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2550 49),(R Z6027 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z290,Z3613,Z7045,Z290⟩,⟨Z1000,Z4751,Z1000,Z1000⟩,⟨Z2041,(R (R Z5387 u102 102) u120 120),Z2041,Z2041⟩,⟨(R (R u118 (R Z2803 u102 102) 118) u120 120),Z6248,(R (R u118 (R Z2803 u102 102) 118) u120 120),(R (R u118 (R Z2803 u102 102) 118) u120 120)⟩⟩,⟨⟨(R Z482 u26 26),Z3826,Z7199,(R Z482 u26 26)⟩,⟨Z1185,Z4892,Z1185,Z1185⟩,⟨(R Z2211 u44 44),(R (R (R Z5558 u26 26) u90 90) u102 102),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3045 127),Z6580,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z677,Z4122,(R Z7450 u34 34),Z677⟩,⟨Z1481,Z5069,Z1481,Z1481⟩,⟨Z2369,(R Z5802 u102 102),Z2369,Z2369⟩,⟨(R u118 Z3214 118),(R Z6760 u68 68),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3454,Z6916,(R u65 Z128 65)⟩,⟨(R Z888 u26 26),(R Z4564 u100 100),Z7812,(R Z888 u26 26)⟩,⟨Z1894,(R Z5273 u100 100),Z1894,Z1894⟩,⟨(R u49 Z2607 49),Z6072,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3672,(R Z7089 u88 88),(R u79 Z334 79)⟩,⟨Z1053,(R Z4774 u100 100),Z1053,Z1053⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R Z5418 u26 26) u90 90),(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨Z2878,Z6328,Z2878,Z2878⟩⟩,⟨⟨(R Z511 u90 90),Z3863,Z7240,(R Z511 u90 90)⟩,⟨(R Z1282 u90 90),Z4922,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 Z2280 108),(R (R (R Z5581 u26 26) u90 90) u120 120),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R Z3096 u44 44),Z6651,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z705,(R (R Z4200 u26 26) u90 90),(R Z7539 u88 88),Z705⟩,⟨(R (R Z1526 u26 26) u32 32),(R (R Z5111 u26 26) u90 90),(R (R Z1526 u26 26) u32 32),(R (R Z1526 u26 26) u32 32)⟩,⟨(R Z2399 u102 102),Z5823,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3242 63),(R Z6789 u68 68),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3501,(R Z6953 u88 88),(R u1 Z200 1)⟩,⟨Z950,Z4628,Z950,Z950⟩,⟨Z1977,(R Z5307 u120 120),Z1977,Z1977⟩,⟨Z2664,Z6124,Z2664,Z2664⟩⟩,⟨⟨Z379,Z3706,(R Z7130 u34 34),Z379⟩,⟨Z1090,Z4795,Z1090,Z1090⟩,⟨Z2122,(R Z5476 u102 102),Z2122,Z2122⟩,⟨(R u113 Z2947 113),(R Z6411 u34 34),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z562,Z3886,Z7274,Z562⟩,⟨Z1381,(R Z4956 u100 100),Z1381,Z1381⟩,⟨Z2326,(R (R Z5759 u100 100) u102 102),Z2326,Z2326⟩,⟨(R u108 Z3117 108),(R Z6715 u68 68),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u15 Z729 15),(R Z4302 u120 120),Z7640,(R u15 Z729 15)⟩,⟨(R u96 Z1648 96),(R (R Z5162 u102 102) u120 120),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2479 u44 44),(R Z5850 u120 120),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3267 63),(R (R Z6819 u34 34) u68 68),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3351,(R Z6862 u68 68),(R u65 Z28 65)⟩,⟨(R u15 Z759 15),(R (R (R Z4387 u26 26) u90 90) u102 102),Z7719,(R u15 Z759 15)⟩,⟨Z1785,Z5204,Z1785,Z1785⟩,⟨(R u113 Z2531 113),(R (R Z5975 u68 68) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z261,Z3574,Z7010,Z261⟩,⟨Z981,(R Z4724 u120 120),Z981,Z981⟩,⟨Z2029,Z5345,Z2029,Z2029⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6196 u34 34),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u65 Z447 65),Z3761,Z7171,(R u65 Z447 65)⟩,⟨Z1154,(R Z4862 u100 100),Z1154,Z1154⟩,⟨(R u108 Z2174 108),(R (R (R Z5546 u26 26) u90 90) u100 100),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3005,(R Z6543 u34 34),Z3005,Z3005⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4068 u26 26) u90 90),Z7379,(R u79 Z645 79)⟩,⟨(R u96 Z1439 96),(R Z5024 u102 102),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2357,(R Z5789 u102 102),Z2357,Z2357⟩,⟨Z3189,(R Z6744 u68 68),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3412,Z6898,(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4418 u26 26) u90 90),(R Z7758 u34 34),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1828,(R (R Z5229 u26 26) u90 90),Z1828,Z1828⟩,⟨(R u113 Z2571 113),Z6035,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R Z297 u102 102),Z3645,Z7050,(R Z297 u102 102)⟩,⟨(R Z1018 u88 88),(R Z4759 u102 102),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2045,Z5392,Z2045,Z2045⟩,⟨(R u63 Z2808 63),Z6260,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z486,Z3830,(R Z7208 u88 88),Z486⟩,⟨Z1192,Z4897,Z1192,Z1192⟩,⟨(R u108 Z2218 108),(R (R Z5564 u26 26) u90 90),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3056 127),Z6600,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z684,Z4140,(R Z7505 u88 88),Z684⟩,⟨Z1491,Z5083,Z1491,Z1491⟩,⟨Z2377,(R Z5807 u102 102),Z2377,Z2377⟩,⟨(R u118 Z3218 118),(R (R Z6765 u68 68) u88 88),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩⟩,⟨⟨⟨Z146,Z3460,Z6929,Z146⟩,⟨(R Z911 u90 90),(R Z4576 u100 100),Z7827,(R Z911 u90 90)⟩,⟨Z1912,(R Z5278 u102 102),Z1912,Z1912⟩,⟨(R u113 Z2623 113),Z6087,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3682,Z7103,(R u79 Z343 79)⟩,⟨Z1070,Z4780,Z1070,Z1070⟩,⟨Z2083,(R (R Z5424 u26 26) u90 90),Z2083,Z2083⟩,⟨Z2884,(R Z6356 u88 88),Z2884,Z2884⟩⟩,⟨⟨(R u15 Z519 15),Z3874,(R Z7248 u34 34),(R u15 Z519 15)⟩,⟨Z1287,Z4930,Z1287,Z1287⟩,⟨(R u108 (R Z2289 u100 100) 108),(R (R (R Z5585 u26 26) u90 90) u120 120),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u108 Z3105 108),Z6663,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z714,Z4238,(R Z7549 u88 88),Z714⟩,⟨Z1534,(R Z5129 u102 102),Z1534,Z1534⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5827,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),(R (R Z6794 u68 68) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3517,(R Z6972 u34 34),(R u1 Z213 1)⟩,⟨Z964,(R Z4638 u120 120),Z964,Z964⟩,⟨Z2001,Z5314,Z2001,Z2001⟩,⟨Z2670,Z6136,Z2670,Z2670⟩⟩,⟨⟨(R Z401 u68 68),Z3721,(R Z7136 u34 34),(R Z401 u68 68)⟩,⟨Z1107,Z4800,Z1107,Z1107⟩,⟨Z2133,(R (R Z5514 u26 26) u90 90),Z2133,Z2133⟩,⟨(R u113 Z2956 113),Z6436,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z579,(R (R Z3994 u26 26) u90 90),Z7280,Z579⟩,⟨(R Z1393 u95 95),(R (R Z4966 u26 26) u90 90),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2339,(R Z5764 u100 100),Z2339,Z2339⟩,⟨(R u63 Z3127 63),(R Z6720 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4316 u26 26) u90 90),(R Z7648 u34 34),(R u15 Z734 15)⟩,⟨(R u96 (R (R Z1656 u88 88) u95 95) 96),Z5174,(R u96 (R (R Z1656 u88 88) u95 95) 96),(R u96 (R (R Z1656 u88 88) u95 95) 96)⟩,⟨(R u108 Z2497 108),(R Z5860 u120 120),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u127 Z3291 127),(R Z6826 u68 68),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31348 ok31348)
