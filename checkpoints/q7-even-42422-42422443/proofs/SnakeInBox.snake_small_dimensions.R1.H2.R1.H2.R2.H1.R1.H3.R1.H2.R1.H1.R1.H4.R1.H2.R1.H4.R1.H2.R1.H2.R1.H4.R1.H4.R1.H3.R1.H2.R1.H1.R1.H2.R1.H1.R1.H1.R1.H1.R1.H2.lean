import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s34754 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326245) (lf 8707854102468317904964) (lf 57349)) (node (lf 188431) (lf 9664593936) (lf 188431) (lf 188431)) (node (lf 128106595131529) (lf 136352327729216) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925227) (lf 120955406614536) (lf 1925227) (lf 1925227))) (node (node (lf 13745036271621) (lf 3162451) (lf 13745036271621) (lf 13745036271621)) (node (lf 1333122667058085896) (lf 963875879145439256) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 8043744303020015894674) (lf 8265006136212335362102) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846315699) (lf 103364025614356) (lf 16846315699) (lf 16846315699))) (node (node (lf 3154239495) (lf 3473791) (lf 3154239495) (lf 3154239495)) (node (lf 1499191) (lf 9298023790048298139676) (lf 1499191) (lf 1499191)) (node (lf 53332555817037) (lf 8043735289215570313288) (lf 53332555817037) (lf 53332555817037)) (node (lf 8389615707) (lf 8707773020082839044132) (lf 8389615707) (lf 8389615707))) (node (node (lf 12282159239) (lf 837769597188259894) (lf 12282159239) (lf 12282159239)) (node (lf 175926223011872) (lf 900812291967615016) (lf 175926223011872) (lf 175926223011872)) (node (lf 7315726437) (lf 81372987424776) (lf 7315726437) (lf 7315726437)) (node (lf 8658034785) (lf 1622086) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1204363) (lf 3277107) (lf 134153975529546) (lf 1204363)) (node (lf 6509830169) (lf 1134986279256686608) (lf 6509830169) (lf 6509830169)) (node (lf 8634058124478159274122) (lf 917580) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1941613) (lf 90169349013516) (lf 1941613) (lf 1941613))) (node (node (lf 756683911430455428) (lf 3375457) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 129205167055019) (lf 92369446043676) (lf 129205167055019) (lf 129205167055019)) (node (lf 134705007206611) (lf 954865381221695546) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104664576213) (lf 107762072190996) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1224996691971784712) (lf 105557613084696) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1499305) (lf 9150593952646429409308) (lf 1499305) (lf 1499305)) (node (lf 68725718556701) (lf 1135024762163740748) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926889558077) (lf 1359910) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 85232590957988797898440714) (lf 1116998271643877440) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 46734412161093) (lf 8265096200508301541416) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 7231889363602151653384) (lf 15906676901) (lf 15906676901)) (node (lf 3227907) (lf 129757136912476) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 4630814725) (lf 4630814725)) (node (lf 1368227) (lf 1134992876326060056) (lf 1368227) (lf 1368227)) (node (lf 1504262753983479822) (lf 14630649946) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 138554371817700) (lf 120955675049996) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 13624270987) (lf 3342701) (lf 13624270987) (lf 13624270987)) (node (lf 130853629149350) (lf 105563585773596) (lf 130853629149350) (lf 130853629149350)) (node (lf 1540295949585891350) (lf 9298059838636526469184) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 7986896983) (lf 8707854076080038838292) (lf 7986896983) (lf 7986896983))) (node (node (lf 14161191059) (lf 11275624488) (lf 14161191059) (lf 14161191059)) (node (lf 67623924883483) (lf 136350717116456) (lf 67623924883483) (lf 67623924883483)) (node (lf 1135030266232471708) (lf 9298276022413756923988) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 141304224653533) (lf 134151828045866) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 33537050976269) (lf 117658683834454) (lf 33537050976269) (lf 33537050976269)) (node (lf 47834058006599) (lf 109962840309806) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911047) (lf 6936777487219280986120) (lf 16040911047) (lf 16040911047)) (node (lf 3326221) (lf 127555295051826) (lf 3326221) (lf 3326221)))) (node (node (node (lf 79187223900077411688054791) (lf 3260743) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 88859811084653856798556166) (lf 14362001432) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728595) (lf 9298059828740921819182) (lf 1728595) (lf 1728595)) (node (lf 13577380161132323242088) (lf 111060070252556) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9887797112474035109892) (lf 3424633) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1466533) (lf 6863008536317934354460) (lf 1466533) (lf 1466533)) (node (lf 12765696388745191374874) (lf 9298140903429819285568) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 13872528070710259515496) (lf 134151425392676) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10537312403) (lf 13825761358) (lf 10537312403) (lf 10537312403)) (node (lf 68723839311931) (lf 9297996775047603634216) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925349) (lf 7305541231908302716936) (lf 1925349) (lf 1925349)) (node (lf 1007727) (lf 107764756545596) (lf 1007727) (lf 1007727))) (node (node (lf 121506840682637) (lf 7084252365015470014480) (lf 121506840682637) (lf 121506840682637)) (node (lf 8486466157489704943750) (lf 109963645616186) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500509225) (lf 7748515291257270468616) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375389) (lf 134153036005436) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 155655) (lf 3326247) (lf 9003074065242245660740) (lf 155655)) (node (lf 1319055) (lf 783705507516235792) (lf 1319055) (lf 1319055)) (node (lf 50033081294923) (lf 116561655005256) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315742763) (lf 8560280116893024223240) (lf 7315742763) (lf 7315742763))) (node (node (lf 40133852274697) (lf 3293523) (lf 40133852274697) (lf 40133852274697)) (node (lf 128104447402149) (lf 1116998268757737496) (lf 128104447402149) (lf 128104447402149)) (node (lf 1744981) (lf 927841584031563830) (lf 1744981) (lf 1744981)) (node (lf 68727597867123) (lf 115458653700116) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9731956871) (lf 10939924496) (lf 9731956871) (lf 9731956871)) (node (lf 1396146124410372118) (lf 963856087936237596) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 51133398294557) (lf 9298113886230101524552) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980599019) (lf 134151425392676) (lf 16980599019) (lf 16980599019))) (node (node (lf 13745439023113) (lf 1008906383028650038) (lf 13745439023113) (lf 13745439023113)) (node (lf 175930450911264) (lf 954855485617045544) (lf 175930450911264) (lf 175930450911264)) (node (lf 7852630117) (lf 6272631650169745866760) (lf 7852630117) (lf 7852630117)) (node (lf 8657838145) (lf 120959835799626) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1597587) (lf 3424567) (lf 127557442535506) (lf 1597587)) (node (lf 10805813393) (lf 9298275985030361579536) (lf 10805813393) (lf 10805813393)) (node (lf 59929625469003) (lf 123159127523406) (lf 59929625469003) (lf 59929625469003)) (node (lf 68727060930661) (lf 8560027917512914272268) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 900812294115631236) (lf 3490145) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1053937981793255562) (lf 7379454319987958022172) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 134705007206597) (lf 1135009369000869946) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104933028053) (lf 108861583835156) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 9731940489) (lf 123156241842200) (lf 9731940489) (lf 9731940489)) (node (lf 16711606441) (lf 9298275991627431346204) (lf 16711606441) (lf 16711606441)) (node (lf 123709890977949) (lf 1117015860944044108) (lf 123709890977949) (lf 123709890977949)) (node (lf 68726792364093) (lf 134151559610406) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698127515) (lf 117660831105100) (lf 14698127515) (lf 14698127515)) (node (lf 97926681115941660810297348) (lf 8043744278822639026216) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074085041038983332) (lf 8707628889501600137224) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3326211) (lf 134156257230956) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221568645) (lf 3473729) (lf 13221568645) (lf 13221568645)) (node (lf 1315073083908046852) (lf 92364077334552) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 13893197967) (lf 136354475212896) (lf 13893197967) (lf 13893197967)) (node (lf 7584211047) (lf 7231925394598193938444) (lf 7584211047) (lf 7584211047))) (node (node (lf 7453250302387237781643) (lf 3441009) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466419) (lf 116558702215196) (lf 1466419) (lf 1466419)) (node (lf 135804116164759) (lf 1008911876090331200) (lf 135804116164759) (lf 135804116164759)) (node (lf 16712130803) (lf 6936723459416915230756) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161240211) (lf 864783498371137576) (lf 14161240211) (lf 14161240211)) (node (lf 138001394393267) (lf 7822203205952626606120) (lf 138001394393267) (lf 138001394393267)) (node (lf 1585337444088905760) (lf 9298167939321234718810) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 139104664527037) (lf 8707746001783609655338) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 85837127537679366701088780) (lf 1117015863829921888) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 98531217785703672605851654) (lf 11677859886) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15503777959) (lf 8117369107938839773192) (lf 15503777959) (lf 15503777959)) (node (lf 3490065) (lf 107764756545596) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355786375) (lf 3424585) (lf 13355786375) (lf 13355786375)) (node (lf 127005338443943) (lf 16643981336) (lf 127005338443943) (lf 127005338443943)) (node (lf 63228026183699) (lf 95665028431918) (lf 63228026183699) (lf 63228026183699)) (node (lf 1657395039200706664) (lf 115458116829196) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 702640716170477700) (lf 3539321) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16443220147) (lf 7084387479601361141788) (lf 16443220147) (lf 16443220147)) (node (lf 121510733439131) (lf 1116998268758130752) (lf 121510733439131) (lf 121510733439131)) (node (lf 1693423836756623464) (lf 103365099356196) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 117108525670533) (lf 14631067738) (lf 117108525670533) (lf 117108525670533)) (node (lf 1423205656265465884) (lf 7822284270745919422504) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1925351) (lf 8117197971152999383048) (lf 1925351) (lf 1925351)) (node (lf 2105591) (lf 127555966140476) (lf 2105591) (lf 2105591))) (node (node (lf 121508719730829) (lf 7822176171160722800656) (lf 121508719730829) (lf 121508719730829)) (node (lf 57729259986953) (lf 123157785346106) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915945) (lf 9002893888271801679880) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522845) (lf 108864805060676) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138821) (lf 3244331) (lf 127556637229126) (lf 1138821)) (node (lf 87971266216078) (lf 7822284257551779889168) (lf 87971266216078) (lf 87971266216078)) (node (lf 99740291233316286277107722) (lf 13422690376) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15906726091) (lf 6051198665889813790732) (lf 15906726091) (lf 15906726091))) (node (node (lf 79791760605869319544422404) (lf 3473751) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15637749925) (lf 123151745384472) (lf 15637749925) (lf 15637749925)) (node (lf 64327135158341) (lf 1135007169977614390) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867093) (lf 129752305074196) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13892706443) (lf 954852740864573456) (lf 13892706443) (lf 13892706443)) (node (lf 12282388631) (lf 1116978477548535836) (lf 12282388631) (lf 12282388631)) (node (lf 53332555767885) (lf 954876376337989708) (lf 53332555767885) (lf 53332555767885)) (node (lf 16846315707) (lf 9003074047650059616292) (lf 16846315707) (lf 16846315707))) (node (node (lf 1261021641035644936) (lf 107214866579514) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 581699) (lf 92366493548584) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 7305649318299359805448) (lf 7852564517) (lf 7852564517)) (node (lf 17249018081) (lf 120960372670546) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1409359877) (lf 3359035) (lf 127558113624156) (lf 1409359877)) (node (lf 15100813457) (lf 837755296490422296) (lf 15100813457) (lf 15100813457)) (node (lf 51132458639373) (lf 123159530176596) (lf 51132458639373) (lf 51132458639373)) (node (lf 13429734148749317144652) (lf 93467883945996) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 5033271307) (lf 3260771) (lf 5033271307) (lf 5033271307)) (node (lf 25841409253391) (lf 8043537106642709839900) (lf 25841409253391) (lf 25841409253391)) (node (lf 1098999269653364932) (lf 9150566947541339553850) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16980549861) (lf 9002920916466635718676) (lf 16980549861) (lf 16980549861))) (node (node (lf 1204243) (lf 10469269532) (lf 1204243) (lf 1204243)) (node (lf 16711688361) (lf 105564391079976) (lf 16711688361) (lf 16711688361)) (node (lf 139103322218709) (lf 1135043453861691468) (lf 139103322218709) (lf 139103322218709)) (node (lf 139105067245789) (lf 129753513033766) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698111115) (lf 136352529055820) (lf 14698111115) (lf 14698111115)) (node (lf 125907571875973) (lf 1008898683024703528) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274535) (lf 108860778528776) (lf 7047274535) (lf 7047274535)) (node (lf 3178761) (lf 8117459203021131530290) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074183301) (lf 3178821) (lf 11074183301) (lf 11074183301)) (node (lf 1315106069256880132) (lf 1134999473395925016) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 15101190345) (lf 138555109113976) (lf 15101190345) (lf 15101190345)) (node (lf 7449731119) (lf 103363488743436) (lf 7449731119) (lf 7449731119))) (node (node (lf 42333143932939) (lf 3539313) (lf 42333143932939) (lf 42333143932939)) (node (lf 12550856883) (lf 10469900316) (lf 12550856883) (lf 12550856883)) (node (lf 135254360342678) (lf 7822347334334842257472) (lf 135254360342678) (lf 135254360342678)) (node (lf 16577880279) (lf 103365099356196) (lf 16577880279) (lf 16577880279))) (node (node (lf 15944596496403) (lf 12215148598) (lf 15944596496403) (lf 15944596496403)) (node (lf 138001260109995) (lf 7600878305864728363048) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101304993) (lf 9298276029010826690656) (lf 15101304993) (lf 15101304993)) (node (lf 9445872513900345131196) (lf 8707908131370195288106) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 85837127663781805736230924) (lf 9663873040) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 127008023060679) (lf 109963377180726) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454243913) (lf 7453331357280361742344) (lf 62129454243913) (lf 62129454243913)) (node (lf 3293461) (lf 8707755018878469062716) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355901063) (lf 3244363) (lf 13355901063) (lf 13355901063)) (node (lf 8486285992611741450374) (lf 95665028186136) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 120410953392339) (lf 9150539919346505515054) (lf 120410953392339) (lf 120410953392339)) (node (lf 7986896947) (lf 134149814779916) (lf 7986896947) (lf 7986896947))) (node (node (lf 85771370446980) (lf 3391869) (lf 85771370446980) (lf 85771370446980)) (node (lf 2007229) (lf 864776895462899740) (lf 2007229) (lf 2007229)) (node (lf 138003407855771) (lf 954873077803089992) (lf 138003407855771) (lf 138003407855771)) (node (lf 16712130793) (lf 107763145932836) (lf 16712130793) (lf 16712130793))) (node (node (lf 1237015) (lf 917571) (lf 1237015) (lf 1237015)) (node (lf 16980091067) (lf 864783494948585512) (lf 16980091067) (lf 16980091067)) (node (lf 1990891) (lf 6272559592575707807752) (lf 1990891) (lf 1990891)) (node (lf 2023663) (lf 111063828348996) (lf 2023663) (lf 2023663))) (node (node (lf 8117414157133615939724) (lf 102264245534736) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1477237857281671176) (lf 109964048269376) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 128108474212521) (lf 8560181037701221892104) (lf 128108474212521) (lf 128108474212521)) (node (lf 3473695) (lf 115461874925636) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138823) (lf 3359023) (lf 115462277578826) (lf 1138823)) (node (lf 4362346525) (lf 7822320286348798918672) (lf 4362346525) (lf 4362346525)) (node (lf 1053962173398212802) (lf 14227767372) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846250187) (lf 7453151215494289850380) (lf 16846250187) (lf 16846250187))) (node (node (lf 92918464454789) (lf 3391835) (lf 92918464454789) (lf 92918464454789)) (node (lf 1400875) (lf 123152819290136) (lf 1400875) (lf 1400875)) (node (lf 51132995510293) (lf 864793390553235514) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724918087124272316500) (lf 97866467393556) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 7600842263877932630150) (lf 1597464) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16577388695) (lf 8265096193911231774748) (lf 16577388695) (lf 16577388695)) (node (lf 53332555702301) (lf 116555749425228) (lf 53332555702301) (lf 53332555702301)) (node (lf 9298289549712696230074) (lf 97867675353126) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3959660571) (lf 1008908582051905594) (lf 3959660571) (lf 3959660571)) (node (lf 1630403) (lf 8043708250025619996712) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 91268592222216) (lf 15638241477) (lf 15638241477)) (node (lf 3162371) (lf 1900648) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483134469) (lf 3522875) (lf 134155988795496) (lf 2483134469)) (node (lf 319523) (lf 981870486713761816) (lf 319523) (lf 319523)) (node (lf 12249124504285601153036) (lf 14362214486) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 138554371817700) (lf 103363488743436) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 10403029131) (lf 3211625) (lf 10403029131) (lf 10403029131)) (node (lf 1360147563759845390) (lf 9297915703657241051164) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 9003002017000365523092) (lf 7822320312737077985344) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023543) (lf 120956211920916) (lf 2023543) (lf 2023543))) (node (node (lf 5570453523) (lf 927831143905607708) (lf 5570453523) (lf 5570453523)) (node (lf 67624059232307) (lf 116559507521576) (lf 67624059232307) (lf 67624059232307)) (node (lf 1135030266232520916) (lf 8265123246295321624660) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 139105067049149) (lf 1392682) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 15944730714125) (lf 138551552344140) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026930679425286276) (lf 9298275998224501112872) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040927463) (lf 120955406614536) (lf 16040927463) (lf 16040927463)) (node (lf 3178765) (lf 9002920932959310135346) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1105927) (lf 3293509) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 13422362648) (lf 1368103) (lf 1368103)) (node (lf 15034073288) (lf 8265006131814288850990) (lf 15034073288) (lf 15034073288)) (node (lf 16040911023) (lf 8117450174931155845132) (lf 16040911023) (lf 16040911023))) (node (node (lf 42333143932933) (lf 3309941) (lf 42333143932933) (lf 42333143932933)) (node (lf 16308986035) (lf 783712102170083356) (lf 16308986035) (lf 16308986035)) (node (lf 51133398278219) (lf 954868681635692608) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577650871) (lf 1343524) (lf 16577650871) (lf 16577650871))) (node (node (lf 46731190542357) (lf 13423108168) (lf 46731190542357) (lf 46731190542357)) (node (lf 1126003273486385306) (lf 7084387486198430908456) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 942187) (lf 6272523563778688778248) (lf 942187) (lf 942187)) (node (lf 9445872510601273245884) (lf 1458226) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 121506572230797) (lf 1134986279256260624) (lf 121506572230797) (lf 121506572230797)) (node (lf 8486466157489772093634) (lf 12214730806) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 62129454227497) (lf 8560136001704948105224) (lf 62129454227497) (lf 62129454227497)) (node (lf 3473689) (lf 115461338054716) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13745036271623) (lf 3440975) (lf 13745036271623) (lf 13745036271623)) (node (lf 22542605918217) (lf 1008908577555300376) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410819158163) (lf 837769591349788726) (lf 120410819158163) (lf 120410819158163)) (node (lf 16443662547) (lf 7231862348601457147924) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140973575) (lf 3359103) (lf 1140973575) (lf 1140973575)) (node (lf 12684927125) (lf 8043645193033766928412) (lf 12684927125) (lf 12684927125)) (node (lf 1126020867820175514) (lf 109958679593032) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 17249018089) (lf 9002893903664964468772) (lf 17249018089) (lf 17249018089))) (node (node (lf 5838659591) (lf 16912769148) (lf 5838659591) (lf 5838659591)) (node (lf 139101174472861) (lf 7600959370658021179432) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990819) (lf 7231790284410349322248) (lf 1990819) (lf 1990819)) (node (lf 8658067569) (lf 127556503011396) (lf 8658067569) (lf 8658067569))) (node (node (lf 270359) (lf 116557896908816) (lf 270359) (lf 270359)) (node (lf 15638012103) (lf 117660629778496) (lf 15638012103) (lf 15638012103)) (node (lf 1049465172316979368) (lf 8707773004689676255240) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3195173) (lf 127556503011396) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 90117) (lf 3162407) (lf 9003002007648207601732) (lf 90117)) (node (lf 1288047087359016974) (lf 136349106503696) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 15638012041) (lf 138551351017536) (lf 15638012041) (lf 15638012041)) (node (lf 7449976939) (lf 127552476479496) (lf 7449976939) (lf 7449976939))) (node (node (lf 22541129293829) (lf 3195219) (lf 22541129293829) (lf 22541129293829)) (node (lf 1333122667058069512) (lf 981890277923356696) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 8929188018558074372242) (lf 864791191529979958) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16309182643) (lf 107762072190996) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301723143) (lf 3506559) (lf 5301723143) (lf 5301723143)) (node (lf 30239992635415) (lf 900805692481929244) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725987057755) (lf 8265096218100487585864) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615675) (lf 115459727441956) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429642887) (lf 864791194952532022) (lf 14429642887) (lf 14429642887)) (node (lf 175930450911292) (lf 9150485872852442087464) (lf 175930450911292) (lf 175930450911292)) (node (lf 7852597349) (lf 8117233999950018412552) (lf 7852597349) (lf 7852597349)) (node (lf 8658034753) (lf 127556637229126) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1335435) (lf 3309875) (lf 8707854105766852788298) (lf 1335435)) (node (lf 4362346513) (lf 9298113855443775946768) (lf 4362346513) (lf 4362346513)) (node (lf 51132458688581) (lf 16643981388) (lf 51132458688581) (lf 51132458688581)) (node (lf 68727060930667) (lf 7231862344203410636812) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 900799099506311300) (lf 3408225) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 129205167022219) (lf 6715371533333206204444) (lf 129205167022219) (lf 129205167022219)) (node (lf 121510330785941) (lf 981886979388571706) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980549875) (lf 8117450179329202356244) (lf 16980549875) (lf 16980549875))) (node (node (lf 1224996691971768328) (lf 10939367448) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 2039991) (lf 9298167905236374257692) (lf 2039991) (lf 2039991)) (node (lf 68725718491165) (lf 1008926169741606988) (lf 68725718491165) (lf 68725718491165)) (node (lf 68727329366109) (lf 120957419880486) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537361555) (lf 1135012670153392192) (lf 10537361555) (lf 10537361555)) (node (lf 55531042086981) (lf 954855487496159272) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443547845) (lf 7453250292487068925960) (lf 16443547845) (lf 16443547845)) (node (lf 3260675) (lf 134155183489116) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9463472261) (lf 3375425) (lf 9463472261) (lf 9463472261)) (node (lf 1400995) (lf 11274616856) (lf 1400995) (lf 1400995)) (node (lf 1504262753983447054) (lf 136354072559706) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 16913375460) (lf 127552744914956) (lf 16913375460) (lf 16913375460))) (node (node (lf 11476885643) (lf 3285391) (lf 11476885643) (lf 11476885643)) (node (lf 130853629149326) (lf 109961632350236) (lf 130853629149326) (lf 130853629149326)) (node (lf 1540295949585793046) (lf 954868679756578880) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 7986798679) (lf 9003001981259928535060) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013723795) (lf 11274838056) (lf 12013723795) (lf 12013723795)) (node (lf 11585104750433446281242) (lf 138549740404776) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1843297) (lf 1008923971792142422) (lf 1843297) (lf 1843297)) (node (lf 141304224653501) (lf 97867943788586) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 51129237020685) (lf 119857707090010) (lf 51129237020685) (lf 51129237020685)) (node (lf 56630687899719) (lf 11677564974) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911015) (lf 7231925392399170682888) (lf 16040911015) (lf 16040911015)) (node (lf 3375377) (lf 129754318340146) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9597689991) (lf 3293511) (lf 9597689991) (lf 9597689991)) (node (lf 88859811120682653817520134) (lf 14630469656) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 50033618231379) (lf 927837185985052718) (lf 50033618231379) (lf 50033618231379)) (node (lf 1657386792662171752) (lf 8117477196528920117260) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9887797112474236461060) (lf 3449251) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1466517) (lf 7084369465202851627036) (lf 1466517) (lf 1466517)) (node (lf 12765696388745191309338) (lf 1008911877164236864) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 13872528070710259515496) (lf 7305712384087305895972) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 117108525670547) (lf 14228414548) (lf 117108525670547) (lf 117108525670547)) (node (lf 68723570860061) (lf 7379562412976084877352) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990885) (lf 7453115184498247565320) (lf 1990885) (lf 1990885)) (node (lf 974959) (lf 108864268189756) (lf 974959) (lf 974959))) (node (node (lf 103914386137229) (lf 702640711807500304) (lf 103914386137229) (lf 103914386137229)) (node (lf 1646665) (lf 12482871354) (lf 1646665) (lf 1646665)) (node (lf 108807456308923179341512744) (lf 107761266884616) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3391773) (lf 8560280145480326545468) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 155659) (lf 3375401) (lf 111063962566726) (lf 155659)) (node (lf 1269911) (lf 9297942718657935556624) (lf 1269911) (lf 1269911)) (node (lf 58829979623499) (lf 117661166649416) (lf 58829979623499) (lf 58829979623499)) (node (lf 7181262891) (lf 8707854069482969071624) (lf 7181262891) (lf 7181262891))) (node (node (lf 40134926016521) (lf 3342675) (lf 40134926016521) (lf 40134926016521)) (node (lf 11342766217) (lf 1135012667535654936) (lf 11342766217) (lf 11342766217)) (node (lf 51132995625029) (lf 954863182198439990) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528306159701) (lf 1212436) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 11745239183) (lf 819744752043212816) (lf 11745239183) (lf 11745239183)) (node (lf 1396180759362289686) (lf 981870486714155036) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 68725718605901) (lf 1008916275210747976) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980599003) (lf 8707854084876131860516) (lf 16980599003) (lf 16980599003))) (node (node (lf 10330320810210796666888) (lf 100066497790006) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 17248559293) (lf 963862685006004264) (lf 17248559293) (lf 17248559293)) (node (lf 7315693637) (lf 90169080578056) (lf 7315693637) (lf 7315693637)) (node (lf 17249050873) (lf 127556905664586) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 7158066364012550996100) (lf 3473719) (lf 129756465823826) (lf 7158066364012550996100)) (node (lf 12953329821) (lf 756690501989793816) (lf 12953329821) (lf 12953329821)) (node (lf 51132458688525) (lf 13825343566) (lf 51132458688525) (lf 51132458688525)) (node (lf 62129722662989) (lf 8707601870102859120652) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1138699) (lf 3514795) (lf 1138699) (lf 1138699)) (node (lf 1053944578863022218) (lf 756690504405811228) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 121510330671253) (lf 954865383100809274) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980582645) (lf 9002902902068126203924) (lf 16980582645) (lf 16980582645))) (node (node (lf 10805715085) (lf 10939662360) (lf 10805715085) (lf 10805715085)) (node (lf 1581225) (lf 95668786282536) (lf 1581225) (lf 1581225)) (node (lf 139103053766869) (lf 1135030259721961548) (lf 139103053766869) (lf 139103053766869)) (node (lf 114852675792889672658288700) (lf 97867675353126) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550627475) (lf 119859854393420) (lf 12550627475) (lf 12550627475)) (node (lf 97926681115943859833552900) (lf 9298122875837170237480) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 97865662087176) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 107764085456946) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3506497) (lf 10000375941) (lf 10000375941)) (node (lf 1315106069458231330) (lf 954855485616750616) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 16040714439) (lf 138553498501216) (lf 16040714439) (lf 16040714439)) (node (lf 7584211023) (lf 97865930522636) (lf 7584211023) (lf 7584211023))) (node (node (lf 1155085) (lf 3457393) (lf 1155085) (lf 1155085)) (node (lf 11289920815357227327522) (lf 117658213859356) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 135804116066455) (lf 105560633081920) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130791) (lf 93469494558756) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161436819) (lf 92369916395560) (lf 14161436819) (lf 14161436819)) (node (lf 103916399583387) (lf 8264925063722461151272) (lf 103916399583387) (lf 103916399583387)) (node (lf 1585337444088905760) (lf 9298276025712291807322) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 139104664395965) (lf 8707755008982864412714) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 85837127663781805736280084) (lf 136350381572208) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 98531217821732469624815622) (lf 136351119769646) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266164902) (lf 8707664918298619166728) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522833) (lf 8117450201319434911804) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208351879) (lf 3457353) (lf 11208351879) (lf 11208351879)) (node (lf 100617059360903) (lf 16912449560) (lf 100617059360903) (lf 100617059360903)) (node (lf 102158438020456222141603906) (lf 1135002771931103278) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1990771) (lf 120955675049996) (lf 1990771) (lf 1990771))) (node (node (lf 702640716170477700) (lf 3187075) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16443138197) (lf 7822257242551085383708) (lf 16443138197) (lf 16443138197)) (node (lf 138003542139083) (lf 1135012667536048192) (lf 138003542139083) (lf 138003542139083)) (node (lf 1693423836756607080) (lf 8560136017098110894116) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 14295474325) (lf 15033720928) (lf 14295474325) (lf 14295474325)) (node (lf 12953559227) (lf 7896071247040891846696) (lf 12953559227) (lf 12953559227)) (node (lf 1990887) (lf 8559919828922833928200) (lf 1990887) (lf 1990887)) (node (lf 2105583) (lf 129754989428796) (lf 2105583) (lf 2105583))) (node (node (lf 6936696433977169445004) (lf 8043537100045640073232) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 57729259970569) (lf 12483166266) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108608430249) (lf 7453376393276635529224) (lf 128108608430249) (lf 128108608430249)) (node (lf 3359007) (lf 8117459212916736180292) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204357) (lf 3260715) (lf 129755660517446) (lf 1204357)) (node (lf 1318945) (lf 8265006115321614434320) (lf 1318945) (lf 1318945)) (node (lf 129207314800843) (lf 136352864600136) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726059) (lf 81373255860236) (lf 15906726059) (lf 15906726059))) (node (node (lf 92918464454791) (lf 3490135) (lf 92918464454791) (lf 92918464454791)) (node (lf 128104447385737) (lf 7516815384) (lf 128104447385737) (lf 128104447385737)) (node (lf 46734814781461) (lf 1008906379606097974) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528306045013) (lf 134150351650836) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 11745222791) (lf 1116982327450206224) (lf 11745222791) (lf 11745222791)) (node (lf 16577388723) (lf 1134992876326453276) (lf 16577388723) (lf 16577388723)) (node (lf 68725987057749) (lf 1135020364117164108) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846250203) (lf 93469628776486) (lf 16846250203) (lf 16846250203))) (node (node (lf 1261025489527685128) (lf 927843788759089210) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 614467) (lf 1116985074618302504) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 7453223270889304653832) (lf 6778560549) (lf 6778560549)) (node (lf 17249018049) (lf 127557442535506) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2483101701) (lf 3391803) (lf 129757136912476) (lf 2483101701)) (node (lf 15101075617) (lf 864776894657298456) (lf 15101075617) (lf 15101075617)) (node (lf 59928551661581) (lf 14227996756) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429788193594314408012) (lf 7231889365801174908940) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 2885902347) (lf 3309923) (lf 2885902347) (lf 2885902347)) (node (lf 61026049810471) (lf 8264898035527627112476) (lf 61026049810471) (lf 61026049810471)) (node (lf 990909030104334484) (lf 1135009369001164858) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980549845) (lf 115458653700116) (lf 16980549845) (lf 16980549845))) (node (node (lf 3422724115) (lf 10940022812) (lf 3422724115) (lf 3422724115)) (node (lf 136352328237224) (lf 109962437656616) (lf 136352328237224) (lf 136352328237224)) (node (lf 123709890928797) (lf 9298113889528636407886) (lf 123709890928797) (lf 123709890928797)) (node (lf 139105067245757) (lf 8707854085975643488294) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14698373275) (lf 138546787221539) (lf 14698373275) (lf 14698373275)) (node (lf 125908377182341) (lf 9150593959243499175976) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449927719) (lf 111059801817096) (lf 7449927719) (lf 7449927719)) (node (lf 3211529) (lf 9002902918560800620594) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221666949) (lf 3195205) (lf 13221666949) (lf 13221666949)) (node (lf 11342749829) (lf 11677319192) (lf 11342749829) (lf 11342749829)) (node (lf 13893181585) (lf 9297978763947629002798) (lf 13893181585) (lf 13893181585)) (node (lf 16040943823) (lf 8707709956493916209164) (lf 16040943823) (lf 16040943823))) (node (node (lf 15944059559941) (lf 3178869) (lf 15944059559941) (lf 15944059559941)) (node (lf 12282388627) (lf 136349911810076) (lf 12282388627) (lf 12282388627)) (node (lf 135254360244374) (lf 9298086860234290741312) (lf 135254360244374) (lf 135254360244374)) (node (lf 16577880247) (lf 107763145932836) (lf 16577880247) (lf 16577880247))) (node (node (lf 46730922074131) (lf 12483584058) (lf 46730922074131) (lf 46730922074131)) (node (lf 846779546229620890) (lf 8043600163634562908200) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 140752589652128) (lf 1135043453861691504) (lf 140752589652128) (lf 140752589652128)) (node (lf 9445872513900345000124) (lf 103366038880306) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 86322065875085) (lf 864770297587499024) (lf 86322065875085) (lf 86322065875085)) (node (lf 118210990497927) (lf 12214435894) (lf 118210990497927) (lf 118210990497927)) (node (lf 62129454243881) (lf 7748479262460251439112) (lf 62129454243881) (lf 62129454243881)) (node (lf 3326229) (lf 111063291478076) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13356032135) (lf 3391821) (lf 13356032135) (lf 13356032135)) (node (lf 8486322021408760414342) (lf 1135002771930857496) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 133605092925651) (lf 8265105211006091182126) (lf 133605092925651) (lf 133605092925651)) (node (lf 7718199347) (lf 8707854071681992327180) (lf 7718199347) (lf 7718199347))) (node (node (lf 85771571798148) (lf 3416479) (lf 85771571798148) (lf 85771571798148)) (node (lf 1351829) (lf 7600923335263932383260) (lf 1351829) (lf 1351829)) (node (lf 1126020867820241098) (lf 963880277192048712) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 141303956283625) (lf 8117450188125295378468) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3691192343) (lf 1597552) (lf 3691192343) (lf 3691192343)) (node (lf 139100906021021) (lf 9150449844055423057960) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925315) (lf 81372987424776) (lf 1925315) (lf 1925315)) (node (lf 140754267586798) (lf 115461874925636) (lf 140754267586798) (lf 140754267586798))) (node (node (lf 8117414155484147122316) (lf 105562780467216) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13490512069) (lf 12885524544) (lf 13490512069) (lf 13490512069)) (node (lf 136904835670185) (lf 8707754990291166740488) (lf 136904835670185) (lf 136904835670185)) (node (lf 3490079) (lf 8117513256112264724548) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204359) (lf 3457327) (lf 120959835799626) (lf 1204359)) (node (lf 6509830173) (lf 9298059812248247402512) (lf 6509830173) (lf 6509830173)) (node (lf 981897982089117834) (lf 14362001484) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846250155) (lf 81373255860236) (lf 16846250155) (lf 16846250155))) (node (node (lf 110510650499205) (lf 3490139) (lf 110510650499205) (lf 110510650499205)) (node (lf 10994736874783047434250) (lf 1117015860944044056) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 64327672045589) (lf 9150449853951027707962) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936101522781798484) (lf 103364025614356) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1187857) (lf 102265520603160) (lf 1187857) (lf 1187857)) (node (lf 135801968320663) (lf 954848890426392604) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725987057693) (lf 1117009263874179148) (lf 68725987057693) (lf 68725987057693)) (node (lf 2072701) (lf 103365233573926) (lf 2072701) (lf 2072701))) (node (node (lf 6107144219) (lf 102265521045562) (lf 6107144219) (lf 6107144219)) (node (lf 1663171) (lf 8265069178910537269288) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 6936723444023752441864) (lf 15638241445) (lf 15638241445)) (node (lf 3187075) (lf 1933420) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 3178813) (lf 134156257230956) (lf 4630618117)) (node (lf 352291) (lf 1008892084880637976) (lf 352291) (lf 352291)) (node (lf 12249124504285601103884) (lf 136353804124246) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 138554371817700) (lf 107761535320076) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 11476770955) (lf 3309929) (lf 11476770955) (lf 11476770955)) (node (lf 131403384971431) (lf 95667980976156) (lf 131403384971431) (lf 131403384971431)) (node (lf 1098999269653250196) (lf 8265042170506912530496) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8121147495) (lf 127553281785876) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659219) (lf 954852741669879836) (lf 10134659219) (lf 10134659219)) (node (lf 67624059232299) (lf 119858042454056) (lf 67624059232299) (lf 67624059232299)) (node (lf 1008927827197329564) (lf 9298167936022699835476) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 141304224719085) (lf 120957688315946) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 51131384569883) (lf 954876381639639118) (lf 51131384569883) (lf 51131384569883)) (node (lf 8412670170696942895236) (lf 100067235512366) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577798375) (lf 127552476479496) (lf 16577798375) (lf 16577798375)) (node (lf 3195149) (lf 115460666966066) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2617319431) (lf 3342661) (lf 2617319431) (lf 2617319431)) (node (lf 30239724216359) (lf 622616) (lf 30239724216359) (lf 30239724216359)) (node (lf 13826064528) (lf 9150449847353957941294) (lf 13826064528) (lf 13826064528)) (node (lf 16040714415) (lf 8560172032700990390284) (lf 16040714415) (lf 16040714415))) (node (node (lf 9887580933094851559428) (lf 3342709) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 102816619585683) (lf 7822203199355556839452) (lf 102816619585683) (lf 102816619585683)) (node (lf 67626072694859) (lf 9150539929242110165056) (lf 67626072694859) (lf 67626072694859)) (node (lf 9150697582724241866934) (lf 120957285662756) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10182728842672787832836) (lf 13423370312) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1126002723126591642) (lf 7379535391378320605224) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 942115) (lf 76974940848136) (lf 942115) (lf 942115)) (node (lf 1056887) (lf 120958225186866) (lf 1056887) (lf 1056887))) (node (node (lf 88521223348365) (lf 6198808649475800924176) (lf 88521223348365) (lf 88521223348365)) (node (lf 7896134315035445444742) (lf 136351656640566) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642313) (lf 8707709954294892953608) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490073) (lf 120958896275516) (lf 3490073) (lf 3490073)))) (node (node (node (lf 22541129293831) (lf 3457359) (lf 22541129293831) (lf 22541129293831)) (node (lf 57727112241189) (lf 1135009369000722456) (lf 57727112241189) (lf 57727112241189)) (node (lf 133605361377491) (lf 837769593765707830) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880275) (lf 90169885884436) (lf 16577880275) (lf 16577880275))) (node (node (lf 3154255887) (lf 3383707) (lf 3154255887) (lf 3154255887)) (node (lf 16443220133) (lf 8265006121918684200988) (lf 16443220133) (lf 16443220133)) (node (lf 1126020317460381850) (lf 1117002666804346952) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1153058410315284712) (lf 108862657576996) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 5838921751) (lf 95662612267043) (lf 5838921751) (lf 5838921751)) (node (lf 16980091037) (lf 7822320299542938452008) (lf 16980091037) (lf 16980091037)) (node (lf 1597603) (lf 7305577260705321746440) (lf 1597603) (lf 1597603)) (node (lf 8658067553) (lf 129755526299716) (lf 8658067553) (lf 8658067553))) (node (node (lf 270351) (lf 117657408552976) (lf 270351) (lf 270351)) (node (lf 13490512009) (lf 119859653066816) (lf 13490512009) (lf 13490512009)) (node (lf 9150634525732254580904) (lf 115457848393736) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3227941) (lf 129755526299716) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 155653) (lf 3211559) (lf 8707908145663846449220) (lf 155653)) (node (lf 1319067) (lf 138548129792016) (lf 1319067) (lf 1319067)) (node (lf 1044945627757707400) (lf 13422395464) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8255283307) (lf 129751499767816) (lf 8255283307) (lf 8255283307))) (node (node (lf 40134925950981) (lf 3227987) (lf 40134925950981) (lf 40134925950981)) (node (lf 11342766245) (lf 1008911876090232856) (lf 11342766245) (lf 11342766245)) (node (lf 8929206032956583854226) (lf 900819986133090358) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9224480056519836713138) (lf 108861583835156) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301985295) (lf 3539327) (lf 5301985295) (lf 5301985295)) (node (lf 65424633258023) (lf 7822320292945868685340) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555816989) (lf 954873079682203720) (lf 53332555816989) (lf 53332555816989)) (node (lf 8255135803) (lf 127554355527716) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429905047) (lf 927841589735833654) (lf 14429905047) (lf 14429905047)) (node (lf 1441222253865304096) (lf 9298059825442386935848) (lf 1441222253865304096) (lf 1441222253865304096)) (node (lf 7047258181) (lf 8707529810309797806088) (lf 7047258181) (lf 7047258181)) (node (lf 8657969249) (lf 115462277578826) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1597579) (lf 3359031) (lf 8707908148962381332554) (lf 1597579)) (node (lf 6509830161) (lf 8265105194513416765456) (lf 6509830161) (lf 6509830161)) (node (lf 59928551710789) (lf 16912449612) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722712141) (lf 7453223273088327909388) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 900812293645844612) (lf 3440993) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 837765199679471754) (lf 6862945485923151052828) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 134704470319301) (lf 102262098198586) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662549) (lf 8707745989688981749780) (lf 16443662549) (lf 16443662549))) (node (node (lf 9731956877) (lf 13086851096) (lf 9731956877) (lf 9731956877)) (node (lf 12953510057) (lf 1116978477548830748) (lf 12953510057) (lf 12953510057)) (node (lf 123709890978005) (lf 1135026961187029068) (lf 123709890978005) (lf 123709890978005)) (node (lf 68727329366077) (lf 127554489745446) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537361547) (lf 113262784528460) (lf 10537361547) (lf 10537361547)) (node (lf 97926090784102505085681668) (lf 9150539916047970631720) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443547813) (lf 93467615510536) (lf 16443547813) (lf 16443547813)) (node (lf 3285391) (lf 129757942218856) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000343173) (lf 3408193) (lf 10000343173) (lf 10000343173)) (node (lf 1466531) (lf 864783491727163416) (lf 1466531) (lf 1466531)) (node (lf 13893198023) (lf 138553095848026) (lf 13893198023) (lf 13893198023)) (node (lf 1957999) (lf 134149814779916) (lf 1957999) (lf 1957999))) (node (node (lf 13624369291) (lf 3375473) (lf 13624369291) (lf 13624369291)) (node (lf 130853629116558) (lf 10469605404) (lf 130853629116558) (lf 130853629116558)) (node (lf 135804116164807) (lf 963875879145537600) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986798647) (lf 8707908119275567382548) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161207443) (lf 13087604776) (lf 14161207443) (lf 14161207443)) (node (lf 11585104750433446215706) (lf 7084333443002902364200) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 193522637217884) (lf 9150593984532266614870) (lf 193522637217884) (lf 193522637217884)) (node (lf 141304224522429) (lf 7453367404769078444074) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 51131384569877) (lf 1135026963804553306) (lf 51131384569877) (lf 51131384569877)) (node (lf 56630687883271) (lf 116559910174766) (lf 56630687883271) (lf 56630687883271)) (node (lf 16577781959) (lf 7453286321284087955464) (lf 16577781959) (lf 16577781959)) (node (lf 3440913) (lf 134152364916786) (lf 3440913) (lf 3440913)))) (node (node (node (lf 10134560903) (lf 3342663) (lf 10134560903) (lf 10134560903)) (node (lf 100617059377319) (lf 15033171992) (lf 100617059377319) (lf 100617059377319)) (node (lf 63228026216531) (lf 954858784151928878) (lf 63228026216531) (lf 63228026216531)) (node (lf 1657395039200723052) (lf 8560199054298754662412) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 86321394720907) (lf 3473785) (lf 86321394720907) (lf 86321394720907)) (node (lf 2007219) (lf 819740899189112860) (lf 2007219) (lf 2007219)) (node (lf 121510733439179) (lf 9150593972437638709312) (lf 121510733439179) (lf 121510733439179)) (node (lf 1693423836756623476) (lf 7453286336677250744356) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 14295408787) (lf 14362632278) (lf 14295408787) (lf 14295408787)) (node (lf 68723839311901) (lf 864783492532666408) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876163) (lf 7748263089678137262088) (lf 1876163) (lf 1876163)) (node (lf 1720445434587955310) (lf 1540156) (lf 1720445434587955310) (lf 1720445434587955310))) (node (node (lf 121506572181645) (lf 92368640737296) (lf 121506572181645) (lf 121506572181645)) (node (lf 57729259987013) (lf 113262180548666) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751456828358694338600) (lf 8117450172732132589576) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440925) (lf 8707854098070271393852) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424553) (lf 115462009143366) (lf 77978150488493595035746308)) (node (lf 1269903) (lf 819734302119346192) (lf 1269903) (lf 1269903)) (node (lf 58829040082955) (lf 119860189937736) (lf 58829040082955) (lf 58829040082955)) (node (lf 16040960235) (lf 9003001974662858768392) (lf 16040960235) (lf 16040960235))) (node (node (lf 40134926082057) (lf 3359063) (lf 40134926082057) (lf 40134926082057)) (node (lf 15637749927) (lf 954873077803057176) (lf 15637749927) (lf 15637749927)) (node (lf 64327672045651) (lf 963870381587398710) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727329415253) (lf 120956211920916) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 13892722831) (lf 864780748316999696) (lf 13892722831) (lf 13892722831)) (node (lf 1396180759362191382) (lf 1008892084881031196) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 51133398229021) (lf 9150593976835685220424) (lf 51133398229021) (lf 51133398229021)) (node (lf 16980598971) (lf 8707908128071660404772) (lf 16980598971) (lf 16980598971))) (node (node (lf 10330320810210796666888) (lf 1135007172595253302) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 140750441906336) (lf 981877083783921704) (lf 140750441906336) (lf 140750441906336)) (node (lf 7315693605) (lf 6936714436824497684488) (lf 7315693605) (lf 7315693605)) (node (lf 17249050849) (lf 129755928952906) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1089541) (lf 3506487) (lf 134154512400466) (lf 1089541)) (node (lf 15100813469) (lf 10469212184) (lf 15100813469) (lf 15100813469)) (node (lf 59928551710733) (lf 136353267253326) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930637) (lf 91268860657676) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1006739467) (lf 3539297) (lf 1006739467) (lf 1006739467)) (node (lf 8633913991695749628042) (lf 7600815248872875294748) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 134705007206549) (lf 9298113878533520130106) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712114405) (lf 111060607123476) (lf 16712114405) (lf 16712114405))) (node (node (lf 10805715081) (lf 138551552344088) (lf 10805715081) (lf 10805715081)) (node (lf 2040001) (lf 100066832859176) (lf 2040001) (lf 2040001)) (node (lf 121510733455517) (lf 136347495825484) (lf 121510733455517) (lf 121510733455517)) (node (lf 114852675792889672121417788) (lf 8560136018197622521894) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698111123) (lf 123158389325900) (lf 14698111123) (lf 14698111123)) (node (lf 125908377215173) (lf 8265123222106065813544) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449944167) (lf 103363220307976) (lf 7449944167) (lf 7449944167)) (node (lf 3408135) (lf 8707746006181656166450) (lf 3408135) (lf 3408135)))) (node (node (node (lf 11074117765) (lf 3522881) (lf 11074117765) (lf 11074117765)) (node (lf 10773348921001831055364) (lf 981877083783626776) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13893165199) (lf 16643981424) (lf 13893165199) (lf 13893165199)) (node (lf 7584210991) (lf 7231970430594467725324) (lf 7584210991) (lf 7584210991))) (node (node (lf 15944059559947) (lf 3482023) (lf 15944059559947) (lf 15944059559947)) (node (lf 11289920813158002606098) (lf 119857237147676) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 135254360342726) (lf 1116998268757835840) (lf 135254360342726) (lf 135254360342726)) (node (lf 16712130775) (lf 93469494558756) (lf 16712130775) (lf 16712130775))) (node (node (lf 7748434236364146507923) (lf 1134999476013858856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001394393259) (lf 6863008542915004121128) (lf 138001394393259) (lf 138001394393259)) (node (lf 193522637217824) (lf 1117015860944175200) (lf 193522637217824) (lf 193522637217824)) (node (lf 139104127525053) (lf 127554758180906) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 85837127663781805736280076) (lf 138549404860528) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 118211393167559) (lf 138550143057966) (lf 118211393167559) (lf 118211393167559)) (node (lf 1908841) (lf 7231970428395444469768) (lf 1908841) (lf 1908841)) (node (lf 3178773) (lf 8707746011679214305340) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355835527) (lf 3539273) (lf 13355835527) (lf 13355835527)) (node (lf 6715398561535624495238) (lf 864786790262095896) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 102158438002440724053245970) (lf 7822347324439237607470) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679251) (lf 127552744914956) (lf 7852679251) (lf 7852679251))) (node (node (lf 79174300680324) (lf 3219847) (lf 79174300680324) (lf 79174300680324)) (node (lf 1548453) (lf 837755300114546716) (lf 1548453) (lf 1548453)) (node (lf 121510733373595) (lf 9298276011418640646208) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775554793) (lf 8707709969688055742500) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14295408773) (lf 917539) (lf 14295408773) (lf 14295408773)) (node (lf 139101174472891) (lf 8043645199630836695080) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892547) (lf 8707493781512778776584) (lf 1892547) (lf 1892547)) (node (lf 2056439) (lf 134153036005436) (lf 2056439) (lf 2056439))) (node (node (lf 8117288054694580748428) (lf 95667175669776) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1477220814650114056) (lf 136351925076026) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 136904835899593) (lf 108860778528776) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408159) (lf 111063828348996) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335429) (lf 3309867) (lf 134153707094086) (lf 1335429)) (node (lf 2214830105) (lf 9150449830861283524624) (lf 2214830105) (lf 2214830105)) (node (lf 120410416439435) (lf 138551887888456) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943819) (lf 7231790286609372577804) (lf 16040943819) (lf 16040943819))) (node (node (lf 110510650499207) (lf 3539287) (lf 110510650499207) (lf 110510650499207)) (node (lf 15637749897) (lf 136347495530520) (lf 15637749897) (lf 15637749897)) (node (lf 64327135158293) (lf 864793388137316410) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724936103172250681444) (lf 7305712375291212873748) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13892706439) (lf 107212852920344) (lf 13892706439) (lf 13892706439)) (node (lf 12282290327) (lf 7822347314543632957468) (lf 12282290327) (lf 12282290327)) (node (lf 53332555767837) (lf 981901273039798348) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846250171) (lf 6936741474914936373286) (lf 16846250171) (lf 16846250171))) (node (node (lf 1261025489527668744) (lf 963872585778118714) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 680003) (lf 1134999473396219944) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 90169080578056) (lf 15906709733) (lf 15906709733)) (node (lf 17248821441) (lf 134154512400466) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630585349) (lf 3440955) (lf 134155183489116) (lf 4630585349)) (node (lf 1008911880453062800) (lf 900805692213133336) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 59929625468941) (lf 136353669906516) (lf 59929625468941) (lf 59929625468941)) (node (lf 13429788191944845590604) (lf 93467883945996) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 5033517067) (lf 3342691) (lf 5033517067) (lf 5033517067)) (node (lf 61026049810447) (lf 756690506821730332) (lf 61026049810447) (lf 61026049810447)) (node (lf 1098999269653364884) (lf 9298276008120105762874) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443547861) (lf 8117513229723985657876) (lf 16443547861) (lf 16443547861))) (node (node (lf 5570207763) (lf 10469531676) (lf 5570207763) (lf 5570207763)) (node (lf 1531963) (lf 11274911784) (lf 1531963) (lf 1531963)) (node (lf 139103322218653) (lf 9150593980134220103758) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067180253) (lf 103365502009386) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8043618171440365453450) (lf 138549404860492) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1026937276696404162) (lf 9298167911833444024360) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7986798631) (lf 115457848393736) (lf 7986798631) (lf 7986798631)) (node (lf 3293449) (lf 111062620389426) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221798021) (lf 3227973) (lf 13221798021) (lf 13221798021)) (node (lf 15369314469) (lf 12214255640) (lf 15369314469) (lf 15369314469)) (node (lf 15101190289) (lf 7822257252446690033710) (lf 15101190289) (lf 15101190289)) (node (lf 16040943791) (lf 7453367388276404027404) (lf 16040943791) (lf 16040943791))) (node (node (lf 42332338626565) (lf 3228021) (lf 42332338626565) (lf 42332338626565)) (node (lf 16308953267) (lf 138548935098396) (lf 16308953267) (lf 16308953267)) (node (lf 1108003719927611542) (lf 8043735284817523802176) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577781975) (lf 108862657576996) (lf 16577781975) (lf 16577781975))) (node (node (lf 46731190509587) (lf 12886237248) (lf 46731190509587) (lf 46731190509587)) (node (lf 1126003273486450858) (lf 819747498674798632) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 876645) (lf 5460866824533992112136) (lf 876645) (lf 876645)) (node (lf 9445872513899808129212) (lf 107764085456946) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 121506572230805) (lf 954842291477086224) (lf 121506572230805) (lf 121506572230805)) (node (lf 127008023109831) (lf 116560447045686) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500754985) (lf 103363220307976) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375385) (lf 8117477222917199183932) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7305658333200028598407) (lf 3359055) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8486322024707295297670) (lf 864793387331960856) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118211795902611) (lf 9150593962542034059310) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577896691) (lf 8707908114877520871436) (lf 16577896691) (lf 16577896691))) (node (node (lf 1171471) (lf 3506557) (lf 1171471) (lf 1171471)) (node (lf 2007205) (lf 7822284264148849655836) (lf 2007205) (lf 2007205)) (node (lf 990912328639266970) (lf 981894675969966152) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 17249018101) (lf 8560172045895129923620) (lf 17249018101) (lf 17249018101))) (node (node (lf 5838675991) (lf 16644333688) (lf 5838675991) (lf 5838675991)) (node (lf 12953559197) (lf 9298023796645367906344) (lf 12953559197) (lf 12953559197)) (node (lf 1925283) (lf 6567707497755597504520) (lf 1925283) (lf 1925283)) (node (lf 2105473) (lf 1605700) (lf 2105473) (lf 2105473))) (node (node (lf 8117414157133615890572) (lf 109960827043856) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 128106595147973) (lf 113262583201856) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117020816129425608) (lf 111059801817096) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3522847) (lf 9002956971651933814852) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335431) (lf 3162419) (lf 127556905664586) (lf 1335431)) (node (lf 2214797329) (lf 954842291477512208) (lf 2214797329) (lf 2214797329)) (node (lf 1053955576127045770) (lf 14630469708) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15772246187) (lf 8117234002149041668108) (lf 15772246187) (lf 15772246187))) (node (node (lf 110512261111941) (lf 3539291) (lf 110512261111941) (lf 110512261111941)) (node (lf 10994736881380117200906) (lf 138546787516440) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 64327135043605) (lf 900822185156345914) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936103172250566740) (lf 7453367392674450538516) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1224988445433233416) (lf 105557411520536) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1107986125593821334) (lf 9298113862040845713436) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 68725718556749) (lf 1135023662652096588) (lf 68725718556749) (lf 68725718556749)) (node (lf 68727732084845) (lf 107763280150566) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3959644179) (lf 1008911880586788928) (lf 3959644179) (lf 3959644179)) (node (lf 1728707) (lf 7896161319033439420456) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 93467615510536) (lf 16443613413) (lf 16443613413)) (node (lf 3195139) (lf 1998964) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483200005) (lf 3244349) (lf 8707908158857985982556) (lf 2483200005)) (node (lf 417827) (lf 85769423388696) (lf 417827) (lf 417827)) (node (lf 1695823) (lf 138552827412566) (lf 1695823) (lf 1695823)) (node (lf 15906717924) (lf 111060070252556) (lf 15906717924) (lf 15906717924))) (node (node (lf 13624254603) (lf 3178861) (lf 13624254603) (lf 13624254603)) (node (lf 131403384938639) (lf 100066027552796) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 900825486107148352) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 129752305074196) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 963859940924637212) (lf 10403094675) (lf 10403094675)) (node (lf 32439015923739) (lf 123156577386536) (lf 32439015923739) (lf 32439015923739)) (node (lf 1135030266232520860) (lf 1117009263874408532) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224719069) (lf 127554758180906) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 18143888187405) (lf 963883580894396494) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026937276495052932) (lf 102266258800686) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257863) (lf 129751499767816) (lf 15638257863) (lf 15638257863)) (node (lf 3244301) (lf 8560235103986494619698) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764803079) (lf 3162439) (lf 4764803079) (lf 4764803079)) (node (lf 56628003266567) (lf 13825064984) (lf 56628003266567) (lf 56628003266567)) (node (lf 15034073232) (lf 900815588086579246) (lf 15034073232) (lf 15034073232)) (node (lf 1076488969238724782) (lf 8707745985290935238668) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 9887797105876965343236) (lf 3252619) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8929061901273685835922) (lf 8264925057125391384604) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 67626072694811) (lf 9298113881832055013440) (lf 67626072694811) (lf 67626072694811)) (node (lf 2039929) (lf 127554355527716) (lf 2039929) (lf 2039929))) (node (node (lf 10182981044251920580612) (lf 1335372) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1548349) (lf 837761894768394280) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 6936606350433440595976) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056879) (lf 127555295051826) (lf 1056879) (lf 1056879))) (node (node (lf 121506840682645) (lf 85771570872336) (lf 121506840682645) (lf 121506840682645)) (node (lf 8486430125394151096454) (lf 138550679928886) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642281) (lf 9002857859474782650376) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522841) (lf 127555966140476) (lf 3522841) (lf 3522841)))) (node (node (node (lf 40133315338247) (lf 3490127) (lf 40133315338247) (lf 40133315338247)) (node (lf 57727112241161) (lf 105558217064472) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410953375891) (lf 864791189114060854) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880243) (lf 8707601874500905631764) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301739535) (lf 3408255) (lf 5301739535) (lf 5301739535)) (node (lf 16443220117) (lf 864776897878818844) (lf 16443220117) (lf 16443220117)) (node (lf 1810525) (lf 1135017065582264392) (lf 1810525) (lf 1810525)) (node (lf 2056315) (lf 111061680865316) (lf 2056315) (lf 2056315))) (node (node (lf 12282159251) (lf 95662612439086) (lf 12282159251) (lf 12282159251)) (node (lf 1135012671898730652) (lf 8043681228427855724584) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 8929278100447367282850) (lf 7453151213295266594824) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067521) (lf 134153572876356) (lf 8658067521) (lf 8658067521))) (node (node (lf 221207) (lf 119856431841296) (lf 221207) (lf 221207)) (node (lf 15638012101) (lf 123158187999296) (lf 15638012101) (lf 15638012101)) (node (lf 1117020816129196200) (lf 8707809033486695284744) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3260709) (lf 134153572876356) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 286725) (lf 3309863) (lf 9003056050843736145988) (lf 286725)) (node (lf 1319063) (lf 8264925050528321617936) (lf 1319063) (lf 1319063)) (node (lf 1663051) (lf 113263120072776) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 134149546344456) (lf 7315742795) (lf 7315742795))) (node (node (lf 22541666230281) (lf 3277139) (lf 22541666230281) (lf 22541666230281)) (node (lf 92919941079177) (lf 105560632983576) (lf 92919941079177) (lf 92919941079177)) (node (lf 8929206034056095482002) (lf 9298059833138968330294) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2007157) (lf 111060607123476) (lf 2007157) (lf 2007157))) (node (node (lf 9731956875) (lf 1335363) (lf 9731956875) (lf 9731956875)) (node (lf 65424633258007) (lf 954848888547278876) (lf 65424633258007) (lf 65424633258007)) (node (lf 51133398294605) (lf 9150539933640156676168) (lf 51133398294605) (lf 51133398294605)) (node (lf 16980599027) (lf 129753378816036) (lf 16980599027) (lf 16980599027))) (node (node (lf 963870385950048390) (lf 954863187500105782) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1441222253865304096) (lf 927833887450169384) (lf 1441222253865304096) (lf 1441222253865304096)) (node (lf 7047258149) (lf 9002677715489687502856) (lf 7047258149) (lf 7047258149)) (node (lf 8657969217) (lf 1654858) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1335443) (lf 3408183) (lf 120960372670546) (lf 1335443)) (node (lf 6510092321) (lf 9150593946049359642640) (lf 6510092321) (lf 6510092321)) (node (lf 42336231399437) (lf 116562057658446) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792478797) (lf 90169349013516) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 900812294115631238) (lf 3473761) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1053944579064422562) (lf 7084306414808068325404) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 134704470319253) (lf 1116994970222952506) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104933028069) (lf 9002893894868871446548) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9731956873) (lf 119859854393368) (lf 9731956873) (lf 9731956873)) (node (lf 16711688375) (lf 1134992876326748188) (lf 16711688375) (lf 16711688375)) (node (lf 139103322218715) (lf 123152819290188) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727329235005) (lf 129753513033766) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12550643867) (lf 116561319460940) (lf 12550643867) (lf 12550643867)) (node (lf 97926681079912863791333380) (lf 9298113868637915480104) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 8117333079141820743688) (lf 15369543845) (lf 15369543845)) (node (lf 3293443) (lf 134155988795496) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074084997) (lf 3440961) (lf 11074084997) (lf 11074084997)) (node (lf 1351717) (lf 900812289282998296) (lf 1351717) (lf 1351717)) (node (lf 16040714443) (lf 15033303136) (lf 16040714443) (lf 16040714443)) (node (lf 7584211051) (lf 6936777489418304241676) (lf 7584211051) (lf 7584211051))) (node (node (lf 13624500363) (lf 3408241) (lf 13624500363) (lf 13624500363)) (node (lf 1071952929991475342) (lf 113260167282716) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 118211661586583) (lf 981890277923455040) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986667575) (lf 91270471270436) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013756563) (lf 837761900606865448) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648939) (lf 783718699239850024) (lf 103916399648939) (lf 103916399648939)) (node (lf 193520556802080) (lf 9150593986731289870426) (lf 193520556802080) (lf 193520556802080)) (node (lf 139104664527069) (lf 107763548586026) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 51131384569869) (lf 123156241973344) (lf 51131384569869) (lf 51131384569869)) (node (lf 98531217821735768226848834) (lf 123156980039726) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16577781927) (lf 97865662087176) (lf 16577781927) (lf 16577781927)) (node (lf 3457297) (lf 7453367414664683094076) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208302727) (lf 3375433) (lf 11208302727) (lf 11208302727)) (node (lf 96218610196615) (lf 917528) (lf 96218610196615) (lf 96218610196615)) (node (lf 63227757748243) (lf 1008901980485681198) (lf 63227757748243) (lf 63227757748243)) (node (lf 1657395039200723048) (lf 8707773006888699510796) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 86321394720901) (lf 3506553) (lf 86321394720901) (lf 86321394720901)) (node (lf 12685041813) (lf 819740901605031964) (lf 12685041813) (lf 12685041813)) (node (lf 138003542139091) (lf 9298167925027583557696) (lf 138003542139091) (lf 138003542139091)) (node (lf 1693419988264583272) (lf 97867541135396) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10537312389) (lf 14362894422) (lf 10537312389) (lf 10537312389)) (node (lf 1423205656064114716) (lf 7600923341861002149928) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1876131) (lf 76974940848136) (lf 1876131) (lf 1876131)) (node (lf 2105595) (lf 120958896275516) (lf 2105595) (lf 2105595))) (node (node (lf 121508719730837) (lf 756683907336044560) (lf 121508719730837) (lf 121508719730837)) (node (lf 40136939708425) (lf 116560715481146) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835915977) (lf 8707745983091911983112) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490077) (lf 8707908141265799938108) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1106053) (lf 3162411) (lf 120959567364166) (lf 1106053)) (node (lf 1237135) (lf 7379535378184181071888) (lf 1237135) (lf 1237135)) (node (lf 99740291179273090748661770) (lf 123158724870216) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846266603) (lf 9003074032256896827400) (lf 16846266603) (lf 16846266603))) (node (node (lf 79791760605864921497911300) (lf 3424599) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11342749833) (lf 116553870311448) (lf 11342749833) (lf 11342749833)) (node (lf 51132995624981) (lf 100063074943030) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727597867109) (lf 127553281785876) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 11745222795) (lf 927831143100301328) (lf 11745222795) (lf 11745222795)) (node (lf 12282388647) (lf 85769423781916) (lf 12282388647) (lf 12282388647)) (node (lf 68725718605853) (lf 9298276015816687157320) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846315739) (lf 9003056033251550101540) (lf 16846315739) (lf 16846315739))) (node (node (lf 1261025489527685140) (lf 864793393975787578) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 565315) (lf 1008898681950797864) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 7231862342004387381256) (lf 7852564549) (lf 7852564549)) (node (lf 17249050817) (lf 1720402) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 872488965) (lf 3522871) (lf 9003002015344788996178) (lf 872488965)) (node (lf 12953329809) (lf 783712100156669976) (lf 12953329809) (lf 12953329809)) (node (lf 59929625468997) (lf 119860995244116) (lf 59929625468997) (lf 59929625468997)) (node (lf 13429788193594314408036) (lf 6936723446222775697420) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 2885787659) (lf 3162467) (lf 2885787659) (lf 2885787659)) (node (lf 1433647) (lf 7822176177757792567324) (lf 1433647) (lf 1433647)) (node (lf 134704470204565) (lf 981886980865081402) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712114389) (lf 8707773011286746021908) (lf 16712114389) (lf 16712114389))) (node (node (lf 720655664502898824) (lf 756694358065217564) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 2039977) (lf 102265856147496) (lf 2039977) (lf 2039977)) (node (lf 139103053766813) (lf 138546787516492) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067245805) (lf 108862791794726) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12550627467) (lf 10939662412) (lf 12550627467) (lf 12550627467)) (node (lf 117111478853765) (lf 981877085260431400) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274567) (lf 107761266884616) (lf 7047274567) (lf 7047274567)) (node (lf 3457287) (lf 108863597101106) (lf 3457287) (lf 3457287)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 13221601413) (lf 13221601413)) (node (lf 10773348921001831055364) (lf 1008898681950502936) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1071970524325265550) (lf 16912449648) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7449927727) (lf 7453331359479384997900) (lf 7449927727) (lf 7449927727))) (node (node (lf 42332338626571) (lf 3506545) (lf 42332338626571) (lf 42332338626571)) (node (lf 11289920815357025861650) (lf 123155772080156) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 118211594469526) (lf 1135012667535753280) (lf 118211594469526) (lf 118211594469526)) (node (lf 16712130743) (lf 97867541135396) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220629) (lf 11678277678) (lf 1220629) (lf 1220629)) (node (lf 102816351084699) (lf 819747496258879528) (lf 102816351084699) (lf 102816351084699)) (node (lf 17248821469) (lf 1135030259722092640) (lf 17248821469) (lf 17248821469)) (node (lf 9445872513900345131228) (lf 129753781469226) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 85837127663780156267462668) (lf 702640708586242064) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 113812943986823) (lf 105565330604086) (lf 113812943986823) (lf 113812943986823)) (node (lf 66528037642343) (lf 7305757404690416893960) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277077) (lf 108864268189756) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208417415) (lf 3162443) (lf 11208417415) (lf 11208417415)) (node (lf 8486322024707362447522) (lf 1008901980485435416) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 102158438020455122562727954) (lf 9298086850338686091310) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679219) (lf 129751768203276) (lf 7852679219) (lf 7852679219))) (node (node (lf 85771571798154) (lf 3375485) (lf 85771571798154) (lf 85771571798154)) (node (lf 1548437) (lf 9150422815860589019164) (lf 1548437) (lf 1548437)) (node (lf 138003542139035) (lf 927851479636213832) (lf 138003542139035) (lf 138003542139035)) (node (lf 16712130805) (lf 7453367401470543560740) (lf 16712130805) (lf 16712130805))) (node (node (lf 954848892909928580) (lf 1335408) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12685107357) (lf 8265006128515753967656) (lf 12685107357) (lf 12685107357)) (node (lf 1892515) (lf 6051198663690790535176) (lf 1892515) (lf 1892515)) (node (lf 2056431) (lf 108864805060676) (lf 2056431) (lf 2056431))) (node (node (lf 8117414157133615939732) (lf 100065222246416) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1477237857281687560) (lf 138550948364346) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 136904835899561) (lf 8117459179931387346952) (lf 136904835899561) (lf 136904835899561)) (node (lf 3440927) (lf 8560199085085080240196) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597573) (lf 3326251) (lf 8560280150977884684358) (lf 1597573)) (node (lf 2214830097) (lf 9298023783451228373008) (lf 2214830097) (lf 2214830097)) (node (lf 129206509461643) (lf 13825065036) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943787) (lf 7305577262904345001996) (lf 16040943787) (lf 16040943787))) (node (node (lf 110512261111943) (lf 3359067) (lf 110512261111943) (lf 110512261111943)) (node (lf 1044928033423917192) (lf 138546787221528) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 64327672045637) (lf 7822284280641524072506) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724936103172250681428) (lf 7453286327881157722132) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 13892968591) (lf 1335320) (lf 13892968591) (lf 13892968591)) (node (lf 16577388711) (lf 8043735265026314502172) (lf 16577388711) (lf 16577388711)) (node (lf 68725987057741) (lf 1008922871206674508) (lf 68725987057741) (lf 68725987057741)) (node (lf 16846119099) (lf 8707628905994274553894) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269787) (lf 981886984287633466) (lf 1269787) (lf 1269787)) (node (lf 1614019) (lf 7822347321140702724136) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 8707601867903835865096) (lf 16443580645) (lf 16443580645)) (node (lf 1157563659344150720) (lf 1802332) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 1409392645) (lf 3506491) (lf 129757942218856) (lf 1409392645)) (node (lf 303139) (lf 85767007469592) (lf 303139) (lf 303139)) (node (lf 12249052438445024641036) (lf 138552693194836) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 13429788193594314358860) (lf 97865930522636) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 9597722763) (lf 3178857) (lf 9597722763) (lf 9597722763)) (node (lf 1360147563759878158) (lf 9150341751067296202780) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 1098995421161226388) (lf 900825483691229248) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9298276040563618513108) (lf 9002956945263654748180) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5570256915) (lf 107212853313564) (lf 5570256915) (lf 5570256915)) (node (lf 33539064487979) (lf 113260972589096) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053717661) (lf 9298276019115222040654) (lf 139103053717661) (lf 139103053717661)) (node (lf 139105067180221) (lf 107763548586026) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1286173) (lf 138546787221571) (lf 1286173) (lf 1286173)) (node (lf 954873085387358340) (lf 1116985074618597416) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 6912794663) (lf 1114120) (lf 6912794663) (lf 6912794663)) (node (lf 3326217) (lf 8117477217419641045042) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7231862348606289805445) (lf 3260741) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1026913085091496068) (lf 12885426200) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15101141137) (lf 7822284274044454305838) (lf 15101141137) (lf 15101141137)) (node (lf 16040911055) (lf 107761535320076) (lf 16040911055) (lf 16040911055))) (node (node (lf 42333143965709) (lf 3277173) (lf 42333143965709) (lf 42333143965709)) (node (lf 12550824083) (lf 7379481341585722294300) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 8265096213702441074752) (lf 1794139) (lf 1794139)) (node (lf 16577781943) (lf 111061680865316) (lf 16577781943) (lf 16577781943))) (node (node (lf 15944596496389) (lf 13087801408) (lf 15944596496389) (lf 15944596496389)) (node (lf 1126003273486450842) (lf 9297978760649094119464) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 942181) (lf 6051162634893771505672) (lf 942181) (lf 942181)) (node (lf 9335178535360133824700) (lf 115460666966066) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 103914386186381) (lf 1008885487810838544) (lf 103914386186381) (lf 103914386186381)) (node (lf 118211393151111) (lf 123157516910646) (lf 118211393151111) (lf 118211393151111)) (node (lf 66528037642341) (lf 8117414143935113560072) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424537) (lf 8707773033276978577468) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1122313) (lf 3408207) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 900822184887795736) (lf 1384489) (lf 1384489)) (node (lf 133605361361107) (lf 1135002771931398190) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846332147) (lf 90169885884436) (lf 16846332147) (lf 16846332147))) (node (node (lf 1140973579) (lf 3539325) (lf 1140973579) (lf 1140973579)) (node (lf 2007189) (lf 7896071240443822080028) (lf 2007189) (lf 2007189)) (node (lf 1126020867820241050) (lf 1008916274136842312) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 16712114409) (lf 8707745998485074772004) (lf 16712114409) (lf 16712114409))) (node (node (lf 3691175955) (lf 16644595832) (lf 3691175955) (lf 3691175955)) (node (lf 16980123837) (lf 900812289551695912) (lf 16980123837) (lf 16980123837)) (node (lf 1990851) (lf 6936642379230459625480) (lf 1990851) (lf 1990851)) (node (lf 8658067577) (lf 120959433146436) (lf 8658067577) (lf 8658067577))) (node (node (lf 270363) (lf 9664299024) (lf 270363) (lf 270363)) (node (lf 110514274869385) (lf 116561118134336) (lf 110514274869385) (lf 110514274869385)) (node (lf 1117020816129425576) (lf 8560199052099731406856) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3178789) (lf 120959433146436) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597575) (lf 3227955) (lf 129755928952906) (lf 1597575)) (node (lf 4362346521) (lf 1116971880478769168) (lf 4362346521) (lf 4362346521)) (node (lf 1053962173196812426) (lf 15033172044) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 9224444023324234301610) (lf 8707529812508821061644) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 110512261177481) (lf 3318163) (lf 110512261177481) (lf 110512261177481)) (node (lf 102816082649227) (lf 1135043453861691416) (lf 102816082649227) (lf 102816082649227)) (node (lf 121510330785989) (lf 927843783054819386) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712114419) (lf 7748515297854340235284) (lf 16712114419) (lf 16712114419))) (node (node (lf 1224996691971784716) (lf 105564055535640) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1581239) (lf 8265123215508996046876) (lf 1581239) (lf 1581239)) (node (lf 51132995575837) (lf 1008923970718318668) (lf 51132995575837) (lf 51132995575837)) (node (lf 70926889558125) (lf 115459861659686) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 6107389979) (lf 105564055928896) (lf 6107389979) (lf 6107389979)) (node (lf 1613893) (lf 8043735271623384268840) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 6936741458422261956616) (lf 15906676933) (lf 15906676933)) (node (lf 3219847) (lf 127558113624156) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 3277117) (lf 9003074085033454960744) (lf 4630683653)) (node (lf 1351843) (lf 1116978477548142616) (lf 1351843) (lf 1351843)) (node (lf 1504245711217672206) (lf 123159932829786) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 16913375466) (lf 1146892) (lf 16913375466) (lf 16913375466))) (node (node (lf 11476787339) (lf 3244397) (lf 11476787339) (lf 11476787339)) (node (lf 96218677297294) (lf 102265050841116) (lf 96218677297294) (lf 96218677297294)) (node (lf 1540278906820018198) (lf 9150485886046581620800) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 8121147447) (lf 134150351650836) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 1134996726765027356) (lf 12013707411) (lf 12013707411)) (node (lf 67623924949035) (lf 11275206696) (lf 67623924949035) (lf 67623924949035)) (node (lf 1135028616763703452) (lf 1135023662652325972) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 141304224719037) (lf 129753781469226) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 33537319477269) (lf 116559172206676) (lf 33537319477269) (lf 33537319477269)) (node (lf 1630279) (lf 105564793733166) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 134149546344456) (lf 15638257831) (lf 15638257831)) (node (lf 3293453) (lf 120958225186866) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4765048839) (lf 3211591) (lf 4765048839) (lf 4765048839)) (node (lf 56628540137479) (lf 14227767320) (lf 56628540137479) (lf 56628540137479)) (node (lf 15034024080) (lf 7822320302841473335342) (lf 15034024080) (lf 15034024080)) (node (lf 62129856946281) (lf 108861046964236) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9887797112474236461066) (lf 3375481) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1548467) (lf 9297942725255005323292) (lf 1548467) (lf 1548467)) (node (lf 12765561280206010400794) (lf 9150548936441364922432) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 66528440393833) (lf 129753378816036) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10182981046450943836164) (lf 1597516) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35738222026781) (lf 8264979106917989695528) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892581) (lf 7231754255613330292744) (lf 1892581) (lf 1892581)) (node (lf 1007735) (lf 129754318340146) (lf 1007735) (lf 1007735))) (node (node (lf 103914654638221) (lf 6420169578360718196752) (lf 103914654638221) (lf 103914654638221)) (node (lf 8486466154191170060422) (lf 105565599039546) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129453998121) (lf 7453367386077380771848) (lf 62129453998121) (lf 62129453998121)) (node (lf 3244315) (lf 129754989428796) (lf 3244315) (lf 3244315)))) (node (node (node (lf 40133852209159) (lf 3539279) (lf 40133852209159) (lf 40133852209159)) (node (lf 57727112224777) (lf 927847081589604376) (lf 57727112224777) (lf 57727112224777)) (node (lf 8929206034056162730178) (lf 7822284278442500816950) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846315731) (lf 91269397528596) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301723147) (lf 3441023) (lf 5301723147) (lf 5301723147)) (node (lf 1098981675118133396) (lf 9150449837458353291292) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 53332555817045) (lf 7822347338732888768584) (lf 53332555817045) (lf 53332555817045)) (node (lf 8389615731) (lf 8117477209723059650596) (lf 8389615731) (lf 8389615731))) (node (node (lf 14429642899) (lf 107214061273134) (lf 14429642899) (lf 14429642899)) (node (lf 1581121) (lf 8265042157312772997160) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 7748299118475156291592) (lf 1876069) (lf 1876069)) (node (lf 8658034801) (lf 115462009143366) (lf 8658034801) (lf 8658034801))) (node (node (lf 221199) (lf 123154966773776) (lf 221199) (lf 221199)) (node (lf 13490495625) (lf 12885819456) (lf 13490495625) (lf 13490495625)) (node (lf 1117020815994978472) (lf 9002956938666584981512) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3309861) (lf 8560280149878373056580) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p34754 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xea28ccc0170aca03ca8cbc7890a9146562988552a3273a347b381c11c8146468c8849509223a828c8ceb3093a3fc28c7c70b0a5e1d4a241c39d0905463611f8047229e157c079518b84320d7c8c4c19903953fce24a8ff2a30f06c40838210a30b1e0428a91732307086c45681cb0fd3213c3f45161844e4582270c19f0e0a118c27051818e1a0d528bfc2a106a945f602483baa2f716fc2fd51799ff23aec24c9030a2ef1e042a486e122eb2294470c8e311c145ce10d85150a9145be8b79173038a071c6aa51739b0607046b451718b7e17da8b7cd771aba070c6eb51278b4e449a817c81d10a1400e7619003092640ba8b6c7690eda1d3a8b5c38f007e057489483a889071a0c2415169873a0e5c25b515fa2be2b4a8b3c6d507a2134a8b2c6d509a53e567be8e9309263e52241c14b0905458e202844507c145863c4854921920e1a8afcc0106be2fb28aec56d003e09ca40bc841102d456e02a83bca2b305042425157a29a453a8aac04502de454e00d80a0a2a30b74015829f035e0d628a7c06704e545362e385c30ee50b3611e82cca297124c6f15149873a050424151478e1a0d5a8a2c39d0905450e2d080f28f6b22ec44f87b48f5709042df826e8ce303ec15c45b58b6a19c4182855d04c61eac45a51418e1a0d6289fc1a703e144f630e80c7055544ee29a845ea27316142f25137858244d632c86550af90e961c783a4a02308ec057829c9cc7101422583e09cb339647fc83e91fd139661f583e72021395672a8e631cb210947394e639caa398c2118e5c9ccf0fac2c283a89cc710a472ace671cc610bc72a51338ef21caa800c42b084e4002898c03b225944be11d80b5053944b62c583aa90b3227c42c508b826a00f424a9091211605723e8c89f0fa144ae1c784310386425485d912990b61f4e42087d2a24f015407951258ad215ac38c51238ac2158c38c505b8b92416a890d033084a10b47fb90431cd5447e3ca82330719447632680fb056d231e3bc87010c5a142c396866511e223cc463437986f2446e3c7838ca2331df41c251178f0a152a88ac3a70c5a178a889c5890e4a18d2888c58d0c1208ec05790a30536443e40787f6a21b20743e6510ba1ca1e2c3b951098de21be43b95107816a0a6a40ec8eb1039441660f862d1895440e88185910b1a4022881cef70b123be2880ced304f23c7287fc14b090d43f63d98852a1f7166c07950f9806a0e9a87bc39900da045c1f050f5861e416a879c59b21e3013407950ef817a106a876c1a9034a106a875c6430056068c108481991f62062874c54b0392439e45187e391e61f8a83dd07b10e9439638487070af9438e2828c1c84af185432e40f3847e095a077c0ef002203ca138c24104e1438605e841ca0b7090482d50df8c32107420c80230e1e15f286ec5970dee17da86dc1ff023d4366385852f0ea9435e0cd84e2a1ab193433350d38c9a096c15c50d1817a107a23bc70f08ee13da867c595219b184431e50cba18e152c864c84b115322ac45450c7844e0e22862c04b027a00aa861c705033e0d0a860c5330aa542fe02983b8a17b1aa43a941f5821608bc09741f383e608140fa50a78aba429c31a50bb893a04cc0af424f8b0e093a85cc5b700be0f2a85bc279216b0934859c08f11db1fe43d9c8ed0f6542c60db853ea15f06dc26b871b0a7d42b645f87faa157223447d87d4a1531d3431f50a7917a23ac45750a58e46126c34d50a3846e00e412850a1846e094284fc6090c6142760e981db0421426e1d3863510aa22fe46e88bea1331c9434d47a58f4a235c34d486f90de23ac3fb5097804a00441dc50958b1e00fc24e83aa8aef15dc2b183bca127125409a815ea1231644128508f8db20614268508d82be422e3fe87cf91861f3a3f6c203113223cc3f646f390de23ac3dc46ed8dda1bcc3b95089809e0ee2843c1750d7a42160c990838dd241e63ed88ab11cd20260b986bf061a1ba441288fb11bd02a638584f6814f02a400780a68c6f0e6c40446338b7e0a3418a806f04e5155631b85550c65202630e80c70839001e38a8354800b001c0028808827b04f409d8210a0ef00cc08d907920ee3b62840c4cb0db541de0189077005a169c1cb83bd01e605ac7455077806a00c41798e829007179483b88028eb3196c22747578eae1d9c3ac507f80e200aa404c66f05991eae3d5880890c7227c431507d8eca199c47c907b91f6231242ec8eb10dd1e6e3cd885ca0f300bc71f5073800e0014839507791d622da257c397095d203e475880ea0eb10a47bb48878f4a221a45cc5af07911e7e3cf88b8a0e70cdc33782ce90431e94410485f8f3e217a838c63520df21bc47588bc900b23b4402506d8b320e5c1fe83b8895f168c25783bca0d71dfc37250698f060e1a40fc8eb1005204640f88dd1021419e0919065914e1f1e46687c68c8705fc0c1802a8c7f190c2b0863ea0c706040be802aa0c31c2c82fc1a909ed417607d8120a0b701cc139505984560e3282bc093013200aa82ac207041607c2829c1a50352107a828c4331f8d413e0ea81dd04214136104820d03e1412e1f283eb1bd9093611b824ca0931d9c823c1a706ad4116035806f0421410e02783bc9aaf355c821802f00663842821cd571ade00e46aa4d57806200dc01e8d56a0834104737843120654106219842f1cd5) (ReplayFast.packedGroup 6 0x49c62048651088119f633e8772a4df194415b526d8bca49ae3cf87f8a4d31fdc33787f2a4cf414c2275265909622a42a65263a4c610c42158f70a4c73ddc930c4271f11497e38a8358a4bb1c2c2938754a4b703ec3269156a4b306641af81cca4af0d9488c525581f6047a929c8a711961f1c450881901f6193486a867104fa0482928c76f06b1493e0cc924d8e060d12925c613054d49263be9247870e1cb4922c8d71089490e44784c2a483022409047bb8f3e1eea91fd1e50cc948f62a691b9032548ee02783b6a4371e1c90d5239857e0b1432a82aaa46f07fc90f52359002216a919d0650a9948c62938552a45f1c1420484e2a45b0e148f18192a457041422152298e2e13ea913c159031d489627d84f908e215028fcc64b23f1488e07e844307d2199a910c0fb243f0e1c901811ea43b193490dd207215b47a433248f78c5a1de4291819b0e02102439690ad09c51fa639687e911ed48660cf87050689436e86d81cca42f167c1da521582ea064a909c1a909f148463258440a41f17241ef520d8336143c905c70109c542b642088f48ebb42b431a466983661c5c27c46638cd21d7433152098436152a903c219240b1e1c1c352038f92212a900c47120c147fe08582c2a3fb14d48f051fb8f120e1a8fcc0fd088147de3e38120a3eb232c33351f3817a03c28f8c1cd21ce152a8f7c70b09f147b632583c1088547ae1c391e9909a23428f3c2310aa547968ee854ca3c71f6c42551e1845a154a1f7c3c107dd477e3258666a3bb22a446751dba2a204828ecc65b0585475e32882b89f2b46447ca51d58b320ed28e9c12122a2199a8e8c8c30f45473e2a4872d239b235c45151cb84fa3b7240bc8170fe147263fa88a0a38f018c0328210a36f1e9c3f751b58b2a17da833d067238546ae10188b0a2c7035c3168779042e455e08f866522a31f2c468513180320282896c58f235544ae38090d6a22b03f409051079da6163c77050f98ef643a628d8548a1bf232c3324839907222b285ecdbd0b1636ba85dc581222942de1229150a14b0e6c8b1509b871e426a848c241236d422e12091b48b6b08e42da505d8482455a800c21b21d1399e01990b6920b1e042a449038b124292480c591213123fe216900091fb10cc89848fb806a399a47cc237211523ce1c7912c91e30e3c87c48eb807e44aa471c60b220d22e61c888b891bb00f484848cd8b224282127c237049d22ae1cd90de913f00fc85d489b8f1642f2124c23704910a7611d829c853708ec14d484f844641721e3c391078d0f2e1c883ca84c708e4131426184720982207c393081d092e11b824a859f08f416742cb847a0b2a1d3c38f074d0eae1c783aa88db0e5423643c987220f22235c39508d51f7e42787de909b213c4264839909e20e2417c84f105d1f7642787dc8f97213c3e542039156080a3f3c8ab0fcd21f6455887c908322ac44d47c991561f223edc8ab0fb50036420800c9003210440047c190821f023dbc8410f6d1e9e44f87a68f7f227c3df4889913e22223d4c8cd0f51232e46688ca90f7233443d486b919a21aa40dc8cd1035223e471888e90d3238c43448d791e623c244cc8f3113121ce4798872906723cc41947f591f61fd23d6c8fb0f59225e47d8896911b23ec446487591f621d2418c8fb1061209647d88249187230c46b483f918620fa0d0c8dd034121c646e8870907b237441e47bd91ba1ef23f9c8eb0fe51e664758798910323ac440476592021d9245ac9050ec922ce47e87649163240c3b248af91fe1d923fac8f90ec91576458855c8fe722bc2ae47f1916a15723f7c8b30ab9080e3f982028fd71fc410147df8fea080a3d7c7ef04051eb63f5820283431f7c0d040618f5a01823d4c7af00c100363d4800c8f4f1e9c00647a38f4600323d0c7a100191e763ce800c8f331e640064251846e162412851c580a612ac1de441187261042237c39508dd468e1cb91a2a32f089c8cb518d850e46328bec39722f9453e120914ea0870e5c821515b872e456a8acc39d22b143d62e490f4a387089488b50c78f12431a897c60b225d43b61cd90eca1df0e6c87750ff8d0643fa868c39b21a142561c79094a383163485150c1845a4302870c39b21c142e61c890b88aef013c2bb50bf872e42fa844c397211141862979060854b090c15242a984860aa2153c243054d0eee1cb83ba87730e5c1dc43b7872e0eda1dec39707790ed61cb83b488430e6c210441b8736106a20cc39b083111fe1ce847e84e70904139426f848209ba13ac24104e90aae12182aa890f0e742434481873a1202136c24104d90f7e1cc83de85bb091416e42ad84860ab21f0c39907c10f761cc83dc87b30e641ec43db87320f6a20ec39b0839107e1cd841e890b0e7424250538736414a8cfc399233d45762d090f0a27b090c89e457b8af645721bcc22b06f146fe027906c8c67090431944af80a612ba8dec133059a44340af51bb831e46e645287d791c61f5a8dbc26d04e6170c16151b5a0b609cc2df8404a36713a410851b1807e0ea28d7c15f22520ea2406c8e31019224e45588929053238c41451ad80d608428d5c69923530ea48d3c85911b1202e40c880aa34b1f4446c51a38b3e0ef28d0c06700e6101215ec773057a08428cfc0730b920f828cec2450e1a1c1c16e519b8226043c01543a9871e)) (q (ReplayFast.packedGroup 6 0x36ea862c0bb0486431294fc0bb01e144168828c46a3e3086c0cd850523e1062e195818aa31b05cc463c6bf0619062e0c581f5118e1e4c085876b058a019c3ca877525f24bdc18f8a93229e157c2b4918d08a618e431b8c47183e441455b527d84860a7c94f8356a31b0c7c12c918ca4eb176c5d8523d8bc220228c6cc49181e29946238bd70bb620228bcd179188a141456a51798a06146c566513f8bba477a26ac18509a944861108192a1f31af43724ec182e634d272ac569055538760d181ea828b05240a282108317231c1c5818a956f407c54bd2751cdd2a563168c5095270ffc02480a491ff29ac3168a668317062c0fa810b118e1dac16280670f2a1e4c3b38769045e4be497b831f229e416c2b488ff153e2a5c5498ec115292a5e29e8a96953f2a7c0d9821106ae050c0c3847109992a7e89e82ab0042030c8c392c109f52a5e08582c5229e15ac2b4905b0af618fc03380771c3a44f4155844f0186116410883ff02e234d454f48ff82160b148a7856911fe13f455b8a970a2e146c51b4a97952e14645204e1d8486042c14f90f904220d5c0a182e305ca42dc02484ba91ff042c162914f0ad615a482d857b0c7e019c12188ff053e3b0487c821106ae050c17290b70092395470e814f097543e60d581b30056107c04d9023889e1162760c1a71525395629e81b304220d5c0a182e305ca42dc0c3804908e212da70ece55014a01140248e1c9cab0ffc04d8e1d02ca00aa47fd13d0556113c01080c308b208441ff8187099a11c4549853d0c7e296c53588ff14cd387670e8ec11d4610cc52d4a9382d607aa0c5c8c725ee07d43c98e5502161dac16287950eea08bc97c807715260dd418f914f0ad22adc27e8539035207ac108814f02e2062c8118a68a07b17747d250238c7e296c5358a4314ce17746a0c62d206d062e110854b2372062a55bc1f1227e2a560d282aa952707d479988c725ee18fc3c98e550f2a1dd4117810b25f201dc2a08ab7227a1874063841f036608446a881711526350468d8a9524fa2c42549cd351526350651c90411fed2ade0fa8f33118e1e543c992f71a822ada799c3ff254d350697b88c70f2a150431f81f50f263954085876b058a019c3b38077045e0e2c18f8d51231a15ec8a7905b1a82157c2b5844f02e21adc22c821105fe026c0a390b69cab100c2fe4d51827a01140b74ab78a8218fc54fcd2718452a760e18ac49473145c28c85111639231e117810b03ea4be403b92f7071a0d741ba836b05e20bbc176831f065a44f446382c50af6019c8a7905b0abe15a42df85c705560044052845707fe18ec54f8541147235446a08171230e134c54e8ab71caa145c47f4e55952632360b98175191935466938d2d1a362a54588878524f9350669a8d2715272a3c6a08a92953f12ec25b853d09ce453251cc5411a4e28e469448c7a27a090c03b810b0ee2191432d82bb0c2e196491c80110032008401280c3014a084422b83ff07f6100c0b881870c7e16a4266857d08e611ec2a08a9f118e28e4693d2631ca928e66938b8f1472345a463c63f153a2adc69a88c70a3623fc5478d41949228e62ee917891ff395431688ff2045231e51c88c7146d34d63c08caf844248f255bcad50f0230dc93e8515152e448480d4a9d8f022adc54e8b2724fa34fa55bccaf156e2b42657c7030e0232ba55bc21b21f2228c46b851b0f021cac3488c32953f18fc69a8c4d0a821e1455b8b29153e49f46a04ab7a59a4ad46a391cf1e6640f4785821b04f62ada6a3c62d184534d669a8d4d1aa2351c59088f71a514be616182bf0cb20cac18f914ea5ef0ddc94552f5863e4244979c00f003203c2978c1a706de07aa977c1a704214bb60d38358a5d7022494652b982f64ae2974c0bb2505214e42983a6a507184c154437386e64a0a8fdc22723f54b9e0d39146a5cb088c88e87871032210c1c450df8a4618b43bc821b21f2437c8e75287842e1de406b925a8bff1fd494345fd8bfa157c2ff50db842e1f243f390daa5c7035c10b90f925c3419408f52df87be113a3f5c7eb023d4b76112923302414b6e23884d084c7016c13152bf8cb64afa96cc2bf041e0c7296bc08903254b563ca8552a5a7186c15552d1843643e2967c62d0fd14b369668b210a4634a2966c51b0a2e2c42965c04501454b2622092c790f6229a962c18509a54b0e41788b4a39f1dec8e752c188e2061a95fc11705894af60d381eea577080409052b98d8e0c2a921d24310f14ade3ef887ea56b1c0c3808cb08fd3066438187e90399437e453876121bd4ace238908ea3b3045c8ec52b181ba4abe3e0885a90a717943cf8852a55b013c8d152ab808a471c01552a99fc23a6c24e8fc8a39b47342a452a780920eda952c7d72547211c1c452a18b8a0f7a93ec21b02b249f48b9529f828600aa94ec88f114907260ac81c8a53722644515299870e073494bc7e710954a5607e811ea52748d41d4525b8c5a496a16dc26b05b600aa8fec78d23f94a460d181a520ad43ae07390eaa49b0664926528f83460694015524d86c64932946c17303254a2e117911a8fd71f1c3f55289913221da943c8c50cc94a162ef808b23a54a0e0d39140a503068c0b181eea4ff153493ed1b9032949ee3b4876d0ea949e631a88c18f82230293bce411c76108c71e5275884e3dea939c6d10ee5) (q (ReplayFast.packedGroup 6 0x4e2e099803f02ba4434166538987f217d29c3c021002603b29c2c01901d94cb6021932ca707008407853818b2a17d284cc4950cda42628abc62d22ad4dfe2d785e2a6fb093491a83a6a6f7078c07853798ae20ab29bbc5950c794dd601a83a921fa023a3f7c8630fdd21863d28860902f182c40b912ea6e703443cc5371801e03ca999c2a726660a923d7c8290f5d4dbe2b48638a6db1aac31f536b90f622429b4c6b30c7d4d9e2ce86b70ae218e29b2c55f26c715a431e536182ea43e49afd079031d4d7630890e0a6b7215c33788c30d314d66272847ea273010412687f90f3e44e29abc6270fe54d56949824ca6a718943f95351815e03729a7c43d11714d3630e80c705594d2e30487f2a693182c20753478ad210729a2c88710c149b62c3926d049d4d0e019824ea6830d0c897533f820a080a99ec43d0236116a99dc7f70ffe1e643e880d102bd4ce63d387fea66f17240398274a66b106420d93338ad24cc600c8274a65f16641fe90bea65b028c00c80eaa6574a5c0e553298b324712993c0b10ffe1efc0705325888a18da991c4e521a14c8603483dea62f168c98b531f905a1f6c0c7531d8ffa230c34a531b86f62b0298cc6790d6d4c5e2549042a62b052c34182dca627184431c531180920ee2987c249261b1ef406e530b815e0382984c337260f182480847bd8f7a1fea982c0bb05490f2e1f485af00ba0f2a8bec5a322f944e61f285af22714c0e2de83dea60319cc09c846ca5ff428434c92fd91861ff2200c04908020ee297dc66f0d314be6033826ca5eb193433252cf8e061fd2964c8251085487e3c38223243d22d642688b4a58348d4126468184860904160467d8d0219f295ac7030e5949f606b8217039941fe2d19088a07b1af43704fe38f021b9272ac6bd02ea130a476c22501fa4b242a64091812223b41264d4b8422051483f4d4782ea1e0469bc221031e1f5c452854c990f06cc38b84f698f7041c084802a988714cc5abc79123c12d56901838896a306643818342969b1b5c18e4ae7844a4a5251fc2250a991e4e363817b0619062e117810b03161e4c16182bf0ed60e341ba832b25e928f60ba86bd09811e4e51f879325ee28f48824a3f947e28f6117810b031602ec960832b147928fe3c98c47045e042c0c580bb25820cac18f8a3f15ce447a51fc793065a31241958793167a062c117832d01760cac08592c1063e17745aa82ab147e4bdc31f903c947f042c117863325de28fa573c37506d64ad251ed11f06ea0dac18f92b48f270cb41958793147a290a54fc8010fe128f6196879325ee28f454f8b4d14d52b86164868705fd2a7e196879314cd28f651e81b7063e08bc085818b01764b0419592f7153d28fe2df8c86947b0c7c117832d0f26042c0c580bb25820cac97b8ae115ce0e341ba836b147e290451e82ab0bba2d445aac5610c2645c47d24ae7871629ac05d822f15ce28f454f8b518c5a28da573c0bb0216039c31f8b57034e0aac534856122e22b9c5338b4d8c5a296a573cfa50bba299a570c32d0f260cac52147e986c61fa254fc0f10c7e003c021804d1dbe09cc6de827f0b7e3e923c9cb51169a2a7c3c9877b044208bc085818b01764b0415d82590656032c569851b15c20dac1c68767063e416c5ed81731846146c96888a5114620a44398439080e113c1848c2d059210241ab81b318852b865738ae096a32d3454f8793045e042c0c580bb25820cac97b80e706ea18fc1c6831f16ae076461185171f412d3654f87931a8e3132573cbed06c62b4a570cbed0fd22b4a54fcb510f261dec110822f0216062c05d92c104b20cac14c80cb063e2b94570836b153d2b961108d4a95c31dec5708b4d169e2a8c5aa851706c64b3a570cae115ca34dc573836318f534de2ee8d3695cb31e41b18ae49a6f1dec28b862d0a922d4e45288a711c2232c69b86e895c32d4c2ee8e5515ca2b8428b862d0e06473a72ac77b0a36152445288a11146238441888d70dd2493c3af8c790c5a1cb25a9c77b15ce31ec28d924f1072152254fc22f071a1d9c3b4810b031602ec960832b063e416c5a887930ef6088412c92f71caa003c13985690b7e15344528829231a2f64110877b0a9a229c46588a511c2150c59685dd16a6150454f853c9cab062c05d8b5101e12d4e37586e916a634de3b1866096a71c943918fe296a31e4c3bd8221045e042c0c580bb25820aec12c832b01ce0dd41c6831f20b6153445288a11052238444b918d17b22d5c0cb81a30352069c0e9913d0556113c2b0857121e20b7417f86870dd617745a98b4d169e2d44281922e96af15ec3b39045042209cc93e8e548f2708bc085818b01764b0412c832b25ee4bec3c98375071a0c7c19687671a6e2d5a6a5c54d231a20be41788ac9a6f08842a688a5105246345ee4b578c7e08846988d53152a04a45ab84531a6e4be431b88cf1f1a22a4204854b1a9613f490952fba5ee1e143c0832d1aa51e4e117810b031602ec9608259063e1e4a960c2c50ed60e341b592388f270cac085822f25820e343b582c50f26062c05d92f702522d5c078800f009e422a97ccd531a6e34c454a92cd8c9619925abc5fd16ad4b06195818b0176042c1b59239256b0aac2b48c8784e6003c0784b5796ae2ee46878d530bbe4ad25abc2210a9a2294414918d16ae321c2f092b5811a) (ReplayFast.packedGroup 6 0xf1446e85690fee1e640588df9270237da327c3af001e15a425e83df009237b20bcc2370476365c3098d8880c3012402a8061046e3652030c5890c0219b41ca864f0fe60184016858927c609742b4866d075e12240248055001e0e5442e888108de11b425e83df02f21aec3cc83c51b2237ac2e8c8dd0ffe1efc2e846bb8162364c6e28dd11b4637ac43883470786034464e417990ba430c382819f106e21040bc87990162364c27181c310e105e60bc83c51b2237ac438840f037a040c1014061805a16249f186010cda12241ca823b0d7601843f946bb8476193e3fb88dd0dbd0186057823b101e4044030829a84bb193c36f4061872a22043cc846f08da05e4080825d078a430c41980608c9f1d94164802d00a60124244861d0c2218043368395046e164436190a1026a04dc3fb87fd1b0a35c440787f31186240488890110d361a6432787030eee1aec459883306851d9602480530dbe1b0c09c81351ae91b0e2448591001e00b402483af0cda184430e90a10ffa230c34c869b0eee08dc30083950fee1fcc440856908de11b425e870107be22246d286c3046e02bc88887990c9e05e4080825d078a1ea43b248899b5237cc05783c50f3122161678811260d220e2de83dc90e342348e0485f87be35ea318c631105701240298d808c6311ac31886de904f1c2c27944d989b23452318c02d046e18c484987cf0ffa2372318c6310092070c7004631846e00b431888dc9037184c31e46318b22125433681350c6120560e0908d21411e9e308841c8dbf012402a8d948c631fdc3ff87fd11021f44461846f212642bc34d4627855215a413845d58c3a107a235c0491c0d0ec640091c080fb013c024805500a6168c2cf83b1076616640048011005a11ac03e45d1881e4cf4156446b892a3e72156c0b1085a037203ecebb1b0215fc70d807d0ac215fc73d82ad1d5911a629c81a90a810ab620e827f049a1fdc3cd843d0b5a1114754407d80fa3af20c4c27f268501f673d842d016209fc12687f70ffe21743df840f267a0372004c02d0022003c9e38189055a384c75e85610afe157c73d827f049a1fdc3cd800900fa3ac420e8445087a16b4755407d84fe09343fd88bf0ffe1efc3fb885d046e0e540588607085a01f423584690821002613f824d0ff622fc3fb8237072a19b40048ead08d7181c21687f30c62174467840098cda09fc12687f711021e6c20f841d09ae10f4237846b001212f41ef93c91d51103e058860727950ab62b0857f1b0a35bc6c38d550cda47043fb87ff0ffa22043df88c30d36240438d87231aee360c16f8d75273a135c20f853f1afa06dc058842d01c106262b0857f0abe00b4008800f1e1206246ca866d026a0e5411b82ad1ada4f14236846f097a135c1ef841f1ac2358c2d7860709b215746b488c30f9e1a6c849871b21610ab6702866d026a47043fb87ff0ffa22043e888c308de424c34d890309ae06dc38d853f1c01062633681350ac215fc1ca93d12676062411b827f049a1fdc3ff87fd11021f443df88c308de424c34d84d7036e070c38d841f0a7e40cc03e901a831319b409a85610afe157c1ca8f07055a08f40c487d11112424c9f083e900ba33c406887a6855b15842af82ad1106221442f8871081e10b4772841d088a10f477185ad8b5e0fa402e83c8881f157c67883e91dc60f749dc843d1dca02c4303840e855b11b423784bd09ae0f7c20f8ee327b63b920c4c1890f9a22049ef418991b219b434c86df1e0e1a6c38e93e3026a0e54849815d037206249ee88871dce208c11e82cd059e0ab42ea85e10aba189c67842ad866a201c2d685b100b609842ae82af0c120ab476645ad902a0c34413882b1066206c1a28609015e157414d87a30b5a040415c53e3a132070446c87d121254f8623684bd07be3bea99dc55f0afe4cec2b093df11161f4c84981c105be3ba29efc66d026a4f76236846f097a135c1ef841f1e0e3bf477d93db885a0fa4678533b826a0e5411b827f267609329e8c66d026a389c13f824d0fee1ffc3fe88810fa2230c23790930d36135c0db871b0a1e4f429ecc30f04e54f5e3868750a7ab16c413153d384fe38829e8c53f1cd53c267848e70a79f16bc1f485e4a79b11541ee4f099e1240ea402c8050f393c2670381350afe00b41ca8f09046e09fc12687f70ffe1efc9e6807d816210b43cc80dd00fa33c29e6cc0907d240849dc9014a79710b420753c987d222e299dc7ff0fa2057499d807f18114cee99d8c18a78f3aec81c81350afe00b433690371e0a08dc9e288dd08de1ffc3fe84d70fa2230c849869b120606dc38d853f20614f1611b888b2787200446e53c18fa605729dfc433074d4ef63b6876927771ac43a844d58db213529dcc5610abe11141ee8019083941c60588607085a41c4207483da1420d9c41e87faa76f00e40198d5ea76b04e416793a721414ece01e833702660a74409880f10421fdc167855721414ec640287f8a75f13948ac53ad91864eae167889f06c61a6a9d4c5910cde093416693a7903a1fda9d2d2570f5a210a9d1c21925314e861d5885b100242829cec13927394e7e2c9804121414e76339846ea67f4cfc458539b884a181c31a539980160b3a9cbc7830dca0e249cac84d11d14e4e40e883aa72321341c4538f8f060e225f7c36517dd4e362b085710d6d)))) (q (q (ReplayFast.packedGroup 6 0x2e40eb80f0a85b365477883e71df550ae02e937490cf0f041f784c3111a219a964d18d25920e126c7c0311b1d0b363378133059a40bc1d4522d843e48b2a14c8df11d22094426830d03f20e12a0ec21f2839509e05d82bea84b0f042615423844e5072a10c53701dd3bce779941f841e04baa0ec78924ca47eaa0dc5310e9d5066299845ca82f051424354158ed61dc437d4eff9bd61532779c5610abe4ffc097936f02161972777c6bf0dd1038e0718ef308523bba071c425085e3bfa06fc0e30006037a87ec03521f9504e20180a6a1fb023c87e88f0a82302ac06e540f968618b459a540d97fe300c3168bf2a8171dfc35f86610dd2502647088c8a80f042c15f5405914e232c3304e4f85761972726cb3116860d845974e259c9e10947264e239c4a3bbc2168e229c4b10cc2128e249ca7109c7295403817603b2a00cc2517c60d845f953ff840a083409750a386b24bb40d780f08f6300d41f5805b21461ec404753fd8252010c07653fb845207aa9fcc44721c14fde337912ca7eb01a41ee53f38cde04cc16753eb8ac2157c9f553f185c20d5a9f7c229025d4fb60999262a7d70aec138801905514f8e3b7835506ae0aec06182a89be712546f953b58ce64ed2438c03910e1205e1c98816a4ff088493f42db848a0b6a84dc58b2135205601c881488d71ddc23553d58b124f8a89cc58522714bae10e92eaa43b1e1c90e5221844648829e2c5b927893f2e10d8fcaa38708948e153418b264d0294cc50525314e6e01c824c91bb08dc46e531b8b164e6a938c377263548be0829270833f067c9175255844649521d3c593074d4ede13e93d4a4af01049db4b5186c62d428bfc21924ad1c5638a917ea7d31e348ca48fd871e23f247dc38f11f54e76023939c874f01041d350af8b0a42ba9f3c04f23e54f962c98499268149be24a926e853702bc304829aa7c3139420f53dfa4720a92962c6d925894f762dc85bb0ee510062cc8400a7b71664844505f8a5a417a9e8c6bf06154f2e05d80b70585417e238905ea7930084009812b03c203aa9e3c07107b5108630a8420a78b18342ca857ca78717041ee53c18ee2060c26993ad80da08429d0c323065e09ba846c13321194e7614990faa6df04341084fd5843e063a7e5c5050a91273e10c8223043e273a7e3cfc7085e10947ea4fc79f9610a47e353558c3a031c297841ea447192c07e884b10921f2443e88cb24460482970c6530af9470e07d92e123854d2e07e864b08854b5611992d4a6870314276841ea68301049d0533d81760aaa99dc76b0ede1d3a960c78b0df54ade28091c2a533066c93bc21b0399496610c9258a4df00f46f952638cde0b32927c679090d423601e908d0499491e44688dea3e31e048f85245851e0292471c23711ba443c47152378912483e2d19042a29f0a2c8a747b1903e1ec28fac5710ac619028d2c04126a9468e05d82a88f6f1edc43244d98916108c26c515b80b60242886c59f211143fe45b879b2171419e1129066a19708ec2c0934a9ccf016c73350b18b4e456a857c3eb11e1428e2d8805b04fa0982849c6130555406e11387892195404695b84409e1303f496e4ecd80ce0292758c05323453aae8ee86649bef161c8514df38cda35d48494ded84421e042a48deba2ea1ba26e2c17504421dec8dd85488f4b1e9442b4d978abe4dba6c9c59f238936461ff93109b134f0442d410386f61d4207fc0ff02061e626bdc8e10dd135de02092c1075535d68d2869a9ae31d54178874e993b0414937490391de152a480c1350cda46da47cc7870c96088c47ac889071123be8ee8666911347d4424485fa48a1caa42ec00f0abe0ee23e9c66f02660ea4428885b10ae20743e993ac90570e7487f47a98c2210623b2c52301ae085c3bc8365246e4a62396c6bd02ea1e0c1c488470fae223c470819309860fa437446df8e2e06cc1ac46c386ca0d8c53a40058b1e234c46c881d10b200141d446bb8efa1c049234699a4c649da318ce131d0e109c74143478a2e0d1a2e8c073241d11ae2898691068f24148ba86e4837b0dc48a34179a21a0b3a030c6df00c211ac3368631091200b411b859102f220ac40a81bd059217441a388dd0fee1ffc3fe880f11021f44461846f21261a6c34c81b903861ddc380872d11ea23bc42088312682138a2e8c66d075e1224024802d002247043fb888108de135c20f91c10fee217411b85d11be90d1e0de802d02f211ac2c88631091220ac40a8061009200446d282ab068e37520dec17908d618c40de882a8c9f0cd415541bd805a16442448815046e19b402488dd11f21fdc3ff87fd103e207444087d1118611bc23690930d361a640ba81bd03721c043bb86bd1b8e0b3c166908703261f544128831111a1eb43fa8793249e130c15885b304f6097602f826082f3014c024817880c30124029806102f304d46c040618c6211ac12e866d075e1224024805500a600b400780611ade35f411b8591016205e43fb90a082f315a4300839511021fcc3cc846d097a0f1442f40618dbe11ac2c8863100c208f4300866d091200b41ca88dd11f21fdc3ff87fd11021fcc3e888c308da424c34d86990c9e06f43bb85af210d0186024805500c205e436f93c30dbe164402a804900c205e412e86010cda0ebc244802d072a222c46d87f108da1a6436e864f0b5e) (ReplayFast.packedGroup 6 0x176ca4b55818ede1dac9ee95132aff158432e4cb183360664658557d8a46143c691552b8ada54aaabdc76f0ed655aaabccd4d284633a280bc61508393ffe80b83e71ffd55de0868458aaeb02e405b8210aae701b41ee4e598d7a0f0472c84c2a9e702e4a7955718c2e0aa2ab7c519171155b60618210aad7453413a42fb8e9e0bec3aa55698b9a1012ab3c1d301e1559630a90e0aac70fac6b35561809603c4aafc02102dd55763bb85170a9146561189194aab714648b054c98a2a5322aacc1710639555e0cd8202aaab185c15355538032044c91c54758bb651d2aa8c52725a9553e1bb911eaa9b1ddc10a81590d224d7aaa5c53125a9552628c9000a08f0dbc16c9046a9ef1a8c342518582b246126f5d4cd0d7a37aa96cc2430482091496c44d58ee20614a7b84d5073244d41209547848a0c72a7bc6550cb21dc41ce94f7226a090418e487992b625642be44bf90fa212a0c6c3c102ea48ac43c87d710d2223c0c683ed092612faa18c5c1286155162dc85f8aa8700741ee447b88f61a12aa0c21906ca44649ca9508aa7f14d41bd8754aa7b15ac2b8865caa770dd488f5539833e1c14a8c546d842a51b41c24c2f984e30642048c2eaa6f056410f83650a424464a36c84710961f5c3f3946ca6bf05cc35f935ea9671acca595393a7260d9aa8fc1a72a3d54d60d782a8aa670cac59f553182e646ea054c20b015154be118950300960264a26552d899a1294202552b8ae61972a8fc76f06de4bb4a8f81eaaa53118451e5527879a1332a92c60d0c75548e0d3836f05a20d5aa90c6b32095547e30b91a2aa3b45d437355118ede1daca88551b842a152445288a30fae1f8ca36d46d031d040e3b7876b0205546644c88b2aa2f16e42fb551583aa059c63d8210aa2716e42fa50b3806642cc0c455118ea2543e306863ca5c3195c970550d85b20d5aa85cad106ca313aa84c7770d221b92729cfd71ca63f32a83c017004a03c2a82cea11d520f9c6c05503827a05baa78c1a7037952b6a7894acaa030bd43a844738ede1dc423986a50d0953fe2ed8eeea9fb0bbc3a853f185da4fc2a7dc4d1099a060c1ee54f9873a0e6426654f7848a0e74341857c9233245c48c857ca9eb003c00c94f383b203c28ddc22102b246ec8b954f18d7a223446f86e8a9df176c2f08b3ea9db0f8420254eb84860904a0346eb88f614ea373c6eb0eb61b9aa74c6bd0dd1539e239908ea9cb003c13a54e383521212a6dc77b29b5538628b8bf2a9bf1a4439554dd82320842a6dc5170a8949de93b85469123134c44884cca9b302fc15454d797fa2fd45f98bfb04425334963922ea9ab30a460f8be9187e30360cf9289245d301e6028be1180e067c60652b5844205cca644443820a05ec22151cda39a4ad2221c3c10d8e110a657c1730ef632baa69d43127ea0a5aa68c365159d073e0ac81cea99f14bc909535fa6be1b92a66c7810a99532e06b8ac2a99346ec2a354c7830a0c72a62c17b0981530ea0d9238a98314645c854bf80ee0a5a8c1d1830a952ede3c08bb6a4ef439c93b47b780ba0f2c3db808ea97b0ddc31f540b8bb6502aa5dd2f70c7d201e31f874d25a90976403825ca9730de431f548b82e6522a921c20509ed110e9218442a96f146ca5ac36522c152ce29b8752a96314c425d51eda3fa18fa448c17f090921ee0b983c10d8e130c448889510f61f748f681fb032552be1df92c4a95b05d4a5154ab85a206f2a54c2d1037a4f46105831c8f6705cc9e8479d811e1ecc3ce54a795420d7c59744f389f213cc0d69144a94b14646964a8799d22a1c6718ae58f022b92a51c3c10d7a130aa50c7850a99527e0b9818ea93b1e142a2549b86ca2f7272cc20108851e8672c87a09013176c40454058bb65012936c5af24d9526609e8186a92f3394a058c80a92b0d3c10854058f0a50142a65493875a1ad42d45491864209d2a47c789195d52360a38210a10b1afc0b99084a9171e1465754898e3a1fd2a43d4871bf2109c6b65487884a37d2a42c42511e5520e0d981ab090952061908bcea8ff00cc0c483e900ba42caa3ec19320f21b92a3dc4330b6d20263bf8808a8f30104126537d8d6216a22dbc04126f909762db825c904b20941865477a04a39d42139004a8eb40dc73684331ff151ce2048df4a89b51340975471828a1212a37c03926a21ef4126486f9c0a3fec1f3901283ef08c43b5855283a321bc20841cf839e07dc0e853bb8ede1dac9dd4195a23e311a0c8c19503f20642a36c1fd039541661ba9058a8d7035c59a519f893a4d0287bd19f21ee0afaa34c3dd02260afaa33d45300e6196c9e154658356415aa31c78324594e2e337938aa8c301bc139545fa67a02eca2ec36f01e1516e29292d4a8b302f40764f019dee38ac2138f00a8af1afc45a545583660d6a071c0e31e023bdc2118f0aa8a701cc138543780de50daa28c04f01e1420e35f908325d5509e02d90fca837043ca1352c98f06087c964504b8ede1daca0d47a19c06412c6f141a183421e82a27c65b08b1513611884589af70e146bd8846a897430461954498022006405254478d7e05cc8d5544580ce019418e54438f0208842a65441a34209caa1fc425213550f60b98caea87718b456a5439801e50ba403c80710c642e2a1bc31504e550d660a862d180950ce2168440a863112c03983dca85f)) (q (ReplayFast.packedGroup 6 0xd628c2c37106ba461251dd5e514f2212c4548a3b2b0e1e242a65587983e2b3c28f8c309477458453c884b2bca2b3c51d8c48a3e32ff48c2ca5724e22fdc6008bdf033246122a4c35d06e20deca9f8bfd18022ffc3bf85491142229c44b88cb24e22fcc5ef8bfb0e0a47c4ac386649477299451d8c30ab4b45845628a911a2e28ee0ac8a3aab2b29e442488cb109621043f3864522c22b3c62395ef183e30fc5f4870524b2561e21690d6a9af535c600523f844248faa6bcbbf29ae295aabcd01b29ab53545e3551f843e2b8a973d01b188d0baea8f82eb25cd54feac99586aa630d7c5f151b3a11e06148d9551ba2be458462454ff83660b940de53958f064e541c44481828a1202a7bd5f115a1534e00a802301e153365f88459299a0d748b08c0ea99b195c329876f0ed61d449dd86a310f151bea5085db11dd509e2ed8666a32b458442388e129fd41a612a85a89d6b1dbc3b5953e980f55fc1da95810f42304451a9205109621046034ea38ee21704a7d958a9253089c10f892894f357948348a78946b087c10c8a34999b3ad42488ea299273c847ba8db71f3a163ca134c839db23c847ba8db70b26509a592ce3f1f323b6479c858728dd2a1e3b7877129ed093e306824f1642042ca75876f0ed62a1c114837b1906027c09780e701ca18f42b286b10b2a1d4c14b81e504ce2c92641c60d049e2c84543863d06f6196c3b7876b0d621d4c29a8458964b56940154b2184aa18f2571c78707112a6671f8f751f0e3b6421385b78b2616da543cae3049e042c195860d0c4218f419786b10b2a0c84641809f08ae04bc14b821304b22a1c5928c00950f1dbc3b58645153213f43a9835d2bd62a1c3bf86651192233c41488a90a9a2c82641c24f0cb61164127865b15c6042ca2680990126183431e83210d6215942b1876b046256a43b7959f2a060bfca4690b695c7093c8ca8457013e1834085876b065618843b7863d0ac6095419786b10b3e1654190829704b20aec0958ae3190213f4afb87529903191454c8c8119ca33a4ac995fa99031914af98a7895332a64543877f0cca2324467882911521514590ca85231a3202543ca8719052a66af2878320360e2442388491052232caf78a99231a324a571c64529a60d7457195792b622c846728cdb15fe333428c81592a352c86a11921b16412b8eaf58a572a621dfc33288c9119e20a4454918d15c6320410d94ccaa635664a989594abd75794a1183811092232caf795951531534e3b7876b2bd61d4a8cac60d0c7a093c32d84590cb21dac13b857f0ac60954358859f0b2a534c8ca9604a75304cc9d45605825211643b595612b52046c3b7876b0ea60bfc293814b0f42580e7ba8f811f3a36dc02e919126e957fe3a695f785de12eaa59c37b0ede1daca5954979f2e3dd47c384d91f1d093ea4b837b0c1a09dc3b7876b0ee218f42bf856304aa55fc358859f0b2a112c8c787530a6e224423f8f991f3a3dd476c8f811f1e010412783e509224a4a932d265218d525e306863d2afe114c22a832f0656188432295f72bfe0c84a4b95930f0248fc5ff560186e25294b00824525c158061b882d9294957fe5448ce919ca57f611095fb8f0a48faa98cc8315fa54c466c55f99d56151a0e4c215039157deaf286210c8a2c943c183891096212445488cb0cca15346234b258c8a2c9453c5535aa6a2b3aafad1e9240957c61af8beaaa6b0d7c5f454a5a30254d48a34a3b8f0651b451d4b259092232caf995f10f121994a528b2494f3579453c55f39096212445488cb232e57c66a695ef8f0e199253cc3890f0e313251dc8a90fce152453c918b147557b6aba80f0a9ff1e0c5eb8c0f29fe311aaf5c53b2ac21b7caf182feabd329640ac8c08abcf0e641cb8404abcb564c10f82191475578ea4682dcabc30b7417f55df82821a12ac1c6a3226932d63b7876b2b06563c3a84839a5a220e49264b29909a47ea577cb2906c20d945774b2996520d7c65a55dd8ed6154c2938342abb70f9c72b43438c2a111c20c41fd83fa0d0aaecc52b0e9d575e29491e0a72b4e5437355d58b9a3bbaae9c16b03e543a63bb90e8aba3081c2a955cf8a621d4aae6c6a305fd572e2949212ab5b1e0cad655c9862a0a5aae3d39521f1567e3b7876b0a62567a4f0c21f042a2782ae2c2252999570e113854ca35b5234015406f80de46b413a4deb8f0237aaae0c3cd2589052e0a58484ab7f149c3a755bd91c21fd438e86e09af71afc6bd55bb8086028aadcc141096156de00a802301d556d630491b6ab670b5434255b19536508c5445277833249daad7ce7b0072386aad6c77719cd56ae3a391e6ab531d348f351cd8a364732ad3c59d0c71569617f948d82865232a32c1af28c9568e2b785750cb956862828cc6ab3f1acc3a94fd39ca23f4c2138fc8861305cc184559d8b820f82acdc4271d4956663c0878319c535ee3c18d7aab2f042403a50b5806642d2037c06f2af53cbe02e805b1e5d564e1139592ab2b338c9648c92ab27086c1108a32ab233f747e483eb1ba9563e2cb9512aa371e14a8d558da3ce1162ac5c5c107b1507e103941e830304240c08074aaff157cabf4c9999d62bf41b18c98a01f403c81883e91c0143f621290fcab1316c47975587950a085457d4e639cc6170420255858b72170c14b55838b2a544aa4bcce31976) (q (ReplayFast.packedGroup 6 0x3e046db83e91f3151ee225845927863ad49794a47a9fe291c22c51eba8f657ec8f58cbaa8f7342ca118cbc948f191403792f70c42517c523835d06f6543c2cf865b0abe4bcc138844b0f4251eca97cdb71f3209f4790551b85be4f92a7fc06f28be291c3a681f6a3d71e1c51a91eb2bdd51ee5b18b8124362aa2a2fc5b90b2a17e29e0c7712581291e9e084590cb64ba422586570c1a04ac092806f22ba18843b8863d0d62167c3d0943f25e609c496086451b6e3e64790827d148d50fe3b7876b0d621d4c2b385650ac60dcc07380e503ca076417f82110286418c16e53e5863a0cca9e0c76b2b561dbc3b587530a6a149cacf82310c1a049422a863d255a01bc8ae811b0abe15fc2b194711d461e84ab09603261f36dc76c827f1f314b9e1af95f2a4f34b9c5ff52698f0a240a91fcbb122c22dc2543cc8105be0bb454385a922692e0e19982df298d291e5c18b8116fe291c3c0923ea1671aac9604ea387b24f0c75190b309d24f0292cc5e10bbe34b28f8c05b232146b62c08f04a32b0aecab851918b1a42d28c2cffb2076124481550fd848a46b2859d3c31d46006c242506985ca1d420a5c683029532d6057930e992700f46bc4a798b1a093223dc609015e49e406e42eb8b16440a127cf9b1e723e747cc8e3f1f023b647458f590b0208ec3048037072216bc93490a080df0bac04f806f0cb6093c23d952108b111ee175829505d6027c037865b08b204a409695dd051e026404f83b70cb619649fa827715320bee7c08f7507ca3e62175c06f021653ac127876f0ed61dc4175822906f604bc3aa8c8103b2007c01494f904220c840c342eb94f201bca75876b049e1dbc23d85f105d61acca88874f05f60e5c24f913505be2a1a17dc06f0caa196c175876b0ede093c359874f0a56106453c847b07c609dc08d83f91f3636dc7c08f9d1eea3e1c02e858921f90bae53c847b0be20f8c175806f29d6196c32a824f04ee046c3b78cb504a642c417d82890a76501c31b8c930d4644d41ce950727fe13ea649c76f0ed61d44a2f8f9b1eea38fc2198c92996b29e423d85f105d601bca75824f0ede32d43519135073a0e6ca8393ff09f614ec6b84cb594f211ec1fe824f14f20f8c13b8cb51f363e7476c8f751c7e1624a3d4cb588f61dac3b7824f0ea20dc40378655267a0a34a03447b94f201bca75824f2bce35c4640874b05be11ec17695e70ede1dc414b949304ce44d43428473093e398a23dc24f00de53ac53c95e719020bac08d82ed1ae214ecaf38c8105be1d2c1f18277052e099c7cc847b07e636dc7c08ed900ba42ca23dd5e70ede1dc45f08e6308f644d2640c76f0ed61d449dd9582985f38847098e451c7a238c7184be184aa4df253cc2eb289e01ba175c06f021653ac32d824f08ae3ad4a26950705d60bf6358958285d701bc22b824f2a42042c32d944d247635c42938eb525e64f0ca838655046253ac3b5811b0ede1d441b8933d280e0a3483491350ede1dac3a8827705be2a1c24084bd0f4236dc7ba80351b6e3e043db8f9880df0cbc037809f0132093c38d82eb29663ad422c8129088e10f453c8e3e85d701bc04f876b0656093c3b782eb17c21ac49888f751f3630bc3aa82fb1f2e0bf476c842f27ca3a2a617c74b08b204a422395eb2a7d2f863b7876b0ea21d3c1b8919494f30edc7ba8f9b1f0e162c83842eb80de027c04c8093049e1daca9083b705d6563c8f3874b024e04a422a952f27863e6c7ba8f811f323d9471f8e8b08660f940e08b0294772f845f842eb80de026404f824f2a420edc118876f0ed61d3c29395dd024e1154a97953d28e23e747c39191185d01be197824f00de0dec9dd94b304520cac175876b0ede1d54114871b021a194c229812f27f232d41da844b03ca3e1c7cd8db71d163dd43d08607287d01be195824f00de53fc1b88a790d661d2c51d918494f301bc3b5876f049e1d3c27e94ff06ba1914195837124b247c4295918522c229e4623884911961e1c33385cd190153fe03792590ed6093c3b787510eaa1acc29d94ff2a3554fe7cd8f651f0e38fc216953197e654c4562543f806250faa8dd55505ea0bdc17295850cba095c3008f391eca3e1c76c8e8b1eb2535e05a93b299073e6c7c38c83084a3dd292cc06f0656093c229844b24b20bc4127876b065601bc229844b24b257ac3b791950e9d5336af2953ea4b31dbc3b587510eaa4eec65a86b309fa0ed43d094cc80df08c422a84572b02496419082ed00dd496622b824f08aa1dacac082310ede1d4419082f500df561414b957b00de4bcc9ff519589fa0d74322832124b214ac8ca8548a4b30d748c29195a2c229e48ca8c4885d71dac3b7837b0eaa13f475a90d902060bacabc94d685f71dbc3b582faa3e30d7432295950a9146161ae91f09903093c6b884fd06420cac322835d06e20bb414b82592af6320408492f3025e084c92c85490a5646145fe525989fa191480d95952a3629e4295884b0fce21f4ad295f7159e2fa421692589ae31dbc3b58d70a4ef1e144775207843649da444c7871112481aafbcc29178e041422054ff8ede1dac1b894ff0ea134562828d1497c32b0c1af8be0abe706649d155f1847e094c01555eb8ca60dc4af593bb2ae20094b0055eb8ede1dac1b886df0ea21d54ad8c6b30a7528ee3b7876b0eaa0d7451d558786e2) (ReplayFast.packedGroup 6 0x290c7608b40a77705cc10d8159299111ee01d847aa6934d247658e211b163b4c304802f0866426a9a4d2351ab644446ce523f9d963884769847b886611ea91ac27f1c86444479e50698c2e55541b8906929493cc66de827f1dbd1ec67028f3104f23c1a109c103247e1dc403787b128be42cc0818213045248d2109d2f704254a4e2e0844b0cb9084e949806f0f62517ca97860d042618f2949c06f0f6218843228b33167a3c3c59f9405168148fe11892359de6543a8f5c6b32a2143d68e892049e1f089c10d8aa69bff55fca874d87811a064a69ec5e10bbe34f2396c21f0e59084e0818db127fe4bdc3d8806f0b86519ca2f86210ede4fac10987a12b0e28ea109c6451de61e84109823123d51ec6a87859f0b2a1014229957f0316115c1f1810300de046ca0f8ef3042608a46ff876f0ed6543c358875309fa1dc42ca92c12afe0abc2d0859f0afe183431086450f620b8c9f293e311b73c3c7b247b185fe43d446d8d871b6e1ec47904dffaa1e16542d086210c8a36dc6ff8ed8a3a347a4af74dff9f3209fc6ff51b3816a4d228c8d4f717fd2f9e5fb8ac906be2f9a8b5c33727693c3e78792789bff0d741bd8dff299a45ac91f94c1176145aeafd921b16dd4366598901b16793c9e0a291449e1f57ec731d53517f923ae7108ed31d9e39dc77088eb1db537fe5158ab32bfa2ad26d8c59f2a1d366e9cf859300824a4a6ccc3f50665238e2c78f0e91b7366c6d744d5826a124c8b54421a73e48d41d343f5861e0bfa081c76f0ed637fc21081030ea24c5c3aa410385e210841bd804f072e37fc471806f21e2040c1f1871b02361dbc3b587710e9e410c97994d301e24714244849f0156135446d86dd25820fd416f8ed9046e398c6df8db11b3235cc6d585910d3a0e4402f803d02664742731cf211cce291c641c5911f51236e03788e308420e5c1bd876b0ede37fc3a792f329a6410c24f84d5009e03c405591c521e2040c1f1871b0236545c1f98ed91906398c6df8d991b7635cc6da858311b5398e7978e6323223c9a641d1cb190636ea731ce67148e1644375c587207d13563b787710b8609cc9c195b322691086081876b1bfe238c03790f107c6046c3b784d50dd61d44355951708a6398c86c80e508420bf2731c4050b82579c3b5876f0ea21a8c1f194d3226a1a12375c2f106e2238c6ff84d5020601bc8788e630b720f8c08d8453024a530c342c25705f911ce3b787710cb644d4ace868508e61baa731c37706f6040c03787712582101422992f31706567226ac76f0ed613549dd875489ab170c037837b1cc60bc42e1810300de1dbc3b5874f09aa0c8c2fb4e63a5e609ca26ac5c308ae579c8d08e63024a04ac139938323661354a73853a9e1b162c2c28f0ca7ef161c2c6859320094eee03785c3277608a40ec8125286e08429ddc2412a0e4bcc64093838b8609c2883cfa9093a3a426ffc8e32a1d37c602093f69b373b4c7338f1c9b0f36ec76e8e671e4935fe88385910b263df246dc395046e00f409a8495180e234c46d87991002017c126827b1be11ec613e87b09af3366c6bc8d7f0922361a6cdcd9b093a124c6ff4d9b9bd212546f048e39b364eec17688e2a1fb19bc34d48e39b364eec17781031b3615849dd8371267a1ac42af845327f219741578ed91f0e3e7479c88e31d15422e7ba8dd99f3a12747454d9b8d6215942b0857f02060f8c037811b0ede1dac8ae859f0b2a4bdc6cd82af021604ac6ec837b01ce03943a9943f03ca076415d933d05fe0844a9190fd0666016403886dd211647c68e58dbb1906362a8e5d1f123963b1a8f8c27f04f23c92845d08b1b76362c6d791391b61422e85a8ec71dba1ec47694dd98206167c2ca856525e637647314f2d9daa50ac7694dd98206167c2ca84051b1a4bcc03781030d6245742cf85951b3604ac08592f70aca1dc49608dd91e5a131c23882112aea03c40da804b06e20bfc16883329e5b042c84784b721164314a034dd98ee21654358806f020645742cf8d9b2582363409585610cb6438408585630afe0f8c6ec84c7090a0844aba84e901e200b49878ed9049a1ffc6db88591eea23c4775cf871d13108c7cb4dd9a5ee423c19944d99d0e3a3474184d91d11366e08184532afd36360099382990709fc13d8d98980f19b434d4a87950e37646c6827b1b352a1e5438eeb04fa3b22543c27904fe3cb2523c27923e10bf6a3d8c828207291c17e85b900de17e42b093bb06e24cf42fe86ab02064bcc60382fd148e16e403785f90bfa1aac08192f3150e166c1388b3328f736dc79082791db12a1e52382fd00de17f435581030b7217e4979856127760dc499e8a87180f501c1918272950f0bf403785b90bf21664abf8a35889612067c08f7507ce36da17ed53f148e01bc17e908920fe48ec2af81032a424bcc22c8b330cb609c4a9742fdaa7e291c17e837b02063ad49dd86a308b2194c32b887885fb291c095947b024a01bca8394d325e628d432a86590cb6320422c8371267a501c13982fd2a421dbc3b5874f0a4e4b142408a86946b4bcca9f806f146a116432b82712a5e2cca51ad53f180e1aac34392f700de30445998bf1182628d42ee9394980f1154a9e8a472a4204aca3d81252a7e4bdc3b7876b0ee21d443a7835d06e213f429392c128e255846038f95197154fe523947b29ff))))) (q (q (q (ReplayFast.packedGroup 6 0xd8459352618f0a1dec67552398bbe198a915cf7923a3390c2138f8aa397164493750998b12426285dc03727a9084e30b82129e1b164c78642eb8c420baa84dc7812b5941c6386958693c308744f050698efe5662823c65124553ad62c6939a9ae31c448234d4b8e16533a640c5c928a52a761cc8d4a8caf0e3c85d43478eee0d1a2e1d277294115262e1946688f7112c9e144738cb60e6c8e5901688633fdc9308e6a8207004c00d80a480df011c8a1400588e60014081806f08621dac2a4845500de040c23980050cb6474432b8d7109fa11ec38d876f0ee21d441bb8a9d258217e42bf843d0252111c7cd8f8720e238fa54ec5fd153915262a48473020600140378431a5ee1aacac782e505e235c427e847b0ee20ccca2280a5002a005c64091d1295210c475a8a9c8cd716e42cc85f88a9301bc23992392afe55143b7876b000a1d441bb90692b4654ac08191d105be19ac84d847b0ee2512485985490666418c021824ea473040c239866b00de040c239876f0ed600143a88371021649e432a82df213611eca2482ab2472417419185fd049d49e60218ecd298511ce2398403020511ce002847b08e6115c6b884fd00de4bdc54e447382060ffc081840308e51a56140880d108d11ce037876f02061dac82e8323012a4e0c002824108e632047cc897712e617744a24473800a11ec84d869500de1dbc081876b20ba0c3c6b8837b05e24df40378103012a4e0c120845708e604a41274473873211ca5aecaab16ba0d7c5b2523f8c2a10628e5c0232269444600a801d01492e0e9a08ff88cd701a49e14005a5ee543c2d086b100de0014a2f81030ede1dac335837b23fa1d4c27e84590cb6474454e466b800a040c037866b0cb62e0c22a876f0ed6543c358875309fa47442d0945f15392e0e037866b0cb6040c8e8950f0b42167c2af8771000a517c8598b829aa31a646784b838ee22e0c9908f211db23e6417d827b166519aea8786b10cd655fc08580050206157c9fa85a10b3e1dc4037945f21660ccc22c82312b3e354417f82fb1eca0b4451d466b800a1dac3a6958c800b4bdc081809b00de450c002417d89223e3a002c60d26ee05f4002866a953b3b647cc8f2104f64362335c4fd08ae1884037864511d619aa218ced91f323d94790827b239505f63b5860d0ede05f421848eb9db23e6413d8f2082fb183403787710e9205f419993772581236e66b8af50a0a33520bec2ef05be0014037877106462e0c3b8831d02fa082c3a4860d0ede543c2af85630b3e12ec8a284f711b6114c32e48db8cb6501c31b9496800b040c04a876b08ae1834310806f0ede090482e85c3286e4e0c18780050e9a1d1c9f182ff11b623ac31e48db89fa1914a5994cd11b523ae2b2810b020604b46a8813d2a2900163b7876b0c1a0014218c7530d6218f2002c06f0ede040c3b5905d0646170c8da8301061e0f8c38d837b0e920bbc7cb81291b6223ac00284bb1d262a742189110a46b167c98851eb8326478c1c051d180ce4e0a69cc20b09ed315628685191a712b6e62a8c5706be2b6a8e5d4a71661001671d8e431c6e39147098585093a19bc002869a953b3a4c9a08a9d1d0544467418e3b03862b22749d1111d26125c7415111893612647be509b8ede1dac17b94fc8a930ccc191876f0ed61dc42a4831d05be1d427a0c21914693aae3c28eab29393bce085812e8a9315241994e4f8b8609ba527c7852bf1291624f90b0946b4744571466b8cd62dbc5d88a4f2bde1e1c10f939111a119ae80d8a452bfa2dc22bdc2d123010af63c3946c8427170c7274103842611ec08142578f422cca081c257057a19ac118810300de1dc42bd466b82060af4109825727d60cb4335806f1de616e42fc85991ae213f46178a3504ae1162779cd710e363d02335c257020601bc33585b90bf24fe41188ef28cd70af435593c0857b4bdc335825700de17f49f582131ae2040c38d876f0ed61dc49ff941f23e23d04118812f057a04249c14f4189fa49e461785df1dba390c22c858d087a111c8388f8a985f2fc480d8c0e8d2b0aec834468596c6406c5bf466b84ae01bc2fe8213020619ac118952108aa04bc7798b33076a1e8408493c28cd701bc1098d7109fa43622bdcef32a8a42ca2a4c2e506390bf60ac946c84af0f8c109810300de046c229847b04ae090c31b906903160aeca0f909b07fa0bf212bc21308f6114c1f182570b720ff42a4811b280e1a122a4c21308f64fac12b806f0b7243741fe876f0ed61d4417781031aae0bac229871b0236090491f90a10fee1ff440788c30a921b7419193a10bda15ec13982af226a006433590170d2a30bc14d8f408a9316e42fb957f055e3ce48888e3e84af084ca0284571ae213f43b890b304ae4bdc6dd92790bba300480d8c4884af4bdc109847b280a472c22b8103042611ec6b884fd07c64faca0287712166114c037871b02361dbc32293ff2b0e095c91a957f2706003c1de852b23d6535480d8548a46b0abc91a8ed884af4d241578256a80b115c9fcc06f042635c427e92f721b14fae1098f9aa17b3cc47d2509b8ee2579c859951b190111ee3b7876b05da540212bc2571ab636bc85e847b1b39095e8e585c30cba095c30093eb1c423b4c711802f21354fae92b93f7214209fc3ae8f79084a3e2a834c76f0ed641a29f2cb2d167a) (ReplayFast.packedGroup 6 0x4c401580590b4e1224438cee708f304d41ca8037046e237443893730fed04c600485a30b4e1224216843508f23ed4098841f09ae3b9c7e288dd0fee2204b118fba88f3127c23c841f1f6d00260048013077a16642b083b70042555c858842d2cb7596c7e04009acc25974004955721620ff41f98fc1006e3b9c7dd96631f5d0026aab80772162053c31080cb23aa0ed4b0c83b700123eeab2ed65d085a10d4b2f5667886a3efab32c3fd23a95986b2e842d086a597caab90b1006e3b9c7dd8237072a04d424a8fc52c3259641f981892cc23ebab31c23703120e5409a966180ba51fc3fb80cf0f31597e7da88f91f7d5976aab90b10ae2158c1de83b5002210b4b2c965b87e63ebc7738fb5083a200421e85acacb30ff47e055579e66371a837c67911f31394242441181fa086457188f91096555c42488cb109621f43e4878704464b3432580fd0b02110408f8607019a18d48378410acaf145480d5203a40604723d7c1730f5e1ecab2ac19906c60732a3fc27f28fd071e05881c70856038231cc5950c71097e40e82390cde04cc3f9879904be498ab29c89f036e03c2b28c67d05b9455e3bc9156ac9f167431e564d89764f8425b564b895259262d183bcac8f132c1f041fb86f6048e11481ee823b04740fd8122aa471dfc423884911c2232ca9186e8a7471df40cd850f2745487e07e921ea5371404204854b2536138a83ac42520e9591613e86e8aa1b1c44a8656438b0a0fac9ba46598216501c16182110cb25182b20d07b245d58fe08b9471ab4a51c2b1ec2a52adb02fcab6563b8c9a58e63c288ef147d48f6273847e924b1ddc12d923c92472494491802aa54b087c95256378c22107aaa2c21f2a895266a4c8210a07f30941b08be291c7162c2c2858f207d1ef62c288e281b700e485087bd01b52a5654a8c4ca02b15a42b085f69fd340547f456358ada15942fb56338ade159c2fb56318aea159c31c562f8abe0f7ab16c5690ac217d2163c243058d201694781ea84c320141304eff806e070407049d7888a107246fcebd1ff6124c8154825843e088c4eb44438ca2110a0fcc7810bc2096c7778eff11be07e4412562b8c1218d20e1c1c31c26071471c5629960e347428d8d16ac070154b015627847602bc3cc537b80964dea80ad01509224032b12c135092a588e336846ea627167c989526b8b0e09fc0c4926b279d432651f90c915c558860d4822d0a5207bab0fc6cd09994a5e2de83d8836306c494b560580865812b0ec70f0afa104c27c561b83661c5c1ab56198b460ed2b06c39b0b3a5832b0bc05307794a5e0d6802a870b4a5c1c2551baa3615f2b0ac3d11121584e1bb838cac23083427d5229836648a2387c70f0e2615f2b07c0c5083d557e008955e8da316ec368857cac1b18442be5245808e4912b05c791081d0fde03483f70149582600d816e859719bc165560789464562b02c0bd0055580e2d383b8ac031e6c1e555f98912366a0cec80f01660a740ce87988823181c20855f7888a0fccad948658fee0622400c86510020622af9d4a1253a130a317c7250b1218ba367c6cf0ee5421e10e8087210d4a163c392848bab031c2ea55b380e656caaf5c37b0ead579e00a802301d957968228274abbb15cc2b28640ab8f395c72f83e51cd956ce2e483dca21f443c85052d3869a4b4a97fc59125fd29de0438a76ab5b18dcace841cab4b19fc33d8772ab47167c1dc559f8f4e18dcacec10f058519de2df82728ceb19dc33a8772ab33516c892517b851a45eaacac2232b171e0cae38388ab0f05840b3919aa3af04148eb52658f124992ac2c7630dd142ae0ac818f21561302ac1c6cb0d9215f2ac0c3890402211cabcc7d725ad55ce11192a525d52d561118b54881f1b3437d42ad855a1bcc20755558446021c5aacb55024155160ba86bd0f060e2442387d7111e23847ea8a3d092a1b928f2d1e521a94b5e10e92d6a3c7478c571553f8bce54fa353c70b0e0e1db496086a90d4e22441e890e4aa871aa49604a3f8f0a28faa9fc5ed21c954d63c5874eaa571dfc51f88a5114e238446586e12a471d8c333552184524fec3a681ecaa37008c20f55178a22406aa8ac4c700e20f7aa88c6cd09a5541e2c7889f0cde35d2976c36f25d94a1632680fb250953f62b4857129f954062af856329f62244a7ec48500360f72a73cdb71f320fac7ba54d58c9642b29e0d3c116f5534e1ec958b299f17143b954c9a7ba17d21ddc5a7077553062e882c50cb6562aa59c7910aa5529e340802b2336019c16242c784820b1aa37c22321e9519e2af83baa49f12ec92784b2a7c7088c1c3503d8bb619349f1903ca84f1dfca134e598c961dfc2ed86671192233c4478e58a8a723843e2543f96aa047aa15c2232729396643e8e58a81315ac2fa54058ade550a9fcc95912b600aa9f5c56b2ae53a367498f771f4612747464f7389323dca9f1d4090ccd4f567bb83eb1b714f065d285db17453e467bb8f9109263a329c8c053076d4e0e30c841883fb211c4218829106207f4185537d8a6e1d5a6d9cdb9085236ca9a4c77f28dd4ce63b3876d0df54c463b68731258149961139264a15b1e1c8568382a4f316542b4860f221217da124d3390491240e3c2821b120549de0ff8440954b0d84552446988d24fec2a041c38386071c740526f954e2dd41b18b58964f)) (q (ReplayFast.packedGroup 6 0x3b471f4293803e00a41498572803f0e741f18029003e005c05282950052005c1ce83e3003e029413b80a30236249c1cb8399073624542c98041049a1ffc3df893707ca407409495c723a23ed249bc92707320e7448a8041023600a41cb839b201604a4ae384271f69245677d83e51e0923be2c98d768ae70e5c1cc82fa8acb24547fe44db956e136c7f68493885a395a218d01909263ab21cec9271db200a42b280250ae60e5c1cd839d1b364e7c3ff8859074e23bc9fe843109b62adc3208747125b3e3c2488f9c89b7109426d4927872e3dd2491c4271c4d231600291fe89b710cc73044b3896e1d2c259402989b60e5c1cc8481005115b62138e3e80530094014801f002e4fe226dc39707320f8c20284db04ee36dc2b691991db115b61cb8f75006a09dc00f856d04f23c8446293d91eb123161ce8f8f0ce60e5c7ba856d2c6a437436e8f9d092244b2370cde31bea109470244db87320e5c202894512e61b8446284da922b39c4213902091df0e6c1ce842309164062462c5650ae659d431e8f9a89b717cc2e689ad136224b43bf892709b657744dc86671f362324ade88c489b724b494489ab07360e747c78f8709b641f2370c97307320e5c20285cd0f0a245449686e111de1e14ae194a112ae086c1bc89368dc325cc48a892d07320e5c20289450be626c43c285430b9a00a400f8025002e1b84a2189228dc326e4493839707360e7445288a111c21b843438691134e12c48b4816b0a7a48a49678990925b1934325897f2cb62692493c6b90d7a53e44d4491587320e5c20289450be625dc4b9839b12ce239c45494db29425274a21821b0a0224544968d4b124d259eb3b86b90d7a53e44b3567792e61e141cc8397080a17343745675872e0e6cb39cf75084a3e1ab38c39b1f0d59be3b68750acdb1404606566b8a6e59a63598756a513149c9445667843a021c09051d38efe03f432585dd23a5598e18b8272acc3021c6ad565f8efe1774843528987360e7441352118c9657ea86bd2112512435ab2ec0d72ca941ee07e84270866484483d92cca0cf035c833565b8cb60e641cd8117089d5966105820703dd59368138ff7092240d27f5c3e91fd51d6608b8758ac47068c0b081eeabef48ec9c881eca48f1af451e92470dc956d6115837503dd555e3168a4ea75f0884874882f0f653c069d78b8e9c47388c78054cba57e4f0c1624b8397063c12a63c7410e6a1dca9fbc4450f4d4f5ead28484a77352dc55453af955652dc5ca539985a20c720fcc6bf03f1460e10d850523054dce28085190a222c5a990c5c50d9a4c829abc3a107d94d16306860f0ee54ac60b99120a3cb19e417f51a9a26a15f430982c28d431844b26859d2c1a1a843204cb38e761d0425d4c998c1a184c8ff4b27967a2cc455094b716852bb664c8b2715da0d946594b2786be2c9a8d2d2bf202e18dc1604f0d9de23c0c2498e7a818319e424240bf817e030430f4ef7a7ee3c3477b85811de9432e95f8636a0df11d425b506d8f1e4f5a7e2ce69092239c27dfc2a9054a3ef630d83569f77171436683e09f7323f401d92b09f6f46a434d4f438c263d0a7dac0b101b93ece086810708393ec633782ce9f5f4f2c0784f57866e4e6414e4f43a1260a9c05f82c49e57164c8d24ee78f161d443b692c09dcb042c162407d876e01f41da4ee38d9a134274cc61326793a5e2ef8e958f0a47924fac9f51d2a279404689d09d2b022c0448a4293eb2ccc4fa808714b1301e36c94c688cf01741ca879b0f32119c1e549d7a99627d2438c4a120dd16962d280f289d71864275841e90cb1114ad944798baa476420d44498182112420d446d8ad6158c2fa43c589d64e0a1d9c2730f5601ac161400988663eac21a800907663a649c884ab1f7d0ece2168fb500123a6421a8fbf095e0ff48e284ab0ac2158c2d393af1f820ffc1fe83b3072210b42d78fbb1f8a3b9c6e3965b0cda031c43290cb1e850ece004842d086a21c41d980591d2a04c47d843b39f6e3a5c098c4ab272101669dc84450772003c008934707b900260048871085a0164008800907723ed49dc8fae801301640048037085a599c24f813107663b9cb0196591eae16bc2c48391015604d43368fb507fe031c6e38f4300ba08ecada43b382620024b33849f072201640088489046e23743fb87fd1102230c4eb8c07026a19b423c83b3078a11b2603d06d1f79275e1c885af1f760ece2c4866d26ae301a098c0092cce12a47e24059801210d40988fbb076601643008009006e10b421a8395026a275c02e8ee32c0659647df8fb50b0216bc254861d1f8a3d0c336823b015e46da771c009091210d47df8ee7095211e47e249d79f5e016421a842d00123b941d98ee313ad3b962b085691dca0fcc1dc800f07ba11147da4ee59f6212a47d949d78ac215a41f9960307723b94007844507b90ece02c856113ad016602c80092cce127c7dd4059886a3efc02c83b313af36446e343b387660f8c00484a9026a122421689d700ba3f147da9659083e10742d784d7087a0f249a2962293af0ecc438c3f31f5d0ece00484890952580c02c83b900c20ecc21688711dc63ee44eb8fb29dc70024244842d08f2016c7958fb52bee3eba438cee513ae3b8a1d9c05d10e23f1202cc5a31f8a002421a80591f7604c624f8fbe80b30e5c00483b30ace) (q (ReplayFast.packedGroup 6 0xacc10b80fb048a090c05a918104820ad419d819b0c16266c4c589cb0e0a1e0c35f93e3109607f410183031e35182e0cd817b042e03ec1228243016a4604902884b0406182c4c081731235182e0bd864d240a210c40c8671223a20c43c380fb21860c144a8433b856a255419d8969056605ec32680b501d21386192862124350cee10b80b5048a090c8c0899b1316272c0cc87830c150ad64aa82b3016a03a43c682b50c420cec27089c30e16149c355875289c348740bd433b856a18840bd8955056648744c5819b0566085c08d95b7135e035c48742b592de255419d819905690cee05a80e9064a091412191811336265c0cd82b4864b1e3492e42b5842e0acc0bd9205109603ec10182b50af2159c2ba856f12310ad60b9895085670acc15a835f12a90ad61228243016a460415984e1131d0ace88f80e885631e243c08785133e0cb44e541b3867e3e32074c0e9048a090c05a918102f609044a9893312d6066410d82b51f1a3c6c19f82b305620cec4a881b312aa4a2c192898512810cee0bd82b10566096c18289410f12227215ac9330436091412180b52302254c0cc817b047e138419b833b12aa0cb448b89750f020c7c4a886bf0dca1ebc15a88ae83670914120878923f6212c421820303661fd2487c17b01f609141208e2f1c8e0c0c3f5489d86562552074c0b50046005444e928b121203a449982431c62035c4ae489d848a090c05a918112aa138479a460b82f603ec1c4884b125605cc10140b592ca0914121889d12f202d4305836506a6069c49940b592f2227405a85790ace15d42b789190642087c88c8847065e25d43be823f0dca2542466c6e5108d22764b28954816b259405a895489c7091412082431e260cdc78c40b5928202d44b285790ace15d42b7897912a6182c3be83831096210c271821f12311bf6494899d0442247a305c90f12a9138e0bd82450482090c78d8f351ea6096c15982b1067a2544967820303671ae4aac40b592ca091412181b306aa0d4c37e8197034e264c4d189c5127e086405a860b09c614344da460b913a213457189cc816b264c4a68987131a0cd40bd825b048a08fc12082431e363b1c7898f19225e182c05a93b31026203c73f88210fee0bdc4668f28932709141218353034e264c49948cda0e623324c9c96513260d944aa499382f6264c4d0825b12812686120823f1d9209141218f1506a6069c1aa86fd03660cd44b2895512d224cc28782192746217c35d80390b22443c9834965848a090c195896f12ca25e43bc89bb06aa1bf44d049bb92de25e43bc89650656254c38189a182f6250412d864d065a25d448b86bf258646324b2c9651327261c4a8496592a205ec4b7864d065609141208c07128225e44a989650ef21c0c19389750d7a22bc47085dd29d1261e122824104860d541a9876d27a1202e12d90d310160a024c2c01d047e090400a8ed11e3602844a7c2791b5905ee4a782410486501c0bd42c78bba199a0bdc94f058e05ec22e495b847e0904197891f13423b04a218077114a0a5c47095d4927b0cf4182c33f06060c148d5493b8d720c7249cc0fd16a9244624384b4921f0d844a94811843e23d2340c2230f0e402a270c93306be254a239c22312b50b1e08b865b058d05ee4ae82430482253c15f8681041203d43b58645257e53ac2bc856708e647442a9817b0a6213820bdc94f29d6090495f82430d021dac15f82090af2159c23991d10aa603d4322817b0a4e13864b789331212458c4bc417b8af2009c24289690ace253ca758241257e090c340876b0ede0afc10682090af211cc122835b23a2154c27e877125b2083c07a864509a224f440884631f0a10244c2890f132624e40bd821703321fb42704811927624444c389bb042e05ec408493d932a24f44e089bd0e0a102486b51d18ed6159c00a90c1077a47448f049ad8d7a26b28e8c76f2b9614d4b1895e712c225a42048e3c8323021c0c851b98e161d4a7c6c2451ea506ce0d98f8ca33308c49f451938f062d5281ec5dd20794626116853303d945a6865940695c3089c190832f191e34b495186e58d7e05cc3eb882911c2063c3d986e5029e2b82896c0170d521db4a9f92c0a2570d5c1a9861b234540f611390218c9623d2808c5930b0a3b7242fc77d10be0e0a0e1c1c323253e3612282430e2e0d6a27ac4fb09ea1c2c2a04e3d9c7a3dc42198f8c91eb1e1c47a500ba4462b8a7f2c21f23c63f527ebc58f07513f2e3c28d3693571b1c4d54fc78c9a5904af74fc58ede1d4a7dac19b27493dce35f86e49df73e8483a8f889cc31db43a949ad8efe26b26bbcfc71fae3f342118fe4956f1e3cb0949b98d7a546427049b18efe176c84142fd8f060bf24d6c64b2a7126ae23194c487cb37946f783e51c1126a60028ee4934f1d8422049a58f023f2a45cd1b9120921862c18861117126463bf903c92ff0884aae497790fa21042049277241525ce1b792bc92cf0d8c8c4495f8ca24cfa4adc64b21e90096339802492af116422f8945821a113a49bc77d16a9249e1e09046922b1e1c3334811833610248084573a6564f8a1cec0d723850e6e204912a873309e46d54397891e3dca149cfc51cad00a62c99478802f0e5c7ba9671002e109c4af40258272007e19b82cf102244ba00bc01f233200a41498017013e256a00bc025002e) (ReplayFast.packedGroup 6 0x18f262ac59f0c792b86007938494630edc1da800f0abe0f724e6c5172035272e32d963e9393087c9648d7b02e609642e694bf28c51fb60cd80fd0fda0e6a361c6c314620d8451949c7929a42ca356c01122611a7e356869f0af9270e10f8783210926d664092c4935f19bc2c487250c121a6c469880f103a3d5a4bcc291224d25762c9804109223eda479c58f092e10bc39187a511e5255616e82df0dbd24264848955003a0ddc1bd89c312dd25564bc890912ba26bc4aa896e935f00740bd896f250e26ba4aac17b0c9a00741ae8955136a25724e1c95512ba270c49949c5886a3dea4e1c787003a0d740bd80d72441270611f82410dee0a5a4dfc225023d26f63168a349377085c291965c873b14641ce49b58c5a51ba4d7c3751265268e0998248934301c49d6499f8f0a48224cec0d721b5266e3c786b306ee1d4a154c0c70c3a0aa24ccc3170db5265e08a802a932b08040c94993a29a09ca4c7c0e727f52636979812e8fdf1d2c33c9483228d02a623892db0a5602a2237c59f21990f263f783c8826b04d4237498b8ade16fc2de8075005526260258984930f1c2c3a840b58f0602d435f9428930b02e4ab34983a1c248a24bbc50b0c9625da124c237049126062928553040e4b6a4b5c5172aad25a610e808923b6509a2e0c5c1299d005e00b91a892cb005cb024961802e5872387c0170e1d1b4600b86d08363005c0d84805802e20124adc017294d254e00b90ea92a3005c947494d802e54fa353c0170d4d252e00b95829293005cac34947802e57c249fc01728c924ee00b92909257005c9704929802e4f1248fc01718f5246e00b90c49233005c89a42db802e0b6a48bc0172555245600b90b69227005c89b490f802e442a486c01721c9242e00b90628c87005c3214907802e415a015c017005515f600b857c919b14a496a44798c6e11e491f959c915f05d4a47467f8cfe139c243489d807a21e633792fe904b1774a914817843e47aa19cc21b06711ef63bc925a8737142c1cd47b78c9a24523d7c36527451bf61108e968ca31c2caec4227844e4322305c223250916d63c495c28af71714b2345798cfe48f22bac5930f7914d6113882489c7088c57144e18f124982257c3710af50eee05d92d280b30fcc02c439980aa0eea1a3c017055e05ec8cd433b8b823a8a0c6c65103190ce63bd91cc860b08841a342b5807232d2159c3e90f6d0ac611d8816848b147c62a40e9842a43a205ac7831ddd008e8ec90f6803b0914074896f003a0ac44aa802312d647ec42588a9044e02d42b385750c7a257488b85110a02258c4b492010565008e12282b5003a159c0118575002a115422b863d12ba10741dc8d76856b02d4074853509fa0ac400e895522c225aa159c0e9016a15e401390610a5e06a48a28757094e048a122c0e9016a0de400e8f8d056605ec1228241048624244b7895501f619341118787240a3cd478d8843067a0cfc3d683050fea05c449d89508567091412180b52302254a00ec907048a090c05a918112a605ec4b7864d003a03a411f85670aea090431e895d056a0ce419b82b302520de44aa878709c636747658f3f00b609e42c68625128216d414b85cd20f90ace00b8245048602d48c08953056a0cdc4ae85750ace18f4074801d045205ec2bc856f002a0acc27e85370a5e0ef44b1951b12d230344b0845310f20e847198f49085a3d1215ac95d0aea159c31e8245048602d48c0895301d20074114817b0af215bc00a82b5056613f429b852f077a258c4b48c0d12c2114c43c83a106073eb40048e48856b15d42b3863d048a090c05a918112a6007408d823f048215bc0948f5f1d9e138c6d5858d0732399c4a083e3052e0cbc2fa42b383e607c48298d27095e1d5a00ec0e9016a0de400e42b1816a0de407441fda88606ce37288a4803b07f407480b523fa06cc00e823f04820054159899d05620ad44a480a123e10ad6190895b13050ace07480b523fa09141219181047e09041598297064201dc37e8ae3108e1f5c15a82450482090c79c8f591e420cdc18189992242246a15ac9892192242a159c0b5048a090c8c0823f048223ac79c8f59066e251a0fec0e9016a47f40d9823f0482267c0fe88eb129507f64e3892b044e1e2411f832f0642431c4e588cd131506ce0748245016a15e4013801d047e00540d9878b0d56463c17f816b065e12140508245047e090c6db8ed91e723d647c78f9d006616448b541b38b9a03a405a817b2c6647f437e82b303fa06cc83482b50c9a23d215ac23f048a03a417f816b138e26fc495951715c10ace05a80e923fa17340fe80b50d0e03a48fe86fd0b9a4e540d941fd82f62674486963b133d06ce0bd89c9122658ec4e540e9926606cc48480e908aa25844ae8245048602d48c0895302f6159c2ba863d064a25a42868c0c836703a488f817b12aa0acc10b80fb016a03a41228243230207f419d81b31336066415a87ad10860e0215ac2450482301c4e08175125506ce122817b042e03ec05a8243230219343c392051086206488e81b30f5a06642708996836705ec32682450482301c0b8831d0d721fd40d98245048602d48c082b48677091412081fd180e05ec4aa82b3042e03ec05a82432302066c4b7864d0f0e48144258843040605c418e86b90fea1c1415ac99502ea246a0fec17b12aa)))) (q (q (ReplayFast.packedGroup 6 0x2b2c1b28c3cac6b05840b3802aac6730541b28ac2ac3b1e0c1c15613983e508c5f9560fa78e583a313cbf12846303a1adc30f0c4e0d6ab07cc81169a0f624dac9b5180d55be00e81f103e601144a853738416032448552e78a0214645584d478a2e351a0a3c90b005608440a3831c9a4718443d381b1258608420d8c1b12c1d2ee627f8d231a2e142458644ffa6e613fa5d5c5152add2e9e3c192e696eb2eb42868ab294a32ee45288b75174e55145d54d478a462aca524ca4917262e3c6a38b8a990b2ddc6428c5c9c2300fc70843f780920fdab08c6d50b95581601e93a89e033c045b255f1a16a3b4a880d1011b5d57be17886faabcf04f40a284b6a82f242c1994ecd9d9a505aaeec55f0ad61adaac3c6431216561aa2ac3d3005550e61be82df28a9505ea24890b282d321612d8c8496c72d8c9328b7ea0a3220ca1c8f489c4b414471255db8b460ee2aeccbb528462dd2aeac6af2c310a960529449238e0d2c15255c7a1da4fea828c42d20a14dc62af937081e7106420d8561002203caae1cc072b664b12809ce05206e3c1ca3f901290bb09bc42e826cab7b146480d5097854e0a942b0909699ef33dc67e8b030a3633dc8b08cb6ab6f2e3c9328b64ab6b0fac6de55a19ed236b413e8f1aab3b3b646db8f9928fe3e02acdc4c9096d4e660c286d92731561e2dd86da94831b0c52055838d9a061aab3c91f27dd558e68b901b1985320e2c68c82aabb38dc0048f5eaab332dc9328cf6a63f05cc98f918c9b1312746c45557898a1dca9d1d3a306f9554e06182aaaa834d149bb50dda7ba4372788c5bf208a48026a7c77f0dd1164e3c087771a9d0bae2c7859305d63c42a9fc0bd089d54e66b395db1cbd546e9a2863ca99316549c08d970e861cdca645519931251928b1c59522c553ee211901ea8bb02eca2e9304a2cb16f48b254f985e212eaa6fc1650055529e3b694a6a99f133c36d54c5a152479a4a9c0e512a552fe1b582a4a94f187c36954558e2e5152961c019258552868d08274a93b26841ef4a9d953a1012a47d04504d9520ea329575036951e68a695e4a8df1afcaa047458e721d12a32c12b024a0842a31c4f308fd50d616082c300d6264aa14c9a107b5505e16f831ca7732d8c5c293b916fd50265b1942316fd4fe682d8404a7c7019caa953d18f161b3a6e2c51b1b894f1655c8b75176a556c5ca529da53a28f29d9c3170ee54eb611a8333062a08429d3c49919994e96666849d20054e8e16f835aa4e749cc36a857ca73f12747384ec58442274a752cec51d4a0fac6c24eaf809a500a3a2c7450ee5387eacd8eae9c33385470f84251c314d8e24e849b1fed4cfe2e083dc8daf168440d46d38dae1b4c2be532b8e1e06c427c530d855615c416e53078c321dca883d1071ff54bfe2b886daa5c3158499e52d98dde1bd43b952cf9b2a3c141f58ef0a58700840c352bd8e6e1d0c3b952afa346158487852ab8caa24646b882aaa5470014a9250d780e2435a950c44521d90ace01882b29aeb35d40af529f8c864f1a948cda51e9a0fac7a3528f803a24fc1ac46418c821c1c2be52899cda558c72b52878b962432942d345298e190293bc57b0809498636d94c6a4bb4ffc9fd525b8e1a4882928c0bb22560a92869d181000e434a91ec519240d48c62e39662a4534d142be44f589ea14ea911c91f025d4886355921b8f161d42905c5a123554826026929ea40309cc4a8890b042147ee106820903dd47ae0f081d904212616095898485b7042c07381a729e24bbc16d90450c86050a8edd01521c147461469170a39b01a4ad994ca8cfb19d433e82fe930b012c82b8985208946c6227845ca357326431e51a9809e03b28cdc6750af9463e13a95e5034e4bca8c5c55f04e9460e13a82969fa351fc7e8516b86424cda8b1d3630be9456eaba80eca26f0b5c0154e2b8e461ca47b64e29a26e38ac2c08e28a26f161c2c68e74a26b24343a7513194aa294c52c8a5d08862982897c01b090d252e4a58005121d050e0a18186a2333e7476c889d1eb1443e7b28e3f1f3a3e6c85d8f8ea2171b34a7d439587220e547bf41d18c0e074246ed3a711b921e601c887889e313c43b950fd8e52155287bc70f09f143ae0588f3ea1d306bc0d5c1ab0055439697b90711475435e26592a0894b1294b0c50d384aa1902866c6df0295432620987132c22113a862c29f035e494416150c38b3e005a85bc7690aa541f63c69230a0e7131427384e91d871dcc4d0847a9d6f0fac13f8f2a8b4b011c2d24ea78b1e46c274fc49d113e44a47eb4ccd999a3a9c75b84971d3d3a9e245848d1d4d33366668ec2a0c71e04777907925611b9e2ee86e6a0c350d460850578256246a805d4090d6d3ede25496649f5b1ddca6f4f8d82b24d7a1c2c21906be0e148c54f85ab4a505a7a4c9a107b93d16957909489830794077446588ca1b042604df7a61a37da06dc1c101b53cfe8e0803926193cd62b585630bf12576336895c9e331fe43cf937e859f19cc1674f158336460a789c03304f2456a764d50d0af93a8e8b8831c9d2f10cc2db4e4980420aaa723c80f260d38ce2df85f89c5f164487e455984961ff43fd88c3117e1a6c2ac91129b13425401f8d889aef229c3e389be9a2b56845784cb582d656d2585c5050a36349227fc4ff0a2a345227fcb0b09fe2c1a63dc5710ac6) (q (ReplayFast.packedGroup 6 0x11c19180772a223014457845514b630845e98c1710f6306a033c76f000a4e8a005c5a5014e046c08194492222011c36e80670dfa4e7437b8d7f102a002c02282e310f2122458e816f0452075448b400b902a35fc845967701be3dec71d8ed31d06002c79f48159afe0b7c177908b21364d047108edf1dc23b3c9ad88fc8dfb169440a924500d21bf2457ca5b18422f4ca458c1e90f359dc06f8e3b1da63d5443c8f7c902b16940238323180a2cd417d905b11d51bf617d8c048017002c40a45a587fe256c1f196b50b4a0bcc17088dc849f1754b0d934c83f329645f88c0f115e302a023c047014e04b4127807717060c7c88f818b25160e349f289250eea50f4b2e81f914aa1bf45ec4b83808e029c20084552d1e296c6108bf3182e087c810440197e6499460f4047808e1004b484b5387c623767b28e3f1eea3d647ce8e8b03823a7a152cf651c7e0704745404787c6093cb5a80470b4a0bcc87d82e12d1e5aca127c95b16a6012405383f70bfa237417782df05e20bb4033812d054a093a5a9c95b014e046ca2485fd11ba0bbc16f82f105da422c5c18df7297e0cca4adc3ff1e89237617782df05e20bb446e80a703160ccc4ad80491bed256e081944916a6256c3b88ecc91bb3b2c0c5833306020bbc16f82f105da3a2c7ac8ed91f3a23749f64f4587c60bb4b444ecb87c60bb4765836b27c6028402496889d970b7c1998f4500923b2a7a2d1530d5a02844ad877128893b2e176969a9bef0c048174c85841a0b0a632c48b20592e0e5c18c651c763cdc0578df681bf4d047108ee100760eac42d88570f82230c06f92fb03823b3c1718e7698cb4d047108ee11d9639dc01d8f4526a12c767ce8f75092e3e5a575caeb163a0d8457a406780ce165420196b884f71934afe4067ad3e01bc91a9699014e18fc191878b00ce51240028ee5250609ec17d932121652a3e6328d19198608ec547427b823609ec0028ee5064610846428ec680cf029c82e8066ad7b422c60c56bb8b2a5ae62fc856926ed0ad684991fe84f738ec7698f37056a09ec7bc56b3ad663da2b5bcb391686290c5a08b2d2a9a2a82b5ac3e32d115ace7218e8f03823de47ae8fa71d3e3a3ab58c56b090d5abe71d80371d055ab601d8e20ad573b442db8f60ad532ddc67d85dd19f15a9e2ef85db16e55a9658785dd16215a8e76884211ec1546e2ce873b2a3537de71d8e831da600dc6fb56a183e6070c5688ad30bba2a8213dcf1d04f63b4a97ccd1b1712177468c406780ce4be40859090ad3f5a44b4ed27926ed5a6e199830105e20b7c177902ead330f8c03792352d115a5e5878d2f06ca332a8a9c01322a55a567ce8f971eea125cb3a502f9afe40ba011cc810b92008ab02c8eb1db23e747ac96051d1540be76c8f9d1eb23a2c7ba908b007a4fb481783aaad27001495e56919f325a3e6108b350bba308ab46d5af006e389a491cd9b124515b67c3856d1ee95a162198f06aa0f011405082e3288953ae10381eaa1872d4c8615057824a415a7c6c2151f193ed610c8fb4802f2d4c00b423b843e08ea402c01d100942ae10a90aaa1031714840529fa80a4a7a74fc03f1d3d2c2e28c8b0a8fdf12843f74f738f063dca923c783248d477e3c391de8d4f253435350c9893a541a489cb5312251c4638896848b271dfc2c950c58ca64322087c10f218945ce3c09172a46b0ffc91a457b80e215ea5a9d4eb121115ce272849f0ac2107c01085630909027604e8097013e24240154261842e15ca11cc23904c1156e3bf8b5288cf156c233423b8c9a28d20cec23b033942ae0ba90aaa27f1dfc89f49038a32240a8efc5df23bd49e630692789a7734ec28e8b22ad17144c69d8b18ac835904600538580864e1405056899db210847ba4ea19fee3ff424d8ea0ad0f3d949e2cf9b1eb23e744d78f38a74f12dc25d852d090d426e7be8f551da622747414ce799ce332428e8cd69e03333c28d8af08a8315047804a83a1361dec676454195064f1227cc4fb09f2127c2a052078f3221441d44ff5a11659d25d3c48f274e3fd2541cd47150645845ac9207154d2a0e6a38bb315662dbc5d38b5e94ff12d41de442b9f2e38fc2158f8694eb13ec24f90f694db2a0c53a8a8514da59b453f526fab4a13425b0cb8f28462d9255cc01d123d2a96552926f06ca0d7c5b04aa595722a945534d3b8a3e148c69d568585b20d529d2cd2b161a54dc68b4fcf9fba3ba46ea947f1f9d3bf6713842d1df9261e3ab89870a7543ae1a882fea007190c2684ff3885a43aa791cdb91e4609e476d4a39a0064e947f98ccc8a27150c51c96290a2614545894b018a2e14645805683825a049c1085273a4e61dcab40d5a30f4130ee5ed8c13179630b42218c3aacff59fc532433986c60ce2b3fca5714d652dc516543d94b22f44a1e8c0e929f3b444a78f1aa9a353445fe537184de4dc4136567d981e49945f840c5818a106ab3dd04504e159e607280e7005559de76893411ec159d67ba93411db15386a708c02ace30f0460d46279476189a492cc4914ca2f5c6258c0f124a2f1a657d08b1db2366c7ba41f983f229a46578c50acc7060c4a9505da89241743869092acbb2f1c5dd8a5317820234a1e565b86c62f7ab23c2d129495906569836518a12fbe1af8beeac7f4994624563b8ede1d52913c215244d5346a688c4a987b) (ReplayFast.packedGroup 6 0x399638784fa9cb739942128e5a8827104c29d55fd921a1d42acac9a104223d24088802a9f77006c1ef49d793ae30126bdcbf314b62b14612953718312e965e88a3b182635ec5f84b9d974a27a45b4959517391e9e7dd80190f4d57e66019265189514e6b0d85388e473db47b587231ecd54fe70a90d0a73f02dca9f4319a73e386a0fec22103f9031e0638318abdf27cc93289fea6e7083c9b953af96822cf45218aa116864ebc59655d397ea2efc9178bfaa92b2b0406b89f2a283450436f80c48287050ca4a55cda0ca151aad3c76d0b95541e5989423167953ae598926516792e865b4901b17412eae5578b6917422eac80d54df8a6259a25c6cb8f16ca2aac5c694bf8a0a406a937d57501d532865838cc306be3282368d1650afa1b449374a7bab4a11fa520d6731f35046608c813c8d871b0c5208a8b06be29eaa5dc7470c7d529e2cf90be80a301448a152d980364b62a30c5df1899512686080eea81f503c59f544598421a5c60b40619ab601846da53f788ae47b407748f7970a23dc5be53e589923c9a9f1d3dd23694f8686b844ea74b16f4227539d87f246c29c2c3d300e94de6a73935b94763d929a6d6270fed4d1e4fa8db6a3bb305c89fd44323ba44fa990d3dd0af94c1e1d08ea08b7f3cac6c543b38b7e0eca976c7730b821b6a96cc019036a4112969c36b03164c128e9c73d0ee51a7636f92ed0a751a5e043821d23a5155e34e85570d2d4a1e0b694dea4eb25ac59a52498b4612a41da4aff8bb63e622e3d08f20b6133426785c728c12bbe08594d883570d541ab829f03552bb65528aed15de177457f4c9b95c60e248348d4c92bf08544af4aff95fe326c1b18cec9a074924681443188623fb292cd26517fd32fe67e8cb706ca2c0a65eccbf0bba32f2656d27517652bae6568aeb19ba0d8c64b5249a03632e2922d19d0ea52bbe5528aed0bba2bba548d3a5152132b6575836506be32b28d7d3450c71469699d9286913b126c44e4245848a2c627dac1751f6945565fb901b1861454e61b8bf706ca2b2257fcaef15fd0b5616a95cc89bf066c26f5151841653aa843c77f210d444684593c4a1f7077c0eb8210a1d72da49328ba0a1371dc4a534a97807e46ba005ca970252002a74ed51b0c7d333646e863e974f3a047b08f6d1d3e3d4a54bd385001528e651c8ccd09362e9a52aca9714a9387e5998c130bba304270cce191c3e10b42198e9c8c7716749a2872f0c753b2e9a28ecaa0bb385420c5041a7c215c447c502f9eea405e74584991f2d13c627894709e8b5aa492c8b910bb62e4a79fce15083d3b368a892cc938b410471d89c51eed186668887871271185630a861922124052765c6a92b4d38f6a9e86749c2b18549834e119c223a3204dd0170135384e024964a9c2313947ca4c0bad5e00fc01d8e1297071ccc99c49938d9e264a30bc61b0c2e4b62549d01526ed16de76c80958b6e3dd2005cc0b170602540058a931b2215840328d231f3638fc21a968326863e5a6fbc4cf09a6127c3b491e69a473e6c7c3842d1c7d317e3b8876b2bdd302e05383ff01292e0e91a809496a714ccae940df8082037a54bc5e12d4e33a252ad6a716e1124e3b09248812b025424946adac662fc20fcc1c12191029668280a1951a317c11d8cb8812b02949b686ad012a51243d380a708aa028431f90cf0f160cb403b82fb0df61b340fc40a5812a17f405394490d5a1e9c22a80a100ee18fc97b833305f64b140fc40a1812a512400580a5014238f4222934727e9029604a806908f6512400593f70d32029499094c70c7d029604a8069014a0114922847b014e002c34c863f21524bdc3a387410e6a0bfc19983130ee5256e3c58752924b082422746ad8ada002a249c8af00150c668d2824e8363586c2ea40958016025445740a189262a5a04ac09529760fec04a832d063e002c3568c7b0c7e0ddc3c7911f071a1174103856d0c2258dc223863d0e161dcc2af859d0ea61b6c9f084ce812b0c6404a409b91561dca04ac00b115e02840d8892505de0074005809501360c8c31f8403025a049c22990b30d9a348c2b64493884a124a050c319001602844574713a02e107420d871325b102861fd840303624db449282ef0c7e0114050806300ca505499c86ad0f161d4c82791552b9e14ac22e9637089d24960d8936d12470f8c65748dd800a531a43cd1451f2906c60d8831985ea0bb417982e116a506c600588af10f2025404d833307c6002c31f969d000a249400e88dd05ee248c30881b12d060c64a638f751db22c746cd49238666002c31f8127025a04f40028699298e0c64827816f09123e1c4918f7491bb18fc00288dd0d321d1c4ad48dd8c7e184431e859d11ba256e17f8313298d2496199830105e20b7c1779693062e581243cc00b10f222ba48bd01709d61dca46ed08b0976070c0f98ac8915f3dd471f84331f3521e6b4e83e310f222bc46e8f751db257e48aa48dd8c7e0f8c6578f990e8e5a82457c63f22a61ab44848333115e011417b9507282e00ac3b4876d00c6413c3a948af8c7e07cc3a38cae90f30f8c17882ef195d20561a7937905b91bf68ec913d0eb1169602096ac87ef15a42b085f88557186c96990eb0555040e01d8e1081bf00e401e8e14808f390c7478fa71eba3de40e087252191002e00585a50092029403280a707ee))) (q (ReplayFast.packedGroup 6 0x2c842d09143224e18f400793450db22bda590d1fd0f1a188417f96b905a23154a58908b16412d265a48b89173e2e8c5cb8fc716d1244e160863f12260b84893915d03f12b6e18f92ec83f31c6c0fc4a7f89960842489c2ff05822a4c1f18913063e29fc65749138666002c18083f51f323b646db902727620622160d3650c7e1884484832b122647f43c691b91d12168414282e12a1e206c48690870582434c3a990b109fa422c7b2845115b63282744c63f12261e34190936518f6242417f8e890b3e18f440d9087219a0ef475d9071268a082cb5f86da9d130cac489863f29620bfc8dc814b1f2a47f431084511866309c5fb864b2aad2c86b6089f8922718fc38d891316420a1414882e1216212241f183f32d5e1172590c91306420bfc53fc59f0c7a184440d950f26ca31ec31f8b15299e08343a0907114fd244e195832126ca31ec31f86211212248c2d0828505222c84147950f103624344898611080a117484583cd0db65b145478f751f0e531c74456c599664bb21b9d38701de0dcc16e56c38ada2a3a30dc61b0ee55b066138bf718662f9c23956a58b3e471458d52ed880a117422583cd25d957066188bd515ca30d28dcc78d0a4e46e295ad4c70975432e86582a897b72f6c53492b518914296ae09149214a4faa674cd4d24ca33a2ae8c3f9089d55f683882dca0cf14648334c6d89fa293a57ec7692ba1278eb5289e295ef101422883e095e70b74087827495d3128c63649ad95d22be45798af7135a2bf2330c77f0cc1386e70d8e71092a39a2695d57d1a5557861e884cc9d77004c02995e09d5339ec75d8d8124d63aa2b5fc3f3099d29fe16e9315002629faa67c60f07e62c54106820f06b24d1498a94cead730c4c9a24fc99f923b6251bc1c3085628da73fc27d1cfd5ace7458f9d09363e5a58acb1508bd5abe21e805f9e423e0402f8f991f023e747ac866f10c101ae82d875900d5268e1c8805d13455ab66b98e8f07d23a129d4cd5723633b647cc8db704fe46c28e5d1fd08b946c67ce8e8b1db24ea47ac50878f1a2434ae750279e423e649db8db69e730fcc9624ef99d163b647ce91cb1f1d3ae675c9035092a409a77ac90907e6421c22e4b1587e646c2012cf391eca3e1c7ac80251f1d15d658a85751df2160c77a54d7865e002aa3ec4892ce53dc635f817328f9341e7698f711d06535c7aa4d059a0a1774683531d8cde4c741254b0f9eea3b647458f9709323caa04fc09f00152bc61c5879695b31e348f34a3795e228dc587823b15b15aa608591d92899583e7a99336ab7339dc9a08e82a5b34b6413854c1980e583aa34c4b12b72121a7a9d1d91ea5044ea608113022e0f6a9ead3d51f3d3d4e7a995b30abe51a2794c4a126313b867708f2904f236fa6a4c78d0e164f72695cd2b0a1a3522b53c32b0bf94376397873b21b9408e0929022ab7356e425d56899c0e12446fd53f9a7f247c26bbd3ff2bc915166bb8544ac9b579c9d355258efe1992636d5a518d93d067a08b910c9a2d1a7e4cf811f3249ac6db4ee99dd2366c7e44ed7a57e3b9422d4e21a3b217543ac4397872e3e42245cf911f1e122c7ba4d6f806a00fc6b74163a7fe058c9fd41c78b4a5a8c2108ed7038e3882a6eced31ef209fc6d744838906479417f53eb98ca59328fad04f2c1145ae8fa8d970b3a5834a92844e8a832a942a04f019eea3cac76c45d1a2d6320227fc5d1211e4cda122c4ff2d120912580cb011e013db6822831529b929be537808716953d4e8ec95b312264fac15f42cd9eda3a047b48f611ea6160c166566181ae5982b50c265052d5a7e6b98daf1b563a7c6df569b810e36dab4cc20d041207aaaefc44d08090d1e326864b18c5058e0b181692acd04fe1608913057e1dc43b78347027e577ab48c34705854bf676d8f9f04fe36e20fccf651d163d6471f8f9d03f23dd2727cd2f161e0d8c65249998b8e2662719c5951c6501ae640826d1c9e01ac227525784da1eac8d05087932e113a6fac3eb1be922c632688b0992f325c3b949978222265a7e2d34525261dca66ac92b19a938be3b58fc49623495c2c890a125fa38ba584d1f12b6d278e55589e316122c3c51b908716214b9ea46965096eb4b9c5ba4b0399f232dc581921d18b958463b585ca9cc31da4730558dab1a116aaabc9cf146933561ea9610995719348564c97a29a1972636d60709ce555c8f24b07994e2c441b18d3095b7325c56d8b0704320d7c6368caa992f335462b8c97181a3342636ca350c9a192c636568f8192190a42fc36110bd59ce17f90cd1f293d065558b651e822e42b26c6992ce53f6eb478fda963724343a94b17aa46547a58ac5750b22161c8034b0795ea2c6c5838b151f8e2c5a8f4c64d1e814796ad2914898cb3194b264ea3a072125c7fc46d38da63a8a632cc65092e4792632cc651ff92ee68f48ae2848b13fc1228bb8ad1f3f8424b8fc8a4e71da4939568b8bba198a86ac5dd21a95a265dc85070a3e2c7ab39d6731a2d58a6b459628ac13003cb0456739a32330c1138a1cacbb0b8c8668a3885074d04141411d81ae04728f4d1e90cc529ee23f953d14f517fe38085feac6749e431c56058dde3b2a939c76d0ee249ca8f2c48d1fe143368669314a04b052c8f2848499ef32fc67b4427884e10cc8124e4981de059c0ed915a8c37186c1a88e492ca1) (q (ReplayFast.packedGroup 6 0x47849b2960d15b518069b387470b3a24249b2881b0c7a583430084011dd61e9a763c3e31e0122ee6238c4d14ce3b045ec4863a0223b4c2c38f788bc7218c45d80290fee1fe43cd879f0bc63e0c85c8f2491773b1c76e48639ede3c7485c886311764dfc7bc4475804211d48014ed589123c02763ced51e3e3b1a7c2cedd1e563de278fd0ff26fd3c460e18ac08bc7178c9bf95889d8b03bc0f0915a9c5b1accaff4c0b84ca4afa547c699151d19f679793748adb18fc6f982f705e2302c0be832f06421a8c3a3872f0e761acc2ce89090ada15a430686111c5a117456d965903e6352c33e938727ae0f342674e2da3c22b6e0778ada8adb15b42be914d052d37ce605817d065e008c17782771a770f8c683d08b1e01302e0be832f05ea0bb401149d5843e088c4ea4b9d844a3b12144c28914b52bde58e8f008f4f3d846838f36872f0e5c7bb45bf8b7e36ba2b2d59f0c224cc420e4483ab82297a1cbcf2b1db50a266118bd315ca307a0bec39702fa242437886f9235e25342ca950f221105f61cb936d072e0f8c191800b0c7e1e2c20293392166170482d86cd02fa11449fb8af70f4e003c5ce417d872e0c8c196800b02fa0d7417693f92a0d05f62b283970c7e42cc3668323065a002ca0a878b0e360f8c14493f909063e747ba817d21d50a2600582888acb18fcaff8397065a002c20294150c7e1e2c85986cd0646416c1f18e610a5614dc22e80ef046a1114aef8f85096e0bcc4f142898b420bcc170915d2286003c009856503e60a222b2cc0b09fa31ec9b2863d228a09cc3088564973b450c4f1d47b153119f633e86db245112e608c84b88c63096c57243978c7e278c0058b9d0e921cbc17a873b27c618c40779387072d2e764f183330602002c31f802305da1d0c177873706f60b7c9f180ef27512b6e0e1869915892aaea1c853c93c752f488f8a930c7e31ec011872f0f1e002c56d439786f231ec9b2890906660dec01186870e8e0bdc397960d0d66546c90983170db240948f8839689b32fdca118c30872f13641cb8b9c8c630ccc63d93651212008c3a382f72a3658340e181f30db21a644f18aaa8acb3e545d095631fa648ac2b286310b06339c0e0969f1be609f478f4ce79ab609f47164b3b966a2cac5978b37181a2cea591c31723e1273e4e78a32961b2c34a504b1f84124fa2586d4e507792c2e3b4961095232c2c8bc8b0d1646142c58f470f9cda4f4c6b34513ac52144c6738d3b1521172e3b985cb0e1d3aee7f08fd9092a3a6a57dc2c1099d2be657d850115f134ae4e793968493033c03c824892bb090c4ae45598e4a1562585cb0b1a552d7631b9140902b030c40a4b198f1a573a36ac6d52bc12c261b6906c95eb0c840054a758b7a41421adc35b04d929261208f1093cf090490049998256520a16dc0e505b50f261c883c892cb1c3c53a495da55655c2494c18324ed216e2cb900a8ab316242ac47ed842e1fb23e0c3712c8d169632386490fe515b62ca84738bd615f2225c3f909a510561fc8074879f0bfc02b91368583082c107968e85133a340e18b1924ca2bd2129d259188d071e5df9265178d04fe4a881f0823307bc0d181a9090d025e116880480a32fcc56295311846296c17e8c188047008c88f809701de242431f93650582008c3c796a5029e0464028800b1526117431f878f18f6101418f8445079a416c976873523e21a6452441198656008a088c50d159d025e31f837900470b049b28c7b0c7e0f8c3108909012e0144549800b022203bc011878d23721144b5287a906660464b049159211e2bda08cc5750f1a1224ae785310e1a1a6408c94dd25fa16941d4885b0f82071a08ccb5d16ca2e1c5c8847313cd008e08880ef012e002c54982c100a24d9463d863f08ba10540119609080a0ccc22283cd089642948a481191332531a011c2c1082a117408880ef012e002c5498051121205b40b28997080a11141e683cf0056046401180c3275904662b68b08822318fc8e582c102d63ac40b0809700162a4c028863f0e3631ec1f18405088a0f346a584871f1e3e7476c895d1ee9025e160936518f618fc48480970b2a24a4867937707f2206c48689651d76094c144813f022211743c690870ea65824aaf816f0aa20462088c451089e044408a8997250e050486282450a763e5a75dc63f0582025c4848c7b1252433c4b280ef07fa3aea813c0d713f1259648491fd02ce058422e89972739025e16082f3012e11444b280ef0c7e46e43d4890926ca0b043c696a51d7709dc1f18a9892cb18fc8fe8097858210541798096882b014c7588c551b6205943088ef4812f117421e82c1029e18fc38d83e3012e105403b83fb05164afc171892d230210047b28e6322be1e0402f951724fe295a496c613294a492a48ad19d122910561908097046a03bc22e82c126ca31ec31f8909080a577c22283cd08960f3c36d8297266e4764a4c94c701864a1c8a493ea812f117413b82c10c7e31ec1f1890902ce05ac0b0899706423aec2028097013a254414592bf05c653c4925841512ca0794717844e882b032420a8f0122b224b47ba4ebb9212058422e8167132e05ac22283cd079e45140c38e49209e4faa744ce212c361bf2650c913263e2c8652b926514c9244e5e7926517ad0b06489911f1226114431f878d05822a4c9b283330016) (ReplayFast.packedGroup 6 0x3641978321052e09646578e2510ca348c1444f63acfe5904a688ae5157a526c5e74caf81b20f8c71283f3195d02d605a8ab89c4b046cace4a6d8e8a479a159cbd113922fc205ac0b5284630045e78a5710122fc212ad0131f0e38fc7f98ed881b30a1406c825506420cbc19582ed05c20aca3ced19117ca484473142b38b424a8c77292e90c42013411f8277024a04ac31f90d318f64d9438d879d210e29b4ad183e307e60acc29b8e25023212d2159c489023657b407894cd258612f415991911cc6484402f42b39b5a3da474082b31ec5340e28c811094db31ec31f812b024a29b4af680f12586566c95a479d8b4218f43088c7b0c7e4a8c026823f21621e746a58d0303b2068c6e4c485292d340e072863f28ca048c3218fd08f3b1e748458be684ab0b8412a82ed01b2013414281251a063724715c4892d0d389607289530c86565a681c0d9024a0b8412a82ed009a0a146818dc981764f7c07881a712ba3b948954d0385da0b848588277050a44443ced2a90f392c2e381864d239129b60728a37897647ac321964c8f3b046c78741f98f42058e8308fe081b3036431f879d01b218840fc823f05da058c142928b14da38bc7728c550c2228da536c0552b460fcca0f849f099e36c4190832f1fa11e7606c863f03f212ec06c85a103f21cd43a085310a56482c63d93650c7a543c308879d029b114c0a6479da6ca31ec5b984590412113c25b8e251f76121a0a6c4b7080a389468140d983f208fc176816327fe456406c814d0f3926b63938e2b1f5125967d087251f451e760e1823f02c62b1427dcf971c7e10d47cd414d8b4e01542448285047e0ee422b845307e613ec31b82e12d0d03662d38055047e058ca0f93ff050a09dc08d928b1f221d5c298852b1dca13f424f83b907c6114c1f98deb2b2e133c6e487671eca0b849f8814d2a62398c8af89472aba406c4d680ab047a38fc7458db71f0229b406c81510f3913ee29e849f12ca13e4585876d09f545660fc9159097545e6b2d8c02a2b30cac08d827703f2122414282ed1e1e22bca73823f02c64ffca9882e1037a396cb0d84570a7945065f99161183d1e761c8805d0f3944de2c485811f4d44be3a7916d23493f4e22994ec9a0744bc1f041f9a7fe07e417693fa8a27422ca738d0283f30c84197832b05da0b840fc446980a21e8451d8fd283f342c40fc846908ae44da234c4690a263e5a89bd0b129ce4022881ce151f65413e26285c50cf61b6a6e4cf911b912c0e8308b029573299c623941d17fd14e6a78853894ab079c55c904e8bc3178452a8b629f231dac3b78750872f4bf47c883969fa331ec9b29260948f36dc76c8f21148e3e6a776c11b20c21ab47e88eec9f7b53647de963ca1ff16343ae8eb4a19f0f1426d50cd958630445e0921d17e142e651d86ad214b1c345c9c78d0ea11bd65c98f048c2f168c37a8617233541b65b88f989cff30046268ad3185a08648104d0d8b820f7a5a6cc07169a0f825c9cff320392e4672d8d0d1809172e2e587968c03521c3004b4796ee2e4c5c88b8b1cb22e1a221c443168d32b67478e7f1ae50f6e1ed83d9001e519a52aca550bc232b2828cf3d1f4e3d747bc8fa51d1e12744d7503da3aa0ed48c58296a0734f547c88d029a7b15bc2b385f89a0b4f0469e8d04a02347c4a75500b96e2011a7f3cc1f17e654c48b04fd19bb63f447f3500998122f445f88c13158651bc60a42eb85d6440a0a3d597028d110e5c38b4f08862e2a2e5c53b0ead13ee27d876f0b95401e60f8c21182e308c81e8bf297cb2fd4563835f17c9401600e890d12b502d65eb8bfd189202d46078fef988e176c6244fc5818652341a7930c828f551c0a3421384261dca7e0c5e11f3136766ce8dbc91c7238c7e090070b1240127e0c5810b064022787cdad1e36016c7b08dad2c863da2388c0070e21253e7688f61129e3caa72dca3b228e1ab2729c42f11dd387e21794fa96e32dc470f94ef28c113b627680c49c4b13147e24deba25a486a686ce251ca51e962c787a4990751dc72d82ad084e3fba31dc76d0ece18ea5c6cc83235a3b7a088cc3f0222307a5bacb75171932f69ff81f5291d178613b85e124ca32f25b5d40916d62ecc5b78bb12c3a342e2ed952299d3167c31e950f26ca568c308800f25bd2c6e31f936516352dceabb812e96d73c3ca118b6a8e231c442be4b6b96d62dcc52a8dea997b295465e45e18bc2343467445e18bc217746854f6d9e9a40e44d78fc0995b49946564f1f8c7e31ec40d957c96e32d04a778b3296c33db45b095d9284618b45b848f7a9fe23da68acc0115a6308caad8c4897034e8ca1c938296f3306c6118c051842396460b48158422523440a48f796f22e0455488f716ed34362ef8d0c95f3150c68a851915f12e7632f94888a6b14d45ce4a138a6a3c7c10e8a129fc33dec7d48f5f1d3e3a427eccf7b1e563b7a7b6cbb1171e18b45da4f259ece3e8c7d08f5b135e3cea023cfa5008e3da218ec90912163db418e4eeb93de280c35f8eeb13a13c7e29a8b9d15093c765e7901b17ad3bae4ff8ded140537ce45784009b97508ca704dc98ea2569cafe4d9d9b3a36b46df89af1b552b6e707842f1c191e9e6e5842f1b9118066f38ddf0adb10b46af417d9be605f42b6828f06560cbc17282f105ee4da49b386a326ce1cec3a389090c02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f6a234c4fd046211541928ef32b664cd4234467d852e0964804867d08aa56cc3d0467d9ec602d231cd3ff003a05940b6891f025e08c414480b51cb63d8c3ab81bd0956457c30dd475232116fe31f87a1079f41847cd435986b20cac08982f306420f3c48943598256044c17982e306420f3c22b898906b218fc9b28005228e4e0474c829723fe57921acc11306560bcc17183cf023616fc1468a4704ee16fc22b846d237e2624a328455003a012c30d80e503ca05ac94f8643229231941ac461b8b7e46fc22b845525e6220c24045bf9312115c22a8125025604f400e804b02360a5c82295b3130a00acb3c955f09124fa477690131f9e3e8cb2085db1ed90f3e1778113865e0364146829104ee046c08993772c5a0f8c1fc83fd0cf9044e06c861b02260e0614881f7865630ea089c0d90c3607dca0f93ff0462115c108962d020e04247d9845708aa220c1188ef3223e0a44a0f925d06420e048ea94df02250e0692e801d079e0ace26d95310701044e88f85cd1cfe47546fb9131022642e415941f783ee03641fc91bf05220a341f18277023619f20fbc32b01b207dc30d8291187515963c28c4c86a32f3c3db8bba83ef0364148861b05fe0c849ed962d03ee4ddc1758455046211b41468277023604942a7948d05ba15947e2835127ba3d2484585be8acb0364b1693db03ee4ddc30d832105220bfc1188125291a219422a854f08da09dc4aa856501ce0394860967306b24a7c8f54565a7b61154979853f110615922dfc4810b7d07de195861b01b20a4461d80d92c5a115409581250c3611b49ed828d052209dc19082ff291a0b744b992f3110618e48d181f71dc918e617f84bb2cba0d6230dc0d9051a0a4413b811b06420cbc1958639000a3b9430d875f0ea60d74b1694c9157208c483e84550832136c1c0c38118451d7ea0f80051dca16641fe85f508da47543af85bb00261d148b284b5090e352455c461b81b20a44146832f065618e48df837b25e60c8413b811b0256186c3a9c3e307f219f68458d7f0b7d186e0028ee515724fa422a88830c3516fe2df8f2f0cfa57c231cc0d90c720f8c1468291023618fc523466988fa14fa31cc0d9065e0cac190828d0cd218e422a87528c7358b431c835d289a3ecc6168d2307011d7e2cc83b88cd30364197832b06420a3433484590ea74afc55c4669825603649ed829108aa29d42b2861ba1161204604456584ee0e5e244835989023c021a7c4291fd90b6eb1783b885af31ec16e42678ebe54220c3d061202501c60388186821f0cac3108753196628e454740d981b20a5c69d8d15000a30f417f83210c36043c63d936505b6099c13a800f0032006c941919d05ba428c9ff835884cf0a5c9b284530aca0f8c63d82ff003a042c13391ff05ae2bcc16e802b079e0d3c073812b28ca050c4948ccd097619a41229025072d0b6e087936518f6036414b8d15000a30f417f83210c36116416d85d104ea251400c801b2c6e0aa44aa42db821e31ec06c82971a7634540028c3d05fe0c8413391ff05b6015c48a82d780420b5c84942db9a2a00148ff80d9052e099c30d8459021a043c9b28d3b187a0bfc195832102563a64a468fc50286519416d84fd199a566c28942db987a007406c82971a2a04ac087800523fe3a6416d93cb055634ec195861b02361d4c6598dcb190e5454ace4dcb848a409481c4d3b81b230f417f8321021e167c69d8c549aef0cac1978c3a9a77183c40d936518f60a5c64c8275001e006c16e8f1f21464ffa68ac63f021d30f61908c3d01b20a5c99b8e24987b043c31f8c3d03ea326462a90a90c360dc400291ff227a326e34c8400987b043c61e863e8c37043c22a80d91936186c6ff863f0f1a4d94118832105fe34546bb82969a2b049414b918f25cd186e06c829704ce115c22a95b3021e326c63d810b26ca005c2bf90c304623bccb50863f0f1a09dc08d82ff000a4b9c8ff8fc50286186ca3284c91f2a3cb264dc10f0c7e1d0ca624c3d86e2001474c91fe98770c8448946f5a06e1bd47364253838e584c129864d2bf218b468a8d3a985b30046118c4d185a2a54a6a438197e6301452d8c21043e342c1c04913922632bc8348b2103fa30ec10f8bfc987732bc83481fd0dca2ff44238c9a90cb1e348ce8750822730ec898811310ca1cb461e4be997d2508c2a692c72ba534ee75590ad17f934568568dcb17f92fa65e38c29187e04446068be8995f58fc6004ab986ba10040e38913157259f43268caf0c5a57e41bd94cd1a2a176c9a488f517f932bea0590ad18012fe65e58c01184631345698a9524392196089961d0e5a342c61c45cb958a30642848c1c82272ffc5fa8e5917f1043e19580d9052e09dc657812502560c841978f6f0ba23eec17f948d021e16a469d8073048204ac092948d2cf21724869960f02262194a188fc528ca131c86b8e65096e172c30d410f809e0fcc08783b89f7701cc2e882411f76444684594e71e01434e22b93cc9f77013c1f9942f21a6044c0bf9464821f09042b18fbb05ba099c087802a9f0b422c7964f6f81b23892796c7a11f0a16fc7968f2b28fe3dba869d42f2cf200ac7d780bb00cd3eee2af8563231e0b727c9cc1317a22fc49648a589eff3dfc1f48f9287771dbc1dd91fe995f036414b811b195e115c22a95b32b393e8ea858bfe995f) (ReplayFast.packedGroup 6 0x95c1f18fe1174e41448828253017203c454a425384a62cd212bd49d0b7d094e5968b4316822cfc5958b2f167a1afc58594da837b039409280e7003a08a409196230352414c51b8dc8830f0bfca4682dd0ad609bc0c0d1f101e72cb45a08a4303fa2cf2042c04706b208a41ba82ed06f60dbc199808506ba4fbc9ff810b021a07b412984fd0a524c3c59d408581ce049407290fb062a242c8f8894080cf06a49508f3f062e0602023c35900ce095c023818706020c7c04293ff295603cc170830f202103ce3ab82ff224e402c20083e308a6136c0798e110a562f9c1664085830e0c7c1ac8067008e1d5c27e8257010a0b8418791f121b10216979812b030e0c7c1ac808500ce095c17f912721e20134957855f2bda06147e9875e810b019c0238005030e096c18f825706b209b4170912705121d5c27e800523fe4ffc0de913d010a114c1a94085823611645b88b91087a3f9c64180850c010a265988a4315422cf4a0e835f165e4ffc0de426d800a0fd4772425b9dca3ebc02683f4830f019c023835925160cca078c5dd17b2299c3188bc881732f4c144825b1785011e1ac826d063e061c0c59371045e449c170825700ce0e343b380b927fe507c5b993f126de0f8c1a680472b4232b467387b503823f84a1d8ad08173449c6c690f1009a4abc2b180f12bda02f405c92c3244a2a4429e84bb090a28e4792426d86b20ccc1808257030e449c170806704da0f8c22982d127fe0d2c31b8b2706a7136c803434b86a6011c576863885a30d641999127019604ac02680f12bda02ec05c831506a61504ad08aed20a109b689382e12016449c02680f10bc202ec3a9418784ae019c1ac82ff030e0c7c0c5822f0592159413691f1275d061e03382ff06b2046c19983f505a2061c1f18b8d23e22a947688dad1cce3c6a12bc067223e019c1ac833308ae115412b834b07ea0d6e8f894e716650d2e180845705c2422ca7390b90599061e17f83f505a247c40c34257a24e0bfc1fa82d123e22ccc0c38469237201f4518814b04273dfc6da4187954a2dc47b4406784260d640c3837706660bb416f835d0236019c60391f116d60f8c523406784260d640c383770666001403382ed062e1d147468f9b09763e5c5d58401085e5372109c18706ee0014176806705be115c22a823106b20ccc2ba811b0aca095c10991f1169a3e12109c78d06b20ccc18b8a6c830f061c03382ed06b2084c117831f03160dac2b2826d23e20d2c229834d9226290a1a5c36b166a08bc1ae8b7301962452109caf106ba0d64199837d06b60d341a583e308a6084c8f88b61220e3f62109c31704250d2e2f08f98830f0bb403382df06b208c422b834b063e0dac1c5818720b647c42b284f92d6d1596084898c89f3115c22a90d32b324cfa1a5c45708aa08c41ae835906660df427c834b0c6e095c10894650216136c30d87a11605095e0c28315278e47c412b44f988ae11540c38f530c35061e08d87a1030d0a7e2f086f480cf0d64033829f06ee0bb427c8d5706660c0416f82ed236113e6199835d009e04acaf6831523e2541a14fc371000a08c422b829f212e042c494812e853f115c22a83770666001416f82ed23fe186c14f8d5716e236ec7218edd1d1e3d747d28f3d1f064704099839100ba4d3214fc45708aa08c4199804f27ce57b491d8185062a14c48f88b33168e403c12acb710ac9019e1ac806710ba0954117818b25a60daca0f963c84ab2bc4176811b06660df41a5834d04aa0aa447b84f9152214f476d8fa11f123fcc720425582360a7c095895f08b218dc1f9825492bf4afc32d93b290bb0d6403382ed06ba046c1ad822f063e062c1b5885d07e6567242ecb7310ba032c8f88b35122b2cf4597923d15410d6ea1c8aab15224bf4593406785be0bb4118845508ae019c48a833306fa0d2c1a6829f0c3623dc097810702120d6c4aad1f129fe2cca47bc04f28b90a7e085829f28a204ba033c45705da019c18f818b10ba47c45b88b351686350459f406788aa115c16f82ed06ba046c199943900ce186c47b93ff17022dc437a48f788ae1154118804f2bda0c548f888f680cf5aa48ff804f285e019a494c04f1f5d24560c5836b212d244e5a08b2f165a2d0c5508b2b167e2cdc3bf86bf0e0606640b9895e90cb21945af8b9b169630345d64865a4ca2d645a28b672cda2db23dacb070bba393a3afc5e10ea741447ee467d9f822d8a31cd2a9059b0b347b0803f1d01189e300827f1c45186e64094c08acb3e942148f8a8703364c2cf900486b30cbc028408f811e1ed49e742b38f021592089d5b51ef50146089805105e60bbc19582b326ee58b422b8c3a8567044c1ac805127fe507c17780b5003a0cac171832105e60e0411884571de608447de962d020e04247d98353250e40f415944698a621d5a15ace4508663df20b6c773062e55aa028c11305de00741ac805102c2059cab341659866176c61a405180a2044c17982e306420d640b2955f2c1218fc9b28005052e4ffc13a81bd05690596089835905de059400e816d123e11a417982ef03ed11a6118812e80a3044c177835927fe507c02880b5845207c40b0816714a9014608982f305de0cac190805108ae244a028c11305e60a5c12c835905de4ffc19582e30642053c31c93910cfa1d5c0de84fd00a211a405a86270c36)) (q (ReplayFast.packedGroup 6 0x2b54aa58ac10bc7547c2f0ca3510961f2443e9433023d16fe51680e108a22b1c562826315a21dfc322862d0cca233c4688977109a2b34a8f85be84c72b4c568826315a22b4c51680e108ae50544ee8451158e03f43558ad5158a087432287790c5a199451a88cf15821f241989667154116fea2d8ac08b6f0cb45604263945a0384131856d88a22b1a131ca2d0be62a84070845713ba021c10e85cd0c8a03f488a87c30f9221d446784410cc6504c1fe80ef158a10942b640e1959e088432280e104c62b445698aa10bba170a070cad10dba088432280e113ba2b144b5800515a915269328ac084c749940cec32b1581038611087850c8a24d44988a3f2bf6228445388ad103221d43e388cb0cce16042a4819d1576196c5638f0911da4d2c5738081085a02c49e787bb01c106762c0822101f619c488e89bf0242016c2d88609005e02bc04485e5116e207c3cc819d04c605dc3ef4549914e1f1c0439253222a2aec32d8ac68a830c7c55e44f986562a8225cc6112c9d12462488785176d12465d8877f176511b611088b9031d06ce0d9890488d30fe4441442b9846308452d8b3523ba307a081c94d2435037e06f8102871757d43db436f8d6619421a6cf9509b63062036c76b2c75011699284da80533b647ba804100da0d340228353001623ac01485b70ffe0f8c17d87bf00d2028c08d812d024e04a4592813d1c7e090ca08890680db01b40a0c295001501b67ba8ed906de00a447785b70ff60f8c24088bf0b7a01b417b8b1d065e122417b8f9d09223e3c0a093811f3611b447c8f8726361c941778f6480db16f403685970dee17ea036c3810b7a12247ba8f9d163a12447c7951515d211ec03691f486df3dd476c827728f60dbc7ce96952682108424883e309023e3c2a48ae907031be42fe436f8b2e1bdcb5a917a86a70a2c005434da61e539c2db434b8932394a168c14510e10b3629284711302154c3b69242812300cc04840a5814a09b41fe817c84db0294b5d80a5065e458a12dc32b014d02960528007246a05f422f40a5800e48d40be80a500862b8405141fda48a0bfa052c00715ea18fc8fe923502fa029c197832b014a1a1c17882f70e8e546c78881c30d7234ac56940a5a46a05f49b2914f08b64afc31f91fd0c42029417d8069088a4b2ca58908b2d85061e17d80a483030bec2f1405f9cd24ed4725400780be4e1c003818102fa36c4237804f1de9017e003805f05ea0b941788187064206040be829707e6167422e863f26ca3a243598b0c830f017c2ce82f705ea0bc431f86b30e8e1cec39781f3030205f46d883bd0ee6003c91891f103862a820c0c45f000f017c2ce82f705ea0b941788909000e05f431f8c5526ca206c359878d0e8e18441de85530026081487b90250049001e02f859d05ea0b94178911f030e0c84197863f0d6647f431e881b242e001c0c0418780be18fc355818680bf017c07781fd02fa0fcc6d8846f235202dc22791ed08b907f60fe805e84ab27cc4f78a0313922742129cf5d1b5609fc767416399b631fc66c8a111362297a08ace771d1e09fc6b940a593ae38fa02fc0a502fa36c462a863f0c22094c58a8209156e02940be825308ba36c462a8611162a04541f98759087a18fc38d860f07c6058c12a90a905be1d0cb59816d00bd09569b2817d00460cbc9d091272021094e0528253065a201c0114253814a05f462a863f0f1a4d148fe861126ca31ec1f981630c42094c85482ed0aa60824861825504ae47c42158f4084af0c5c137425585da0b7c1ae8d5708563f248d88a5b13922fca129c17d0c7e1e3462a86130c1e4d942cf8db10c422424843802321620ef4197832305fe003ca1a93d923e2093e59f8b31148608ec59540a588be058c31f845b049e553c052424f8c7e1e346d88c55242e18449a2853127d212d41048ce9098a113a052c63f23fa1e340b194b1049e42a42a98209014a3a34a738b0519e22864546966116f5029631f83712152116c0b1862106420cbc05282530cb63a3454742538c7e094c95e40a5888a1bf43d08e8d0149094e227904f1f2a539c6a8424f8c7e47f49b28909049e1684170881b0e224de2127c63f2372058ca5882ff02963e54a738c0882c7058c077816b255a05f40fec0ef03f347b422f416385de058c0be80231b263ac499c889b0c7d058e0b19346837b1e040fe4163865e058c177802308bd058e0b182ef037a505499c87910ee61b2c9a3817d070218fa0dec023030f27d45b88dba82c70bcc17182ef06420cbc1958023294e058c31f91fd2302060614b825929ce28ec7c94163865e0bbc179863f04ee008c8dc85d5294e539c54c40f193622f7205cc44f1d12093a042d05b291e082ca88406789763a345d54047808e021492e8085003a011c11481b706b2039c09280e501720c7c485946523d64bbc0d489510eae03c40c0879700ce061c170912721e215842b1912302c6301c25c8119292d058e18b85d1192e1e842298162830f0fd48f88e4d2a0d06060d481b708aa115c876818105c2449c30d81f883030fd48f88b3504aa2cea078c26b298502e6023808504520d6419990590316447c3ba87670172069ca4793f1030102e60238359066641643ba8379010a447c0c580e5024a039c00e8229036e4c140c382e1224e43c42af85610ac606f48f581d90c86) (q (ReplayFast.packedGroup 6 0x5bea6b816f03f61e340fb41fb8aa607da0b7c00529ae2bd404c87410e6a4a3c97382ff027a05bc29881f683f32dc48188ff91e0a4c3c75188ef0a322cf20b3c63f03f607e42b3854103f6059c0fc822906f607c20fdc167297207e42ce85950ace18fc07380e503f626249bd8e61258211fe0948359282e51920fdc1f90c7e059c2cf859d0ac6158425d81fb0352068c8298dc882cf52e40fc859f0b4216742ca85670ac6157c31f91fd0a5e14dc0b381e503b204a407380e528ca190c1ac847f286e3e548f890ea82cf07e431f91fd0a92548485485a10ace05840b3891f27de35dc005454983f208a42b3820d09f204ba2a0d3ff09f324ec00541f98b3e05f40fc44dd8aa212ea1f7c2ff014a0db68ae812906b10d060f981c301650cc6367958286530f8c9e18480864f4924b32960a84c7139ca3842498d9a1dcc3689310816702cc51642338c5a3e6a0d0c7c310ea47e206ac40923f102ce05980d515a5067610092dc8167067455080b3159e1e04110854d114a238456885dd1a9e1d8c2e1419d833a02cc9328ace826f19bc0998d7481ab0cb40598549159d02ce0d089dd08ae2b4409b80b30d0e035455d826315962b0c4c8854083430c9c09bc0d51576098c5658175158204dc4ee81a11586022496b87d90f8e213a0d0cac1026e27742fd8ac101aa2aec09b89dd01f6212c42487c910fa232c2289255158e2b14568864b08821e1c21692f4831b05d496b4153843e562a09bc4571586098c5658ad10f0e035455d821f0712212c43e892706d902ce09b8aa104c62b2c0598ac902a62b4caa2819c826f098c56580d5157604dc4ee80fb043a021c0d09214826f054c56980b31592098c565954515820cac550813707dd054e0a989dd08ae2b0c0c6808d065e2a820c6c18d043e16da0c6c15313ba115c5618263159602cc56480d5157606341b64153865e2a84043800b1b6d02ce06a8abb04c62b2c0ba80b31586054c4ee821d01f6022409095790f8906868fb87d8832703ec326896882a7035455d8263159605d40a98aa103262b4c1b694a326d6249a0c9cad104621e4419893e923ce2b0422a8ad5158a1494563862d1f8e2b320a9c0d515762b443268263159602342ef845504922b1a09bcad10bbe098c565877f295a0db2059c15301662a84043811b15a213e4119856c8167115c4ee81370be602cc569413781aa2aec56880b315a64ce41988ac5158208ec310862d15aa14c4a9a40b381aa2b4455d8263159624d449880b30efe098c56586bd01aa2aec3268ac125aa552c2928ad5158a2b3431685fe81671dfc35e864d01f608740ba951f25ca211c42588430fae223c10187f5032628f405984dd026e0d0403c8081034103561948ac101aa178c56840d584c62b2c56180d513ba0ca4560817525ae1f5c42385fb89c62b4227cc9dd15821e1c49c856c81ab0ca4560821f04c62b2c56880d51542547c42387d707760fbe22b8ac2877705d46c340d584c62b2c0ba80d508ae3b941328ac304b22af43638793105a224ca12836c86530c9c0c589dc864f2b441938ad304c62b2cb2f84f8864f0cc41938ac708aa2a844ee808708a2186a193c33115422b441318acb0466277422b8ac3064e023443d8abc846708cc10e808701fa04843e187c910ea233c8fc8ac508122b3483e8ad50ef218b4966426381aa24cc1318ad30f221b3456883291586115c22889dd158e03f43b986a715aa1de41dd8331158a2a843168ecd2ccd0eee5688329158624cc1318ad301aa1e4436687730d4e2b5422b89dd08a22b1c10e8ac10b7e2b12194cad104c62b4c366879101aa0ca44ee8455158e0fbc19887731542177c1dd808d0bf50eee19882310216447c19382c500160eec65e45fb95422aec082832710162af21f7c26315a60ca44ee8ac515a2115456382311582087c2fd8abb0f0e0e242df884b15aa21f483e83ee8bf711543c891e707c61b3406a87730bf656cca8884cd02fe56942738485094218cc99c45fb81aa3b92194c26315a617ec560811b01120f8c30983290c37029c6db461395a21e1cab98abc8bf7098c2a0c32d15a5098e56885411582098c56185e388a22b1c562864b0bc6054a2dfc64b137915061318ac308ae27742288ac70d2e13e21f7d22f1599098e13183ef13ba067c5608ad113ba26c42a043ef95a2192c1b6c455158d098e56894270bb6232447083ef04c62b420cfc21d01121e0cac08b5481ab2b440cf8ad301aa2b0c2ed8645145a0db41f7c81115810db60cf8ad30c8a0354561942711922384131c5db0efe3bbc2a0424982ea0fbc43388690eb62324333419f945a2b4406a8ac30c8a0cbc1968aa1158203862ef881081ab28b407080d502a7115c4ee40d5945a03842288ac715a203f410e85bf1592098c0cf8ad50d221dfc32289350c7e2b148ab862d20f60354332903b1ff6232479990b10b46585c4708e051e0e3af437381530491067e1b689dd033e2b121b6ca2d08ae03820cfca2d01c211445638ad104c6191410e80fd0bc62b0430988cf2a4a18842fd91f910ee21fc44c87cb023e10d430d8acd033e2afc1b6911e8c37038493883248bf708cc2fd4613945a03843228451158e2b442f18ac1046603f443e84410bf7102483e8acc8bc703f410e85e28b7f2b4451680e108a22b1c3228457158a277410e80fd0b7e) (ReplayFast.packedGroup 6 0x23e1f4805d011d21962c1886491330cdc44c48b9a302365c3884899941e29dc5ad48658e4e125c432487fa6ca17da43dc5890d36469c47e4877901e207443b4879852243ca43bc66f1ead21c675785e321e1187602691f2836318740d8933c90cf1fcc2d585f890cb1a6c8d388fa90bb0bcc745484f862a523a313c6271f3120bea2188a511c21e0457286bf2c8a3b0213dcc0f14b2304413d8bc08573193415c42c78efe0b1a416c14d0c7d15ce2b9849f077a00440099040902b3ccc0948814903f14dc297814a803f04cc337801e8aaf1c942ab481587fe05ac99641818b1a06020a6c7470299204e10f838888eb004c23a47bb8f1a1eea087c771021d037e1cf80de8a6b284c2a18534901758c48b544f1840a13c2403c22912a504fe00e813e9007164498e4801803a57f20d5c01d03551f7e35495348f7f08c429294b28f771c2cadf45f1816651ac4f244738be211ca10bc215042e08644e947b580ce206a3ced2bf08b11e4e2f3894a8cbb1acc06c460d8c1a19722e2c4d1099e17141ee475f84ee002a3a9c22524661362379c6f30f0e1df469746f399961de46674485891221e223bd1f1052e2cca0a2d32309ca15c422484852792051201cd1b30de600e20e8c47712c1060621680b11d6a0744303842d0302143c87f473587d2024613f805d0066024412690b524d617ec10e87f70efe4d84b004723905e2412387d49501ae0d7c4f841118166044468190e28dfb1b3c5a146e7809603b2368d513274a17d2367c723135a2592363cf671eb60cdc79d46a783ca1d5a350d2ad02f909f613e8803276d1a560998631838a12641d5c03f02be44a41d54575a4ba4ffca0f80b484c708c413191e689934cf4aa981ea87df013ca2c42c194fe1dca064c0d9013e4ffc064814d028e014434a801d01b2027c033936518f618f4843861123de51a41d782c106b2449a160c09f00ce18f430891ef1036497c00e8b1b0f1e1dd42299365058207c41f7821126e612ae1ac833287df042c1ac92d920210b063108229193212aa064c14d028e398400e80d908a602a403387a926ca2c6c40d90870f1e326c1d782c108ea247c26980c928a9051e04f806706b20144176809f18f64d943a1814d023618f4308934508a647bc17784b5028e1b3436c8630828f121c00d83e12b39036606c82ef01b2051c1bd8d8d029a31ec1d7942f08de47bcb498911096a1324a3241479c5a0366028809f028e0bcc06c915c828f31ec9b2845326ba04ac09284572516053402886951c5e398400e809f06b20ccc3508ee523e252a4adb86a707de0c4416995750aea039cb3c814707a60fcc9d345758256114c244809f02364bccaf68999075e209c238857507c23cb2353c98902d647bc5ba88648d4350dca8c8d988d2b4ce444d44aba99a10043ce8be880a35a742f9809f00a109be2c7869a829b053413787350e820a349f186f111b909be0a687350e8245343a685370a62027c08d83590d2a1b74a0a93d12882264c82d826f0956449c97981f51f9e3aa405994eb03821c3a34ac8dd062f0c5c918825706664bcc0fa414d8cfa5a740a6809f02361014893959c829b0fcc3a0867d0e6a170404f969d00ce18f440d845318f61d043a6852b0e6a13f464c814d05e60b8c8f89181167519f604f8358829b027c0a6403980724d42338c2150432295a12bc76d0ed2453412b46658a121c144dc465b8f0e1afc45a84e28c83023410f87870bbe1a541c446398d561e2c4c344b1896242fc25a463186ee0cca30dd2730999183e30786408c27127475345ff838202ca2fdc58704fe06241f48f188bdf161c13f83e900ba02422f4c4e50ba9178e14783588b6f4c2419b8813107e0d9a2b6c8010b59153690184e28a93004c1db4541803a1e2c2f485ef2bf9144ea8e944289b3047c4df8a1286b71da4b374103803a040a187c01d129a4882144c73d0e6219d499041a3841a068c4c541fb94be34646888d1b143a1a5c5c441f9803a598c82a41f78ee238bca8d806c830300e4993939a82df00e40198d5a82cf4c2c460962a828743bc06281ec821f083c9f04109a04e3062033c067014902e69f282108143147c28c8c3080cf18fc050859d06b2043c050859f0b4216541ad810f00ce4bdc00280a102ce167c2ce85950ace157c0a18e61062e48c412b84fd20b60064084856525e62314118944d0172251417186a10a25050e08792f7000a02840b3859f0b4216742ca92c1298e050c56c87a10cf9050ead9845503f202ca087c0670142059c2cf85a10b3a16542b0840506b2043c0a1905b062e23720a1d2f70b2a16742d080a106b247c422b94ea821f0f8c08791f115ed043e97b8e61258210141ac833308a6115c002830f234217441fa88c52b5a415c1448699200d019e97b80a102ce167c2d0859d0b2a0d7485482ef0e86479c087806706b21d0c8f382ef09764bdc1998b1d2d262c8c5d5406786460cbc9fc8066821f4bdc987835929ce5022050c1670b3e1674310809f001602841ae90a905de0cac14584bb0c7e1d0c4d491e7219a100498384d8814318fc005828b06562bd4049809f024e04b409481670b3e16842ce85950afe157c3108005135205bc7a1892d05521c341718143102a12f40508459128a132c26394c7021d0286005809304ee027c09693e921a6422c0c082fb0141)))) (q (q (ReplayFast.packedGroup 6 0x122417a81790b4e21c447d80eb015a217400080310266008c9f988230fa2057c0db8f4f003e4f9c80f405b82f2013407588fb0046217417a88e30372016c055807f27e6208c3e8965280ff05e447d80eb0cde02b4000802310ba0cd419b864f1ea20fac12f83631d3d016e075885d093a02b4000803111f604cc11e802303820cf402d807f103a4fb49f98301066e057419a864e82bb3d2c4768f1680ff127401887cd10a2057403f8612867b0e3c099823d0f321e8c3e688d3104216820e0c38f00ba0f9c90341b980463fea0bcc023067a217403788fb000202b407581b905ea238c7fd833f038204cc24e8a97075605e43d083eb084e4c947a8433f8cde00c40998e751cba12741f58865152e0ea412f81bf10a21c843f488f6867b008c17a81b911c623ec075866f015a01bc42e82f30e4a08fc94487a51cad08fe39281c1122616dc11f90c90bc63e547f685e91e8d097e1f587a4847f10b44604203917a18ba0dcc85d11f603ac0dc81cd8b1242c424480ad0e4a244c71f41b980463e6a0d8d61b230214f2080d5ef010e53aa075c2f51f3902b61768f6480ab1114870400190ba23ec099806f00460bb417082f50002580c24a80eb1bba22646e6849d00aa0a640568d5d036248246e881b7084a0eaa056c49d007e0e3c3378133086621ec47e8d8907561c7c38e885110ae08540dc881d11864fb49f992fb02e6493435f8835106e20cc414820311660c34056860304bd015603780012c060bb40758dcd092a0bd46ee885d007e23ec33788f3093a0e3c0118899026608f46cf860900aa42546c483ab10a2215c42a8215101e20743f988c3117e4fb49f9869b25f605cc19f833d0e3e08fc0e69627213e0a6c08085a5288d08fe36287e50fc220a43fa85b30619015624a82ed01d601bc6cf86090002580c6e682f51bba217401f88fb0cde23cc6eb802311320b8421984251aba3744026823f1ba647cc6ee8dcd093a0e3c337823d036e07840ec8055113e1f3444087f3260216ac25e83c3293a373a137c5fd008d08fe026806f01d60bb400096031b9a125417a8ddd10ba00fc47d866f11e6375c179823f0ae247ca075c06f05ea0bcc42e88fb000212543008e072c0619bc2c4872501d600fc24e90c9135e244c13781b71ab223640268859290a47cc6d140eb8e4a19bc0998da1135e0cdc00f8489093635e444288f91bbe37942728d5f036e03ac29d4601892a0004b01885d11f604cc037802305da0bd417986010c621c9431b90c911b918de0db920922dd18c66f48e0d15b6162c318460180de0bd470384950002580c47d806f10ba19bc2c487250c02234c34d849d1bc5180624a80012c0623ec037802310ba207444093f3066a193c3008d5f217618dc6f046018e4a19bc24e826f10f6235445f931b1ac617542f484d72c4a359224ac0012c0623ec037802310ba0bb417a8e0f1bb6379c4888da9092a432444f87270f9a1f3c705881d1102215c9f99095066a193c30085d50bd2135cb128dfc92230bd4011806f1c1e217400096031bce127447d82ed1bb60cdc0bc93f31ada208c02687d1113e06dc00f91f31bf112560db81c1241235b2000c02300de381403782ed1baa0f8c47d806f0046217417682f505e61254488866f0b121c943d289150002357c0e089130b6e126c6d08de50c6f17a430088c11bbd000639285890cde0f8c8588a4509121d5c8b781f3135e1a6c48981371626234c6ac8d69000210a43cd8d6307fa0fcc31b8d6b269e358248ac85d07c6244447d866f0e4a1e9424a806f122a06dc0e29209124e42c45228489135e369a3d2c03f093a1e92493d2091b42007c30e8dde922b2444392849507c623ec037885d1d3e245446e89271b4224a619b88f8924f013403782f5047e21e443880bb1d5e48242b094f303c22bbc54e48dd8e4a162447d806f10ba379424d88dc922b01bc01182ed05c20bd42d390b110e212246ce491180de0bd4703464f85ea244224ac8fb00de217417a8e071bf6125485d9099135e359c4698da5103a21c405d93f30ac2193a489c037038204da488d2e110e115c60f080bd09ca4c8c0a284490ae228da3d3c7a71b8523ee1708f5881d7013487780bd08aa03aa47cd39327e523de40e93f29183181c058911311823bfa476c28520b5168624e85a08aab1c94337869b11aa22fc2aa48dda19204dc0188dae8d871b0c0ac8aea917337540e08d66845708ac0f548998b12163c7e646d78ec637b2247ceb90936123c81645ff84324e3a2f1cea126c6126481a4179838200dc099866f066e05e40af45a18b1e04cc33793aa86db3eac7fe8fed003e3d1a037c28f001501566ee8dcd1d3e3702011c0a50046217417682f30bc64574037925d1ab617fc6d64023814a0bd41b6802300ee0bb4179925c8047008c03b85a10c420bb417082f505e608fc02a85e30dae22640be811b117218f431f93652286114c308800f2516326413884572d3a533446e91912a622f9473186990c9631b244cc5e31132008c03b96bb29cd226602a802300ee168417682f505e61b5ca87863f26ca5aec8a1800f1132046c9ff91ff21ca09c446ed2a92b423c3a44cc2ed0dae01542d082e1047e22e44eb8e391c62226471b47a58f4a3f5a2f1c2f50bc6029202ad15d05ea178c0774023a24e0bb417a832f0bc601542d080230771) (q (ReplayFast.packedGroup 6 0xdec92e4503845247f45b9800b0132024c1bd880489ef0dec826446b8a6e0eda230c1e30d4d0c3610b881f1f290b863c089d1044205cc170830d114a241427e8461140a0de405991bb0a0a27e44fe870b1335118648284fd0d7e11ac968850313f202cc4fe81a919690c3617086bf02e61e043eb882911c24484186964506562792170c173044227cc2308a0509ee18dc3eb82e1031e02cc0e2941c8c6f27cc42390c685c305cc3eb882911c2063c0a7837b05c113de0b99161232e11b41ae88a5029e13da230c6bf044211aca5b89f9016605ac23089fd0a0645848cb835d114a13de41488e105c11186a5b80b304421afc23589f9035214b431d84f720be18dc23089fb253a465a31dc71713e20d84a0e4637a96e02cc29681a909ee417c23089fb248e28f43938b29112918c65218b3d27762cb21a7c34f1df518be1f9908880d30fec03495ba8c3b165c2de938880c7018c96544718b2e543c9b2863b0dda4e02168c4e508920b42166c2cd0ed211c230dc4cd15fa133a1d8c3b1111511c63b3847083db14a40d4822d03d9019630d961f2719018e03280632139185e3a0863e8c27019c31e458ba55a03648864287850e002a01dc03b0b164efa304c2170646578a1a7ce1f069e3fea05ac375016a08aa301c5110a0e30fa300d0d10ad2434497f953e87b350a41ec94d3034e44922f4ccdd1a7e0db469945e3992a328c6548c9f194e32941c187010c96515a2f0cc8f18fa283464484bf89c612fc9a545b7844650fa2d9d47b0b57503c7cd45a7a08610122d2c99516a916864d088828ae3173411f44c389fa2b62135c26b27090aee10f817507761f543eb888d108e130c3ad838884cb15c41328b390576115c1cccc330f0e297c409884b115216d461842bb98661e1c52f88131092232c42588a91812477c2da8c2708aa30c2132c57102f62f142d0839904ca096415d8457065e120a1ccc2bb0b4a3b9432a8001052e11cc33c83fd00020a5c2cb82e50b9a042c15f87b51dca19543b792bf08ae0dfc1cc94c32836260c2d382f106ae076429d45a78ede1dac4ae83e305e21d548a9894e8733115c52f821f1dca191408593ef27fe45a427a88f50d32346215dc5a518120aec1cc8ee52b1e000414b4399851a5864a7342bb8dee53fca738f5307320a5c13482bb0c2d169608583530126027ca6585a5013e45f40a082fa8b4b027c60445a1978a168422a867d02160d640a092a7239a0bec60445a18cfa0d641a9879c8b3708a4b1a898f042e5234015458f8ee61c2c82e458982820d642fe45858c7e3e6a2b8c5850ae20cb45fb45858b0a062c5e245858dba297c62b8cd90efe161465c85db0b120c8463f8eef1012239412c88cb1dca26a432281c10cc1162665c8a5f16d217f40468e0315ea0cca2c2c09f14be114c000858508ae0c841ac8cd718fe0bc40de458596d2115c66c8cd114be44fc66b457199b6062c6384555ab2645da126c58d0eba09320c0ced91f3638fc7cb81811f0d123e6008a5717fe26c45e7448d891e3ae475f848d1d6514e65cb8ba316d2487c4f4449b8ba20a5a24bca5b184651144fb4471a5b611c469c449583a658d40ed89a0884f16e434f434b9d363d9c7b08ed106963daa20ac2c90d0e053c10b44038a36086c96890e72ca9080e24c820287cf45141e1d53d2b49059653485db14cd04de0b28c0881235ab473b8e851d1e35cc09b8090875f0874920438f843e4a321b6c2230c9603f42f084e286cf02cc5f79178867f3dac71c84331ec10cf63428b8516ee145c5bf43378d7e0bfc83c8d4e85ff0854a4f42e18f663dcc1648687042d086610c8a7c853b1a8c358857c85230ebc02b427da95e411a12fc4750cd2134211fc75f2a5d000e19b858d0e5218241b3883b107e203c3fe829d0006428211ec03d1079085e00082fe8407125c75f41cd843a478c96b4109821202ca0e0ccc319ba18b466c41b98b6209f20bcc04f24dd057e201841482bb1bdcac7415ba58a17449cc41378b1a161c7d240eb865e2852056d2a51fa901fe2c68f1280df085c4f089ce80b71afc7f140458b0a214a011c13302b5007e398873d2299000600f8979000201140dc4001808a007c2cd829101d602b442e8001006223ec0378023073e016c24e858f0fa5016e1f185f90b7a21ba022c01f0b360a4447d80eb0cde02b411e885d0b121c94022805b11a6236442c813700fe0e3c3d2909507c618944334137803e0a44879885d11f60734075405b91f602b407585890e4a19bc34d8489216203ac42e849d00b623ea022c0eb015a23ec022860910ee080a022c85d11f600040758589015a1c9400f82910cde008c09b807f093a1e94489855507ce43cc71a80451cbd04de4bc801e80ff217447d80eb00b702b400f82f505e621e42c4823f1cad007e02d885d000203ac47d866f015a007c392807f04be00c40ae817905da0b8417a82f31fee04dc2448f9502be06dc0ec81c11d5e193c29c904922564fc4085876f04c507064948f4682bf482430e836c826f1c942c489af026e3d1c0db920880ff016c05680eb003e1c940bc88fb0cde01bc42e807f093a1e9486489af036e4824948415d8e4a162424d81c5026d01fe7bc805b815a05e401182e105ea169c43890b109124f1200fc179015a23ec01182f500b6169c438801f066e3d3a00fc05b2162) (ReplayFast.packedGroup 6 0x582491889e28933115c0524483806a18fa23fd62d237e315499791d508d70d0424f8160822304447cb44618eae1bf2213c9f51b59108626884cd030611a220bc4e709de13344d08468877b4b148479073029626d44e595c28733127c799437b8e761dca05ad3ff283e02d21bcc37124b50dce2e4807313cd0d2e1b381af2a1a15f4151925e867b1cc48e9413f84524a0400e967903e605a409f4329875a44d218ecd81229637ea186c00b1b750b8688c8e8a8587424411f417b800200bca27814102f60b841ac85fd065a0fdc161800502ba00bc9498481067a41843d842e185c205040bd835885c300bca2785fd0b724e820bdc02f02f6194c22c417b82821dbc3b5817b2b1e2704213415d82ba05041ac866a855b12247938f94805f0b0c11884550b721dac0a08553005e4f6cab282ad14823012161c76b0ee25502156c48106523d240ec8564805f36dc11884550ede1dac3b8811b27fe507c0978e3f1d86042c881802f1f02134c3068f871f3610b4156967118090b062d78dee847b1e0c2db420f8eda1b3468641b5836a0842101cefd1e0d07f650189ef05c227fa031c063265907e61018e52806700cc64941dd886623ba0eac14b0fdd06763c08087033a34d20bdc59727ba17e20b6d14d04e1045e8328a3e820303ec3a9404d855e05ec48c40438d9a243a01ac04306f2002c01a91fd1b6e0404590404383fa010c359804c813b1cfc3998772809b0c84026407187c62c3a026d1fd00860274038837b009a09dc1bc81b7022e0b9400082f723f605b4a61930503aa405c1cc8bf683ab07547bd416d86f6013402182f723f6000435582e5022e47f404e81f904ee1a1c38d81b704b20a34145816d0906083c89e8d4b03ba08f416084210c0640ca160cea5093240ca11ecf0b093239f20eec0430d5606dc38d868704ee07e4026837b013a0b9417b91fb051a0a2c0b691fd04b2120c0ee820f80023bdc16185d10696024424c8edb0d8e08f20eec16d009a0de408b91fd013a44f4200842f1df505b612c837b009a010c17b80010d560b9408b809d00e209dc8fe81b702da3dec0ea913d1a964094245848283ab3cdc1a58f551da6000c7bb416d806a4e1a08bc04305ca53c204ec07100861ac48214071809a0dec02182f703e501361bc91fd009a37cc04e804323fa01343a58071006a1ac40fc873d0e62592c8e2800f00925a6414b816d03aa2c5204ec04d00863edc10740718a6e0134858820e809b00d4021874b0e6207840ec81f90a5e1cf49c381dd00e20c3435886ab15c21dcc27e868712120de48fe913b013a045c026894722b651649cf84cb21364b0a04ec09d00d24e7a08bc32128f23c7414b8b212bde32bc0de85cd28562ff2038c1d903c2045c7108c0b23d60b04038430d85ca49420fcc043006a24240ee86a30d6224aa0f3ce831d0e109474841dd806a472a0eac52f26aa014e8ec847880870dec021805303e6085c40f81fd02c3443c745404380a60dec10b8043064200d40ea816103f259aa0eac1d50086000413b803503ba3b1c89d41dd806a079a0eac05306f6085c0218321006a12240b08e8d00a60dec1864161809e500c2bb837280a707f4230837923fa014c1bd937d08023ccc457405383fa11841bc91fd1be607f41bd875703aa0774994804305e60a5c822803523fa47142af805308d63e44a4881612d224d5477a4043808607f601a80a48087002c000837923fa07c40fe95eb00864ca4107c37923fa37ca0fec37b042e010c0f9881f0a6e13f4000803506f247f48aa913b1f2a0ffcb3281f1a61e53aa021c37b006a010c027804b042e0294af5881f06f23e5427e937d23fa4552021c37b03e207f429b8001008600d41bc91fd09fa085ca0183730aee51f48aa41fd86f607c410b8043006a57ac0fcc7b518f60dca0f8c03503f1010e02181f1016e0824106837b006a24240fe81e502c20b8c4a48e61132e0c720fec04303e2083c104820d06f600d476281ee808707c4104820d06f60de48fe8043009e012c026821707ea07bc40f84fd0a6e51ec7ca8ba083e300d40f881f9814a11820f8c37b006a085c18891eb03cf0294af5403583e20dec0fc82292c460de48fe81fd03ce00d216bc8631e59079e0008c3a806b07c41bd82292c4607e40fe81230352079c073812906f206dc199830105ae1ac435982e5077a03047ba8db71d16122c7c78f59006a19cc8de42d783ce0de409281f103f20dec00e82292c4607f4199800105aa039407391fd0eae36649b291b50b1608fc7468a3721d507f6000878b0d560c8c0fe41f983ce0dec00e822903e2588cb3c8005024a0394073812902360de40e9816b092a519482281f905ee00041ac847f0eae5a743c592ad1afe08fc8f28c651e5907c60f380e501ce07a400e812523d6242c29b852f03ca07648fe84170b36085c0f8801b233a1ed434e82d6882f0014485864302521cf439886750d561ac43b995870c0242042d3902283e30de40f381e903ca0394073801d024a47ac48581d90b36085c00d919d244211fa0f3c37b045200740f881e70a6e3ccc2ba41e78a0613dc0f385750a0613dc0f3801d03aa0de48fe809f0016024cb4184592c6a18dc20b86131be518de0878ccd09f3136c20041f1a09a07c427c93ee89ef18dc27b93ee8c6f08a4005809306f655ba281c503013e))) (q (ReplayFast.packedGroup 6 0x38146ca8e011b8e36940018dd4892734742f48a22891f012c0768e4925860c54190823f14a111feb448de288f743e48ba890488f3052c10b44758f122a0a239cbbd179a0d845df446b8a6212643ef444b8eae1b3c4e28c24832730844fb8c051786064c61141d58942075220fc77f21a9103e105884e8347082c0d143838ade0e0a0aec20d09e1010e3c3804280831aa40ae402f88ae00ba019c041006501a609480688433085410c4027804e11d21fdc45704750f7e71e857c84931e2c12443b1836e1c3a1d5cfd10c7d0e9604f8fd2866317b43c941478e92051a144c3310ee506962cb8288834706940d143838abe335205cc67b0171018e0be806286f7065c5014255892643d2107c70b0a56266a0e6c089126e08040e6410d8d0e1de42e68b9d0d721bea04ec6cd015100e63c58deb130d00569cf845c802700e404e87910b3e12641da83b9002a004c85f80112c0a18fc63d9365081e14c412a958c813b167c01c84990772003cb0183b5002248d404e829704da46ac190835904ea1acc6cb409d80721264008837a800f14c456c80068073044491a859f21120ee40078039094a04343b4876b0e76365c989845f12ae02741ef410d8b3e580c8448011021a09dc22f811b0f6a2c92086c0390b3e0ee400783b5002209b422c810d06f61aa4765820f10150dee7a28f988073116421e859f2c064224008923508be046c3da837b00b20e0c1d2840f06b23d147a68f05203a00e473643a58b3e42fc844863f0c2e1d0c1a0438388b2117c0868ce886f7117c2cf9089002248d45b994ff045e55621b3cc23183630645f9954514b50d2e222845909da0f142a8854f13424cfa1a2c64d01f61ef408f87c9119e1edc333877f19d90ca66648f15198d0c0e17b835881e328145358c15189e03c462842f99fca2ff217ad5af007a5a32022c5af00890b8637b85fc85331224b2496b2852304cc1d54273806a02ca09ec13d1236241c097425b8f061dfc5ff423b865a5a9c195906c83df27640468a1a8387535c57a86da8357165c2fa41a788f24cd200fc01f2bb90596397837a82b72bd4a6b807702b6059404f8a59181e2f446098221056642149588b710fae0cac42390c717e105960ad817d04b659f20adc0a50f6a2bd4a6b807700160d4ca03832b0c42069c0b2815a834f29a40d38c0082b706ac0ad8a6517fa270c5eb415b82b6156c2da41ab988e299c8318bd882cb3fbc0b2815b034e176c45d41a7989a08ec5e5419781ae02ca0c1c4b71056085a0adcbcf14ae522c5ff4143a1da08b4b1090ef03d5031635780c505e23d92062c35d223e031206fc0411add00fe01f803d1b1d03161ae80df07f6115c48482f507a20f4c10380c501de1ad435282e505ee15f41488182818b031406f83fb08ae0fcc1668451093214cc199816b02860d3c0cb40c586ba037c1f9849908a2081c166908f094e128496a80c503de050c0d3834f2801031684784a10aa61d9c96a84a706ba037c1fd845705ea0f4c10380ef06ce0a4417281ab02b502fe45580c5083648fc05f821083070d9c1a587110e2a43a47df40df80020b940e184570d6a186c25684a90a66587c14c92c509120be407786d5030612f41f18f7501be0e94428888104e63c0c9808ece84e73cac13b827305c10be60e1861b09520b342288499097a0f8c24482f921de0ca47788e5706063fc47fd83b126010ca66cd96851c4d0be60e184570c3612a4299849901de136a0e1c2f1094e128414c820b03de070a14cc4cf09a6128485b41c388ae02cc07781c2832f1abc3528973032e114416681430aa61dac3b387690eea4b5448482070932187423992c509a6187cb2c829906ba2fcc1c1884310620be490c8c1c85f3178c63c419792e6114416681431212154c3b4876b0ece1dd496a86af0d4a1ad410384992a5a0efc1e8857d0c3e0a64a008bf305e20c841c181ef0bc2210c0cb85e3106248641a287031a490b862fb823e840f0b849f4820722ce115c48485310f1a126435994df05f244d48b6844b29250b869f4820722ce1acc22b89090a621e3424c832929610b3629282cc84ab52cc25a820512c2121a0aec78b0ca10276a0f84d080871e0c3be8d52802316648df83fd217e0ed41dc8011013a010c2fa85fd0b7245ec76b815d0b12117c22d841f05c20d74b01832b064238fc12a80b313ae2fe406b848f033e296a20fc5f50ad207b48c4841f041a1b42170c3fd013a16648df847f02bb42fc92482f1068102761fe85990dee13dc1da9603217e46fc23586f70dba122416f82e080870ff42cc83b9002a003c04e85bd08f64c0c02185f4813b0ff42cc90bf237e057492486f70bea16e42dd809d068105760ae859907fa0ed41dc801109ee140c2fa85890a5e15942b4841f08b62c7c368456587fa117a297c7bb08bd140e3c591090a061944384841e82bb13dc1fe8599076a0574825845e8a07255c8cc93e9124a116a27bc3fd0c7e458c3c586f12a8113d6aba95c9258511be0a494e285bb085ca46831105b9044603392350c7e029427a846f035a126401a93ff23de044227ac58b0d66410a265d3dd0b8210120d6c483014a1ed424c882d00ce42a4a5d861718f618f429d86110dbe132c10b96b905ba4c540d684f48997029404f94bb06b20004033863d0c22543c30b9285105a120c1f18d932ac2) (q (ReplayFast.packedGroup 6 0x30842858f9681532ffc10f809d23fa313c61980a9189a1a449ca93970b9a1afc5ec832115ea00049878b3e815302748fe8c4f186602a41b08beb1ae21df410f86cd0f222d5c610863f2bae310444883bf0712212c43e80e9064e0d2c52040e988a2115c6158a01081203f421f40a9813a47f4627877d043e0e1c423884511c2235c05480e9189a0c8c1978bd9167e05cc916819f811a021c6088457140103a61338fac815302748fe82c3189d02760598215013a313c0548bff1f4603a4a9b8c3281d352dc62380e922fe212c42087af0a1e1aec906842d184103a61668c40815302a404e8c4f01660c7c196832b17b231340b987772a9a30cc1668c4107f6308450087ed185611446088b71210502a604e8c4f0166311c3bd832d189a03a445287d71052238418f832b17b22cfc8c686bf2c8a4ac204ec0b3015202740cac32d17fd02760ca8c472cae30cc04e94bf18810656355960b065e535c59f81950462115c22a907d18220fdc6108419185631040469472832b2cfcb4d8a00815331340548c47032a30ccaa59199040e2ffc500819f182106560548c47189a02cc0ac819517b20bfc3eb88470bfe553c5ff41958152311c3c68c4d032a02cc10a81af063e2ffc12d919106160e1c284884718821f5c184430ba9ee0bf20d7c70d295652a42578773035e4652184c0b302b202a4623878d032a1c2c3b98005140206441908b3e815331340ca80b3056602a40ac9173114a22b43eb884d218e2ffc17f82f3863e2f62054cc3301522f6417981e3915a213486381e285e7269417941b3908e229486389a517fe083c62040a9842a02a462080010a0a269480d88a517fe0ddc372419581661b643668bd9189a05cc0ca8bff0bfe211c3eb9227186606cc181d265188d06ce8cc820714024bac60841958db22f64366876d01660ddc0ca8377189a05cc10a82b3237630cc4cd84fd000206ca179d2b318810b0e28e8c20847300d462742058e464ae20f1c31f17fd076e0cb8c2083a32a5461141c7986630dc3168c1883770d2c26d413b938a54fc1a740e388ae091436f95310a22398a05dc65d2ac1001e0038035014f18fc2d54007800e2d0c29180b2800f02ec59e84c3000d01ae177826e800f13f496a80e30a3e04ec00389e901ae2da45d18b7b0376292a003c0e3027613f428f850d038e029c484845b00d617f43c6800706dd01ae385804127d2226c03582050d96019c0e841c7973e27ac06b89eb16fa2ebc0e3954b16d9071e52681bb8112153209dc50d0a3e13f409d8a4d173e0854aa5820708ae2ebc5b68ba908a227ac0ba8b9901ae03f490f81bb0fd504ee22b878d25aa1264228832506ba0dbc4f480d70a71038e05d84fd1566038c5578507156204ec3c686ab0f76479c052413b81762acc3c684fd038e2aa48f392d50275074e19282f10f75071e05d8ab309fa28ac56c89db156a2d040cf89b1154e0c7c55140e381762acc07191992a962d040e38aa913b628ac0cf8aa6838f552c22b813b88a22ad455389db06da2ab2071c0bb156624bc0718aa9020744b423540e381762acc8cc89db14560f8c04480a701de17c46b340bb8a3202ca035d2bd28be550a034cb3d09fa02ec07180b3167a086c27e810313ca04ec2958b350be22ce403581c7023e07fc0349548838f086cae6413b81662cf45a192d1114e1f1c45187e3114a20a43bd810313ca038c4a18b350be24b8c4dd811d03fe080407c80fb01ee41dc597954906d60c7cb0d8b2d0592290c0a8830b06121b1411c410381c602cc59e821b167e040c5a1818b1656193493a41038a562ce418f863081c72cf427e853d167e1e1405d8377065a0c7c00080f28177406c598406b82b2290a034c785167d018e3259268805709dc1614015a02a1b4a001c003064207940ed80150aa61dac3b387690006018c14681d3208a0a2c01582f303c60074025816b2c6a516427a93cb2b964cdc13a856b1121005603181db03a641140f1801d2c6a000c031828d03b6074c822828b00560bccaba84f52b9202ec22e845f23b20f34abd801480c700ac0f181e503a6076c025806b102a471c0518063027601a4228803505ee05ac3678b1d092501a6035813b000601a414a81c7016e506c025802b28b2032c22e80e30205071e9fe806a82770cac00141038a6a57bc65781c701f613643e388a7109257149c78bfc80d7012c015945905e6000c0f28035052e18fc8df834f005100ae00181290605000e0f1801d03a6076c025800b000601ac0009465006a120c09d802b208a16ca071c44f05ee5052035c6e7000701ac0ed9575000618cc07282f3017a02dc00581e303ca004454980e3069e2cd2071c5fd07c62a4c0088103092e038c17b8b1d1b364402081c5fd1526004422895d10ed60e348808f231c3e1002035c1db2aea000c31982f3017a006400581e3003a07940258b570dee129cb4e85ed0bce040c99586cf08c231146258c250a023c8a001c16b01ca07942478b5708ba000c05e81e30d420bdc191806a891f05ac072848f08ba000c05e81e303ca1a8417b8495063e01ae035823f08c1125624782f3001607c2247c00301ca078c0f2849925aa47f40b582f706661b3c24a848e8007039417980bb0016078c0f281b705c6029400144a781ca2d5c22f449583c600740ed92c5030a55d424a400393ea) (ReplayFast.packedGroup 6 0x6e42f292b9116e24f472340a9828e0384054814d065a115c6618a1d08a2186468c414d828e02a40a68cc31a2e431c42387d714b60c8c1c78c8a829b0cb405441478152051c1968cc2828f2e2452d8087143a3464132951f1092232c0a385710f6d051e5c48a5b010e287468c951f1086206413280e104b2475c2298d1081c333c40548b8914b60cb46618147143a099468c864d01c1051e1968cc31a32182c3208681178a096495f8d1081534be468c8d1b14b602a458b8cc28153296c00580a925f22e241fd8a1d03f6021c22885fd1b7502a668c92f91712345c68d8a5b033a08842e180a9143904d61a790e11389042e106926681a31734068410389b62dda07fc4fd06ba458206cc00b084d0346a5d80c9017618fc23884b90e923e7c7bc8f8b08460b9400080c929760bdc7cf8f791ed23d7474788630d2903260088f988177005c0be40678326296a028c58d0dd5005e31f8017251652f400bc01701a2032431f40178c7e042c07f87b500a2034424180d9020612bc63d9365013e0d64000862100ce18f42298611002e02ec758960905c610141d28c0719020abc1328fdb0d3254c200bc09f06b20fd41a08017118a5acc8f884f31691042e31f80ff00a2034424180d9000a4d940a694c706261b6410b8eb12c120e92081d36501b2007431f8067121903fe06c809f01a2014425593390c7e03440d6895a81b318fc04f80d101fe03649ff814681ff18fc3a684570906027c068835900020144177969301fe0c5c8f896b321d503fe63d863f2d26120c177874d08ae1cdc04f80d106b2000402886cd00ce18f4308946309e6123412292fd175503463da863f05ca1d2439783550e8e00d4028809f08a604449b28e9d097210142bd80e925e603441f084c5104d03a631f87490e8e038e17b834081a336344cc405181a20bc402840d18b2a027c00e80d106b249e4071833110fd038e04f80d106b258ca068c63f05ee0b9437b86870002173404f83e30f6a046c00280350e8e4374359918102ca0cac22b8277051a1ae406883411da236b478d92ad1cce5aac4a783a31ec103468af8be71cc6038c2aa40a98c9a099200bc0a9002e3b9c06840a9803a03a43ab81f71cc216549b2890f015103a601a801d08ae06b401c80a881a3005c04f8046802f115c04f92ad080a049403381ad07a20f4c1ac8c7b002e4a2c746803504e208fc5d540a9806a4a2c22992f3013e11a496284aa813b02b40db80a900bb027461c8a6701d22ffc02e84571822034459f82bb0782115461540d1865e034202ecc21015a017428f8c47021603a619680d1815a0174533809d187205d40688c47056646ea068cc4d14ce017404e8c392a8a2ffc35e80ad02b208540ba90ab031e118c3ed8c4111ce5424aa88c4e80bb30cc02e80d101d2466450040e981a202b40db8c2114ce027461c896f03b603a4608954b08a22ffc61580fd0b6e1e0c0818c4c81d302240c687d90f8e0472068c0ad036e02a40688457189a299c04e8c3918221cb407440d1989e034419780ad036e03fc60884571402076c077800b1ab503fe53380ad042a027461c83e3242a1f5c423917f01d308ec5ff40d181a20cbc59f40d1833e299a02eca67015a308404e8c3912e225b46238519021603a4627805d065a313202ec21525a222943eb9215114621cc450889711c2223c6e2815102ae1dec28c86bd060a1a243478a3d1caa53a402e83e90b5e03fc09a888b110e003442b855d01a20ea4206843681ff48341cd840b079103a66198c47015a308428c810b013a30e4533821502ea25c44b6871b041e31040cd80e9189a0acc35e847b120a11b40d98ded1142055c0a887d7111e160c43a92151caa119434d805d07d221844698409253603fc4d340ad815a31340ca81e3030a313a0fac70310bd078e05991fd06050616533821f015a3134059809d18721df41c48847111e078c6238c43030a30cc2948c4113560c8c5ec41e3939a30820c2c0ad189a2d5c05940ad8166027461c8a6702ea061462391fd189e1ddc0f18bff043e55140a9938f015a30cc3438847029e14cc44795290969078e0598185188e23340598185188e1e548fe8c4f18820dd40f1869118662d4c1fd944883c702cc0c28c470f2a0c7c5ec91fd189e1ddc04e8c3921f2239c44989ab2895061611c878114ce088404e8c39184205d44bf8517115a21348638bff06ea06145ec820508da105423d418594ce30840f1897e8217406c5ff40a9940203bc0ed8e3e813b299c04e8a0104ce31340548c470442510c45387c702162cfc04392bb1a69042e0548c4724ca0cac5ff409d85862ffc11d82c317fe099c054809d17b23134623882f2a65027604f82c317fe099c62680a9188e02744b781852886228443a81f508a630ac13e8bc9021609ac40341f5813e07d45e4827d08a630aa161c0a90605099e05480e9988e0cb492c40a981520cb4054809d01d21e5422b8a01218230cc8fe8c4f189a0bcc3488777043a3dc4043953281d3304404e80a9119a4b541fd8a0108b6099c07d8bc901d20d2c710426781520fec5008089043a02743ca90c1186630841d081210f8a1f5c43483ed077e4b149758bd881d302a41fd8a010112027461088cd0f2a4304619822d13961d6484783bf17b24d5c43687dd25d502a604e91fd189e02a429982cd1882))))) (q (q (q (ReplayFast.packedGroup 6 0x8ec4ba8bcb021e457c90e40eb978228ec65540c3813a027c11d814118022fc42ed80a51f490266075800b0132049c096809f018600d411d812927d20edca81813521162fda09acaf5018600d4075800b0132049c096809f00ee0edca81908b186a04dc5ea89c314bd04a604f80c3047600d40598671013a2bd403b81290f0e50f45718d0b195d04a604f823b013a05046008aff17e1043e049800b127e41c2061c093024e027c03b906103a2030c094839f013a043c3bf83f110d621a445388e51192510c777910507f60d4c57a82bf06a104a604f809d021e04a40a08e4303a2024c075809f0282046c04e810f1e7a3e9c7bc80af086604d43488c248127002c1478092818723fc52d409381860504005832f01261ed4094809f02361bd404e8f9b021f41842ed81d081870d4c8654093813e1ed40758129027604fc04981310732425c1b881608127027c09f82a9000a04b409381290016026407587b50276050c4ab8459006a090c049814117c2054409e9503018655b4251810f09fe1d140af816505463b220b2c0350282002c04f812d024e04a404c80eb0f6a08ec002813b027e0aa40a184590126090c0a8813d2ada043ca8184a312ae030c27f815f0e8a2f84400877502e214ac0a7807709b6296c0599531102e0ca20afc5690ad60e0c15387c12931054604f813f0552001409681270252002c04c80eb0f6a04ec0a1895704860544af3852b096e241cab69515098e5ac20a8c4db2d79050e01a878d0f7614c41db950328e20d3209fc09f000a0d4c76b413b81d61ed43ab8371227a0504005800504ee04a4096809f15b2255c09d8ed7050e060209dc75706e244f484b963d054e2f846938569163a3064a8a84b0826b10cc7dc41019d363864a9840eb8016024c04c8129025a0bc417b880501c30a9405940c788a610aa062cc5114d606f45ee40bb80664282056c0871669025e48b84da80ff051418e4065845a47f422b80c51212019203ac0070d0901c68708a40802b1bdc00a80710002165c8e88075028202cca3d80a507c60bdc7458f9b1db236dc7908f0102b201fa03ac3fd00e1019698c806480e31bdc2cb85f52c5a0bc400e85b900ea06942dd85bd1e52133404b807116f101d600886f70b2e17d42de8141002a1a1c1708321065601d43598481016619c452c8c1317a202ec12d935e80eb0bc4170832b0022025c17b80010dee165c2fa80152bba12242de8141016601d4b3b942d2a0a4d040e28ff6812f0bdc178809723aa41fc2548340812f1bdc038962d014a04d40a086f705e2165c2fa82e104ee00042dc85bd2c5a00740d283972bb901d63568ee880e30b9437b85970bea16e42de85bb028245ec1788015014a17341708321065601c4a6680750022100404b81b106aa586c3b3813a812f12045d24075818e255a038c455002a03bc17b80010dee165c2fa85b92c5a0bc400e80a506820694aee84890952044200ac6f7002a00d442d85fd0b2e17d42dc85bd028245ecb1682f705e201c49ed8075045a588429996232cb245949274075812e59648fd8075027e117a04bc52d21a2255a038c32b05ee0bc40f98b5309fa12a4012c481185d005617b82f1004a454400e82e500021bdc2cb80110282015c03885f7002a068c115833280e3000417b8011004a050402b82f12d324544052828d0656057c04b8df2804b0f8c178801d05ca00040db86f70b2e1a1c2e680cb02ca0a541468321065600d400883f900e213f40ec8f29004a114c22892bf0a6a0384032952709121db41ab894f015a1004775834508e503860a1815101d635346948a9b18ea33940708a2681d711d480d80eb0202316a0a8cd452036337a0a1c5350b26050c0a8901b0a262a020a8cd43144a31cc1a28d1e828711ec35e86e311d2239442688cb0712338c0a88c58804b059401a85970dee01c479481e1002217ac195828d05e20bdc000817d08ba50640a180350dee165c35b8d71271a0bdc17282f1099200920bec27707c6039422b817d1dca2574a03417d806a1e5c00e83df1daa4e32038c01102ca0bdc000827700e1059637b859722e2050400080a5006a16ca0adc607049900fe01f8e7882a319343bf8666828b12840a2414d842e0b74169957503690446457967481f714642a240e98f221b3421082630ee5034650189d12a8a27ea05dd5e901650296088826d01f6053406887b5002e029422c91d909060c8400080bb01d24bcc9b2918281d303a40a640bb814a02ea0a6c0a501f60d6405dd23502b50296052863f0f1a1154ad4816501f605342ce835901321ed431f91b90b3e02ec0028321065e1e342b3855f27ea1ea456c8151075505968cc863e829b18fc3c680a52b5605320abd3ff28f20a5a0a6d50f0c7a1844052845501f6005c0a6801d26ca183c31f878d0ee6206c63d8359163246e404c93f5038605461188127025251c457d414d8c7e1d3456c80a481f703ec0524111822202ea0a3c4bb1d1a099207dc0fb002e051c0a640fb8906005c07d414dad7608ec3da8621280e08fc12741479c66002c9ff87b50c424d94b54967b04e23204118800f2d0209ea07dc23b0f6a188431f92f326ca5a7402e80b301f6501c11f8b2b23d22cc207dc8c504e1038607d87872aaa193411184e3146a4b942db8b5511ea211c421862b011220a440c82b90b62) (ReplayFast.packedGroup 6 0x1bc404b808522120aac1d9947a812f039400384530bda179c04d8a40811f000405282770452001c049808f024a039c0728035047e42f41b987a1080a4182047c001014a09dc1148007001e024c31392f1227a023c17880470646025c5b9823f0cb2495a04bc09327fd023e049925c810b05eca0a407d81264bdc25540078236024c008800707e60004ace40579e3a2c848aa8f8d195d001e00395d50126580c008930f01260d6411d800f29d5007e049930e800f08ec05296030022003c049805706b2011c1779391026205ac3ab930f167e56dc9dc8007003e40c202bd07f05e20bdc9248340805f1e1c12d8c00803f176c2ef8b40801f115c049800f06b2005400f823108aa00bc02b924900fa030c3d0407d8126003c1ac845708aa0fec00f802f00ae49242a78687014a08c403e832f06420bdc17884db010a571c35c80b317e2304c3389396810b417470a841d2586461a03eca5b19e632dc0a9832f19f5015e1ac82f101c60d62017c093001e0d6400f82f705e20d0400782310126007c1ac82f1003a000417b84572492015c22a802f2446006c0bf85c4805f007c007809306b20bc417b8321000200bc22b801501d208c422a84a500ae0d042a7807d0e62055a03ec4a1003a3ca4abf807d0182387429f407d89ce13a423e8773123e02e2017c32f001f08c409394b308ae01f479a800f0d9a1154210802f2212105cb038d3d07ee00540428001011e4fa43a28478811f08c400f9607011e024c02b853f20de488a047d1fd25e21c6203ec457024e08c4a59800f010a01f4366879101d2007c1fd84550126582c3d08e3d280a0d2c04784a120e6131c19d80c12c0e53f4a80824902ba097c17893fa811f1e84a0292890d9a029408d910b1dc6170410580010d5e42cc17b82f127f6015c77b92cf2b2214fc80187170156036c080408580224924b05407d824e003c366823129661e4405280e9003e115c1fd8455012601f4b058e3d010a171cb0f8ee30696082c00090b305ee0bc49fd8097020632fc54340858d9a029416884a1077a021400090b305ee0bc404b8103150e32fc23781ea80fb0fec0748457024e08c4a5980a5003e11542e6802f2212433c047400f8462049ca59879101d2115c1fd84550126003c1e18107025a01f4017801507ee44242bc8c4300021204087407d88aa115c11881270f2252cc007812d01d2041c03e84fd07f6024c3d0812914b61bcc0478b7718ba33bc65b8cf919e633f42ec864d020a087ca8f85d3146a212c421887d1032043422082b703ea0ac437f86c10fe904b6a699429029219fa094c45508ae03a40938791046252cc00781070786029400f809302521efc0108001012d04a600f935909b5041e24f854907cd025e313810280fb4fa483e8a7a801f08c409394b30f2203a422b809300fa041c007960324921bec12b8954801f041c03e8127001e1efc621919901d2115c1fd84550126025c52d80b30f4231746778cb719e633f467a81051f69041e00f823108ae115404980c3a7fe50a204bc4550462049c3c894b3001e1efc01080a5003e136a010c3c509da106c1a1844904220064010828880fb049c00787bf014a03a400f845707f611542e6801507ee004425b8419029e01f426d808e80fb049c6219199046252cc27e80a501d2007c1fd845509b6296c37980b3043201f4665969728d901f61a3866711ea23245b28cc50fae0eea007c231024e52cc3c880a5003e115c1fd84550126003c1328c19013a025c03e802f0022433c884407d81861e8403e82128187534ca14931109de0f6429f4097951a33fc65c821f2a3e16fc4258d0910fa41f49178d00801f08c400f8093001e041c097400f814a03a400f845707f61154049800f0b9a00541fb8011252e11fc20e84db14b6023c0468fe9170e0f045c5408f8186296a007c0010462049ca598791014a03a400f845708aa024c007808f0dde1c4c0948103014a025c19184428253024c22a83fb08ae007c0748127011e029417b8f0d063a189c13f8a5b011a030e62e8cb719f21934408408f814a08c4a59879126723e54a6980c2801f049c3c886dd01d2007c22b84550126046cb0c9391076a0f6c03e83b72672355c2bf800f02da23ac6fd9029011e4032093c45701d717f483640e9803e08c40498ef281874ce409882ef230a1e8490d9060803f115c00f80c3070208c42a9801108aa024c07484810b4253d444140e9803e030c879802f08ae17f488483810462004479a83f7002a04941fd845501d6043c0749561055a3022087c6dd014a12248cc87bf20c21ab438c8edf1f523dec7b583491be23d7a075c0032182422c60440c38186024c000930e8187024c06194ff003e115c59940c388aa115cad9823f014a007c092823107f6030c8fe80e701ca503c94f90fb25de39347b540c388aa115cad9823f003e024c59992f307ba157c84494e6803f0cbc22a845701260d6400a8001052e56cc83f82310236030c14b827705ee0c8416b8489205e007caf294f504e9030e22a845701260d6400a8001052e56cc83f87a1048202941fd826905e20f3c01a88c5053a0a849ad409f80ba2c847e582f8813304e41674093a9ae024c31f80991f35024e04988c5013e08ec01a80990282027406180a51f4a049c2ed8959021e03aa093c0350166027404988c5013e)) (q (ReplayFast.packedGroup 6 0xb6c26284c7004e040a0a1d08b1e563dd20a0ced91b6e00f47ac89a31f0104fe6d98dbc800b00140fe413d800a508209dc005030d034600280d0808301044e340d9800a036209cc0410539019e0028066826f00140f74135800a0dea078c00501e104ce00283ee8263001424b412f808244ba084c005021104b600285f080df0014037412b800a05e2094c0050761049e02081a4824b00140b14123808244d208dc0050981044e00289d4821f001429a410d800a2c52083c00529290416002915a82070104aca4101800a46a207ac00528b103ce002940281df010489640ed800a27d2074c04112a1039e020894c81cb010449540e38082243206ec00501d9036e00280ee818f001411a40a3800a028a062c00513c9030e0028a04818300144ff40b9800a274205ac00513e502be0028a02815300144f740a1800a27c204fc0410af9026e00289de812f00144f64093800a282a047c005140d023600289e880fb00145114075800a2832038c005143d01ae0028a2880c70014504405d800a1172028c00513ed012e0028a16808f00145104041800a2422003c007183100e6002845a806f0cf42c78d26804b001422f401f893a4e2a00ec3e51ffe0fac7f5401b8b22014200bc00523d603ba007c3e306961e82002c00525ee005a002c005006e0054000800f012607c2003ca5b02b202ca002c005003e114c00e80a5004a00dc0038093011a0bbc023901521c222ba002c01f003a029401b801706ee00140388007001e024c3c5800105de0c8c01c87390e8a132c88486c90d9a51041d2801b090a01040478baa8083010424384b28073007400b82ef003e0294003916d09763a344b18038803f017401b8093002e0074052804b00020094007845906ee0014003808d088a3e5c39c91090f42007c03a405d803a029401b809300d500e600b878b000a00e44a687728097005c27e916d00e2003c00e8377299a0d7401b800701260bbc1379535007212ec0a38e8d0e16173404e838b11b5009600b801d06ee0d740079612803b00dc00b8071001e029400e823b00ba17f4910870d004a1d5c27e8fe6804b0294003804b004a136a02ec0a5003a005c1ad803900020094025823b00b900e69608016803b012c0128017014a001c00e8071001e00e403e831f09f1017601b800f02360a7a025c01725ee0294095812500e2003c6c6804b0c72488402087070e1a26643048171029e027a025c071014a4bcc02582e32ac2415c715404b806e005c03e92f702560494052875709fa0d6c0008071000e003c6cc82d529520534845852b22a9009600b80a50eae00dc0388093004a02f4275922123e6012c137804708a6476a012c0a5002e1d5c27e805d04760d2c00780070126009202ec017014a1d5c27e835b003a00dc0028071000e003c229803916ba163c3c7806908020174a66833f22be2f9473185dd00c502360038a4080af57d43314037802e4bdc038800f01260d6434386b30d560c8402e80b3080200bc0508056802f017401b809700e2005c11d800f29a25334049863f220a026c0548b6f150a32ec0468dbc81531e1c1c388491196303c91c8bb51a8e095204dd4cd171e332467b85df1771005e00b8037001e026a01bc09700e20174059821b006e2d0c0548c03065a062c6288bcd0bba3a5201bc037012e01c405992d1115a21348bf88a7119601743c280af16622fcc05992d1115a21348bf88a71196086c02e896b21be18b4325923917ea114c35640af80ba003c049832d06d60c7c11d80a50002031c079862d1e62198a01bc09700e202cc96888ad109a45fc45388cb1146235c3f188a11062146c10d805d0f0a02bc1b1870312ce2d4486f9133029e0b24343821706fa08bc01b40af80ba2cbc5ef832d03162fb420f8bbc812f0cac04b4037a5a2228c46b87e3114220c4454851b0436024c08d83391072100c381819912ce2d4406580af226600dc099812f01ba03d43dc87ad101e207414d9263060e22c204dd1051f35025e02e800f00e2026ca688097299a02d42298bfd0c7e001c00780930f0e0e1c42488cb0cc6044c60740b5801e01c404d94d1012e53345fe90f50c9630a2054d5bd1849026e038809700ba4994270800f299a001c049863f1602152c52788a70ec2192c46586631806473c5fa845302261ab204bc05d00e202cc04b809b0c5a146ca5a8bf28137025c9328c02812f003c8824071806a02140388093012e0bc41ac940e812f026c190832f012e0214000800f00ba4414200862d0189026e0428071281d025e0008071001e0cac18f832d06ea12440794085814a3e6a038c1b7000e024c052800100e2025c04d8489010a02a400a82e51dee537412982912b7102a607280e7024a001c25d81e923d614b400e864303050216038800f010a100204dc0711832025c04d82f106ea0d74003800f1d26450204dc09700e2000413b82290126026c054818b010a04948f5840f28f502a604b809324ba09dc0008071012e026c114800f0126049407380e503b251ec52481f0813708a400381232c4606a4812848b0151025e049809680e3024c038809780060bbc2ba408f812647c2038c277011e01c4052800701264fbc26d86151f65021604980b480e3023c00a80a504ee001c0428589202a114c038408581ca0004052808f002a09dc04983230df2) (q (ReplayFast.packedGroup 6 0x8601a953b0042000c039803100d6354c6768d0f0f0e0224009403180e6000ca9d8035006233ac02580d1198100c6001803500e60084021821f07120274685808c8027087c1c488470fae1692001c021006a18fc7cd800300262a54698400380e600d431f8f9b000611440184013802601ca018d53b006a33ac0258bf319a6087401691150f8621d406a91f919c214a483a4013806a000c06180350042010c10f8389108e1f5c4ca919280070f8c010953b006a06dc001802d00263e6c6988bf314b6011c4db8d2f1366114410f80872a3e020403c8d13108e212c421864b01fa12fc810888f105221f440c8441047a175c2e786070162059c64e80311a42097479c918d192100c60ba8153147a24047f2400380ee54ec01a800317e6296c0238d2f043e114468984bf20420efcab4400388a200d431f80030a660d3c4e290ef017a01640b480dc800700d431f8f9b004254ec01a800300fa422c4578a41271a4382001c003115d0086a9d822d006a1b74621879100a602942a995d708a2008405f8031008a028c03b8bf314b6011c6978d13010e2e542f98405077e12fa022c02d14b6011c043832f172900c603b803107e60ff48588fc8806300c41f18a4117e6296c0238d2f1a26087c7ba8087097e011481040bf80a61e44aeb822d0aa6114401080a52a7600d405f802d148102fe5f980470de624e468940a389b607940f3408da0c21612039c03514d501660f680272c41014e197800b006a02947cd9061281e36dc0458136809f1754029404980e600d402c8049002a08fc034832b018d012602c804900e6017422282d10e96446c04690c5024e08fc000803501b601a414b8e13009e1002046c073006a56c2039c049067a149c2a8844900e611142bd84ed042101ce02c80010e96005401a80db223e02347098f6500e600d406d8b5d009e54c2046c23f29fe0a5c23b8b35005a1012039c4510275016639e8049067a1cc43a58747229a4ef43598139006a0164293855100e6069c18d80be80e71cf4398914d0d6604e401a805901b61aac2228451249206ac09d405988260172024c44700920d0a027c0a5115d0126293805c805b0214016804f019201cc2168f871f3a15cc02c83951f1e3e043368049011a0522024c5731b6e01241ff8d91004a15842a89343238e028a046c2370b5e16040c485fb26a61fda039c04f002201cc71f402d809e00440398e3f009e592c01685a309520ed48588e13002203242c0842d07e63b649878db7029a3e1c7c082371d6a18942b983910b5e51fc3fb87f31f1e033c2334073a62e00f2027c0111f3201cc000803d0b4618bc7c08ed90c4201cc01e804f2bb60ffc099813f01963e5ca3f85ef0bf615b4214821d03424a52039c0731c7d00f6052815101ca3a2c00080db006a02341f983ff1f36071c099803c81cb02940008151004e03a406d81b701ca127c77c40e5811a0eb40828451004e036c0a8804f23f612d410b868301ca03d40864105804e036c0a8804f00ba08b408585332cb20412085c02700ba447c027800101ea036c01a80a502a202341f983ff1f363a2c074807d007b3e647cd91371f3a3b647c38fc9046e00f412883930c0e05342e7868b153d01f660c809d1a6607041b6807c81d33e6c7ce87251ec902360278025076e0ee40a880270ac2158c06d853323f6596411690c1096a00e410881190ed603a41eb810a80e710d47cb401f80e6007c17d80011a0d01ce142828b2221007e03985c920b64f641808e8b077e422c00f831f011a02745b48157097e2e5a00fc08d013a1b746828b7b1f4e3de47ae80d1003d055e22890ea81f303e409041518006036a0a6cdb71db217ec7c0414980023b62073c6ab01cd051e3bf85dd03221f643ed88cb11ce1ba43b182c682831e1c13040e7814a0184a9a80e71705037e07787de81a3176c3bf80d111a223a4ac2942681a31f2c3ee83af04024b5a057c6bd2be6080406f40a9816a0cac05c832d015e0564062831f015202742ee83368183051c1bf80a5036e02e40a0835d06ca0d7c06180a106f21c34057878302920304068878d0db206ba0a4c0af017202a40028f8d0d0e2e4a0a3c147013a06dc0cb851f06da1e1c27185b7109611440ff87e7039229720a3d517036e065c1bf8a6502b205041ae94d100c2312404e823d04023f92060d6570181050604e80b302b2147c0a080b5020e073c3f287d703220bfca408b30828302cc0ac851f057904d629886ab2962004496080a522d9018635580a506b601842a092c080c3018409a94d701da36da030c6ab216602941ad404980920182047ca6f011d01063b68040826b02941874117814a074a05fc611017d040e027829880c3013c0304101836e1b0a079c36d0821037e08b89be816f04d461140ada00207fc2a240ab87ea1eaa02dd443114a2384414878102e61ecc02d84151a6d01461608e08807f296c05680508067037c019803e805700d406d4027804e036c0f4800329f2029406d81e9004e000c81780350155009e8df82ed004e0ffc01540ab838e3e6a015c02b01b604040558277004e000c1f982df02823a2a015c0db006a02942d580db03ae077c11f9045047e013c08080f3020a02dc18a802a804f009406d81df03ae013c0f495f720fe000c25a90890abe009c8f080390ed64e7c08040279342) (ReplayFast.packedGroup 6 0x11446314041813a02947cd800d012e0104316822718cd01065e6800d008249946334041804a003404b8223008201841ae9205109622a402e911700b614445e2405d80c20d7401a8025012e2b744ce84fd01cd010601a800d014a010456e901b09fa01e2020c00d012e088c3c38b2b071256f44128c74806f177c04582230f0e45fc1b286290c46148442588451112436c3f387c911ae1d8432480cd01a60104090872b03fe1a3401b81ca80b7029403080ff01bd01663168c1480a737d47f6404f97ba29ac625805b18a100ee01d88f11ab500c604e8035014a3e6c018804f0c5a1002027ca6b00a6030a018c0a51f3603ac04e80210c5a114403b400d816a01640188035299a013c02f800d17e61404035400d80be135c006803100b2018401a94cd06ba013c0ff8bf315f2017202fc0590062003401a94cd009e029402f86ab17f61c2c5f9953509fa01ae2a388a70f8e041c08f405f801a00c402c8035299a013c05281ff00c20d743558bfb0e162fcca9a84fd00bb151c45187e324fa02ca027c05917f9003602c8bfd16620034600819d016900de0aa91b6801b02743c2804f00b22cc40878a89017224744908a5f147e177445396392a561f1c46586470c921a2c348869300825a2c3f890a71516144401a8a33006e419c06b80f7010602b40aa800c809f300402c8bfd00622fcc052804f0a560172027c03117e60294027805d806a01e2027c09d16621774018805909fa14dca6692690c9a04f45f980a51a46013c5df4059801200c631f803080a731445a1819d1895012652d8045813a011453280090c7e0122022c0a5008a01261198a6a808b00d405c819701b60114029862d14d602cc531839d0a32267c52988a310e601745348059080e10dc1cf80490a5639aa024c0a514be2714272804905250176030835d28460ddc52b40538172036c0cb80a51cdd011605980b9256e228c43987e3032e14048e18543004a0f8c3c2819b20024a641ae80450c5a29ac529806114d201642038053086d01662a180b9032e009402e82250eb20efc1e680af14c1014e31592b71142225c280842509aa137a022c0b9032e4adc451850110e6135c06d8543014a10ec21c8e73080e14ec244839f0a86036c01283e3014a366c0008e2280871d9452d404180f603e201bc0d701f500268fe8043006e13f4293800900a60bbc020806100d6014c01b800905de0114052811b1a45014e17b8008808b029400480370a4e010c3c691fd06b6557c79f4041814a0dc48524009a3fa010c01b806d0082149c0ea8045066a0b9401580150092000405282f51f32080c2c390a10fee207402f80091f8602648154009801210b404c9018808b00ac00a80490002029438d8c1905ea011479980071d5a045475e815b1cf5011677b8f0d11be42843fd88bf0c6a181c2184041806e01b435586870a4e13f402191fd00820114b0c8451183202cc04e8c23183a2f8c60b877f0c96199460d8f3900a60cac02c40458086010460c91fd016601b400a82f10d561a1c000809d18460114a98832b063e0162022cfdd0bb65a8a020c06d006e00ac02480a509b600dc036802b002a0bc402486ab0d0e000405284fd008647f479996190082355c1f1820300e63e640598587117242843fb87f90f361e7c02281970212030405440459f3209fc2c38e511cbe06fc022947e80e70294039807d1cda38a439a8e1680fb065c08480b701420274059877f070a02a2039cd551afa10b46c2406d814a47f402180370a4e01b403e8081042e42940a58ebb00223ccc00080732a620cac0038115166901ce05291fd0f1a010c01b85510a4e01b403e8081042e42940a58f9100e6447c75d8e1b025202ca040c01106ee0dc404087450d7201bc016809d014a2fcc60e8be31f323e6c57187870e0a197c45a408186e20ddc00884fd18be00b4029407d80da010c0168c1880e7363409583112ca101b605280370a4e1544021878d23fa422c60c806d06ee0c7c58482170ea23e448ce92e71b1a112426d406da116029402191fd00da429460c80a501b62f9c19f406d80020294013811080830fccb0c4037a3fa036c02080a500fa01cc1958061008600dc4e28366806f00dc01c8041014a1d5c358878d0eaa038c351927b064a010c1ea8890806f01f402080a50eae1ac43c6875501c61a8c93d806d064a01cc1958061008647f422880db006e58541b3407d808202943ab86b10086585c907834080e7010403080a500e603aa020c0a505e20bbc16f878d0e9e01041bb8371022e010c8fe80db09f6172c029404180021b7419794d7008203b46d58db91ae636fc44e8d8a80f3036c27d407388a247f406d807880871acc298878d014a1d3c383870d0ca247f406d871b25aa01cc228820701de51a400883f3075a04bc091807904ee0c841349333008613ec64680b3013a305c0008bf301e62c9203cc4fb00ef04c459a40738a6202943ab82ef026a03ac3c6853123fa029496a83210aa61d5c17784dd002204d4104835d2676036c03982c509f6019a039c2591f2602747cc84fb0bb6308a029cc1900a6296a035cc1914b6447c029405994b605643bf8f8d00ea051c5a74053816605645f9953105fa34b40388cb10281012e0878ca1195d011693685ad07964dfc07e86bd20d6514c08f4043805a296a018d40d1f35)))) (q (q (ReplayFast.packedGroup 5 0x15447b28d7b25e240fa00bc02d08022d4c070400b8086000c123800b04ee029417182e505d602ec3fe88c32116005c49180a51f3617342fe80ed01b21b742ab8036802f002c17282e304ee005a005c021003e002c02182e3065e0b941468321006a0f8c0a14035813a02943ce800901e23e6c845862d0069007e00f82e305ca005a00fc00b0086000c12396a1052e0294171832f05ca09a42d4804d262a12dc7ca801f1869013616c809f009a0a84642925e801702940218003048e0b9417182eb01761ff4461800b2116005c055804f1b3644040a1404f814a3e6c001824707c63d942fe80210dba155c7704017a116000ca738003048e366ca6e802080170b94171827702860cbc195832105c60b94005804f0b9a422c00b809d024a193408988f4802f0b9417184bb096e12241f1804f04ee02940218003006a12041a58d230b7a00e4a8a844d002d013e001824709361e82021c2e705d2009c0214025813a00947cd800900b101060208f2a808b091c7fa4043814a3dd41238dd90221010618c8e97220d00d647782471f363df42ac96768007010c1f183ff29ae010404e8af5014a3e6c316804501b6009c01a8003009d011605283ff115d010e3af8021013a0a2ca6b8af5014a3e6c012803900124afc078862d00cd01063af80948043029c01a8a430082002459e812d01660ddc00480610922029403480c52cd2008459c4041801253aa010c51502b202b2005c00b0012016c5e6400b978e002c9328bbe8017002c1958b2a801709dc0108bcb1786002c02b85dd04ee011405c80a51f3618b40218009006a023c02085190dae240a022c00b010e0112005c09d1786002c0528f9b012e2f1c316906704e62f32005c00904ee002c18f805b18ee024c6298a730d2e26c463784511829016e052809d04662f0a02bc063010e29c2021c093010e29ca020c09b010e28ba01bcdbb002a36fa010c32d0017003404b8041008600dc010800b18d2073452d400b808200dc0058b2b012e010c0458009005a18fc6d78f9b074210bc5e285331b7100de04e8b2b012e010c04585df061a004400680970446010c595808b0082002402d8c6b016645fc4be897b0bbe0d9402b8037108e203400582831b5d016e5958043012e022c0208009001a18fc7cd862d15be035c2a640438082002404b800d013a01740218c5d18c21d9456b4043801a0104004805d013a025c02d8a73008628ba02dc041001218fc7cd805d013a003404b82231656547c043884b0f92445402d862d023a2b7a02dc05b0081017604e80410012003404b82231656008431f8f9b0c5a317452d951f010e212c3e4911500b7) (q (ReplayFast.packedGroup 4 0xc6c18d7d001e051418e8f2a80270c84197832b14b61bcc5f98013043e01d47b88070804b00d400a8f99048e000c01a80150012006c13b8007006629e43ff8859065e02941f58eb7215e0094244802b271a101402a8a40806b006c00fc00b003d00b63fd88bf0ffe2164217872921fa0e9c52d8047192226c4698401f804e085a00dc0031b6e0024005801b042e005413b82470006001c0198a790ffe216471f8433215e3e6200dc2f104ee00240fc8007014a3a2c020801b2116077200dc3e3000639c473595390376467a004cf75000f021413b80a50022001c17b801b04961fec45f82ef029e091c001829704b20c84197832b00223e747cc809d0016197c0168f651eb2012c8898725001218144018c030186196c5ee4017800636da003c011014a005c81b8587014a005c003827700163f0c75e8027042e007c7ef9033038a48dc84640178016001c013801f0b1a09dc0058f971eca3d6474581c502064232003c32f0656002c00b82170b461a1c00880a50006091c016834124920fcc20084a906ce02440328006802f0cac1978321048e0044001829704b20d740168a5b17e6005c5e9401fa62e046c10b4017a592308a005c017001600440018247261e008200bc32b00160044172803d00160b7c171802d0682005c2008bf30012) (ReplayFast.packedGroup 3 0x114845955d056a18b4588400f8006091c98740098042001e0528f9b001e05440048007086638fa003c007048e00a4007c007014a000c00d8025003e1a1c01580130dc209dc1238003000e00cc53c801b004a002400f802b065e005419082f11baa00b43438013001e3cac03f8277048e000c003803314f21fdc3ff885900360094004801f00560054197832105e2375401686870026003c7958489084a00d4195800b271a4344b0d8101017a107421e80550ff21e7c3fe883f0fa21e6c05287a71c1237bc028802322720f1c32b815306d1003e2128003001e014c7cc400f87c600e40078445003900d600a800704ee))) (q (ReplayFast.packedGroup 2 0x112c27e814f0012001c2fe83e3002e006c88f831f0092021c002401b802e09e404e8007001a00c4037802f15c602cc1c2884710523e6c2c6800302de42843ff88590fee207400d88af0075006e0058f551efa38ec1658fb1016e05dc463400f801e0022009cf9b0006009c17882ef013a0024005800f0022) (q (ReplayFast.packedGroup 1 0x1419683230de21be400680492a3e211c406947b0b9a001c00582590f56416c33b82811d12006401f89171a450016009800f002a0044005821702a2) (ReplayFast.packedGroup 0 0x476c80a50026027400480070016000c123800f0022005410b81510896)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34754 : (runProg 6 (evenMask 217) (s34754,get4 s34754 0) p34754).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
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
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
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
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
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
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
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
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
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
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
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
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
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
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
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
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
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
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h40 h44 h76 h86 h88 h90 h92 h102 h108 h120
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6381 u24 24) u44 44) u88 88) u108 108)
  have u95 := (R (R (R (R Z6382 u24 24) u44 44) u88 88) u108 108)
  have u47 := (R (R (R (R Z6383 u24 24) u44 44) u88 88) u108 108)
  have u111 := (R (R (R (R Z6384 u24 24) u44 44) u88 88) u108 108)
  have u104 := (R (R (R (R (R Z7547 u24 24) u40 40) u44 44) u88 88) u108 108)
  have good : Claims4 f s34754 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3496,Z7764,(R u1 Z3 1)⟩,⟨(R u15 Z735 15),(R (R (R Z4796 u22 22) u86 86) u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1860,(R (R Z5371 u22 22) u86 86),Z1860,Z1860⟩,⟨Z2700,(R (R Z6874 u44 44) u108 108),Z2700,Z2700⟩⟩,⟨⟨Z152,Z3697,Z152,Z152⟩,⟨(R (R Z995 u24 24) u28 28),(R Z5006 u76 76),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨Z2131,Z5604,Z2131,Z2131⟩,⟨(R u113 Z2956 113),(R (R Z7084 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3884,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1341,Z5147,Z1341,Z1341⟩,⟨Z2350,Z5769,Z2350,Z2350⟩,⟨(R u63 Z3127 63),Z7270,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4422,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R Z1627 u24 24) u28 28) u31 31),(R Z5274 u120 120),(R (R (R Z1627 u24 24) u28 28) u31 31),(R (R (R Z1627 u24 24) u28 28) u31 31)⟩,⟨(R u49 Z2542 49),(R (R Z6743 u44 44) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3270 63),(R (R (R (R Z7534 u24 24) u44 44) u88 88) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3559,(R (R Z7811 u44 44) u108 108),(R u65 Z28 65)⟩,⟨(R u15 Z765 15),(R Z4875 u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1923,(R (R (R (R Z5387 u22 22) u86 86) u102 102) u120 120),Z1923,Z1923⟩,⟨Z2753,(R (R Z6903 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨(R Z188 u76 76),Z3758,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1064,(R (R Z5057 u22 22) u86 86),Z1064,Z1064⟩,⟨Z2168,(R Z5673 u102 102),Z2168,Z2168⟩,⟨Z2997,(R (R Z7132 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4079 u76 76),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u92 (R u90 Z1422 90) 92),Z5188,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨Z2367,(R Z5806 u102 102),Z2367,Z2367⟩,⟨Z3190,(R (R (R (R Z7315 u24 24) u44 44) u88 88) u108 108),Z3190,Z3190⟩⟩,⟨⟨Z643,Z4546,Z643,Z643⟩,⟨Z1723,Z5294,Z1723,Z1723⟩,⟨(R u113 Z2574 113),Z6783,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3321,(R (R Z7562 u24 24) u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4920 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z2001 u40 40) u47 47),(R (R (R Z5409 u22 22) u86 86) u120 120),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z6955 u24 24) u88 88),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3817,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z5077 u22 22) u86 86),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R (R Z2212 u44 44) u47 47),Z5716,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u63 Z3030 63),Z7168,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4190 u22 22) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1467,(R (R Z5206 u22 22) u86 86),Z1467,Z1467⟩,⟨(R Z2400 u102 102),Z5852,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3217,(R (R Z7410 u24 24) u88 88),Z3217,Z3217⟩⟩,⟨⟨Z688,(R Z4682 u120 120),Z688,Z688⟩,⟨Z1770,(R (R Z5317 u22 22) u86 86),Z1770,Z1770⟩,⟨(R u113 Z2632 113),Z6807,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3380,(R (R Z7624 u44 44) u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z113,Z3647,Z113,Z113⟩,⟨Z940,(R (R (R Z4946 u22 22) u76 76) u86 86),Z940,Z940⟩,⟨Z2083,Z5472,Z2083,Z2083⟩,⟨(R Z2880 u40 40),(R (R Z7011 u44 44) u108 108),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R Z272 u22 22),Z3860,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u92 (R u90 Z1316 90) 92),Z5115,(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨(R Z2318 u47 47),Z5746,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R Z3092 u44 44),(R (R Z7214 u24 24) u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4282 u22 22) u86 86),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1504,Z5257,Z1504,Z1504⟩,⟨(R u113 Z2526 113),Z6722,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3238 63),(R (R Z7512 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z712,Z4757,Z712,Z712⟩,⟨Z1817,(R (R Z5353 u22 22) u86 86),Z1817,Z1817⟩,⟨Z2667,Z6842,Z2667,Z2667⟩,⟨Z3451,(R (R Z7726 u44 44) u108 108),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3506,Z7768,(R u1 Z9 1)⟩,⟨(R u79 Z744 79),(R Z4810 u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1873,(R (R Z5375 u22 22) u86 86),Z1873,Z1873⟩,⟨(R u49 Z2707 49),Z6878,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z159,Z3704,Z159,Z159⟩,⟨Z1000,(R Z5010 u76 76),Z1000,Z1000⟩,⟨Z2136,(R Z5617 u102 102),Z2136,Z2136⟩,⟨Z2966,(R (R Z7089 u24 24) u88 88),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z3986 u22 22) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5159 u102 102),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2355,Z5773,Z2355,Z2355⟩,⟨(R u127 Z3152 127),(R (R Z7286 u44 44) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z567,Z4454,Z567,Z567⟩,⟨(R (R (R Z1631 u24 24) u28 28) u31 31),(R Z5278 u102 102),(R (R (R Z1631 u24 24) u28 28) u31 31),(R (R (R Z1631 u24 24) u28 28) u31 31)⟩,⟨(R u49 Z2546 49),Z6749,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3274 63),(R (R Z7542 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,(R (R Z7834 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R u79 Z786 79),Z4903,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1932,(R (R Z5393 u22 22) u86 86),Z1932,Z1932⟩,⟨Z2764,Z6914,Z2764,Z2764⟩⟩,⟨⟨(R Z193 u76 76),Z3762,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R Z1072 u86 86),Z5063,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2179,(R Z5679 u102 102),Z2179,Z2179⟩,⟨Z3003,(R (R Z7140 u44 44) u108 108),Z3003,Z3003⟩⟩,⟨⟨(R u104 Z392 104),(R Z4106 u76 76),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u92 Z1429 92),Z5192,(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨Z2378,(R Z5812 u102 102),Z2378,Z2378⟩,⟨Z3197,(R (R Z7319 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z648 79),(R Z4600 u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1736,Z5298,Z1736,Z1736⟩,⟨Z2593,Z6791,Z2593,Z2593⟩,⟨Z3327,(R (R Z7566 u24 24) u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3617,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z885 u22 22) u26 26),(R (R Z4928 u76 76) u102 102),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u104 Z2007 104),(R (R Z5413 u22 22) u86 86),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z2811 63),Z6961,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z244,Z3828,Z244,Z244⟩,⟨Z1235,(R (R Z5081 u22 22) u86 86),Z1235,Z1235⟩,⟨Z2231,(R Z5721 u102 102),Z2231,Z2231⟩,⟨(R u127 Z3045 127),Z7177,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4210,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1480,Z5215,Z1480,Z1480⟩,⟨(R (R Z2477 u44 44) u47 47),Z5865,(R (R Z2477 u44 44) u47 47),(R (R Z2477 u44 44) u47 47)⟩,⟨Z3221,Z7451,Z3221,Z3221⟩⟩,⟨⟨Z693,Z4714,Z693,Z693⟩,⟨Z1788,(R (R (R Z5324 u22 22) u86 86) u120 120),Z1788,Z1788⟩,⟨(R u113 Z2636 113),Z6814,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3397,(R (R Z7692 u44 44) u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3654,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z950,(R (R (R Z4950 u22 22) u76 76) u86 86),Z950,Z950⟩,⟨Z2102,(R (R Z5478 u102 102) u120 120),Z2102,Z2102⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7022 u44 44) u108 108),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R Z294 u86 86),Z3864,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u90 Z1321 90),Z5127,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2328,(R Z5750 u120 120),Z2328,Z2328⟩,⟨(R (R Z3096 u28 28) u44 44),(R (R Z7243 u44 44) u108 108),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨Z503,(R (R Z4294 u22 22) u86 86),Z503,Z503⟩,⟨(R (R Z1526 u22 22) u26 26),Z5261,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2530 113),Z6727,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3249 127),(R (R Z7519 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z717,Z4777,Z717,Z717⟩,⟨Z1828,(R (R Z5359 u22 22) u86 86),Z1828,Z1828⟩,⟨Z2682,Z6847,Z2682,Z2682⟩,⟨Z3458,(R (R Z7736 u44 44) u108 108),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3521,(R (R Z7788 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z4852,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1896,(R (R (R Z5379 u22 22) u86 86) u120 120),Z1896,Z1896⟩,⟨(R u113 Z2732 113),Z6884,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z165,Z3721,Z165,Z165⟩,⟨(R u92 Z1011 92),(R (R Z5025 u76 76) u102 102),(R u92 Z1011 92),(R u92 Z1011 92)⟩,⟨Z2144,(R Z5624 u102 102),Z2144,Z2144⟩,⟨Z2977,(R (R Z7093 u24 24) u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z341 79),Z4022,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u92 Z1370 92),(R Z5163 u102 102),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2359,(R Z5789 u102 102),Z2359,Z2359⟩,⟨(R u127 Z3163 127),Z7292,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4480 u102 102),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5282 u102 102) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2550 49),Z6755,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3296 127),(R (R Z7553 u24 24) u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3589,(R (R Z7843 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R u79 Z793 79),(R Z4909 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1942,(R (R Z5399 u22 22) u86 86),Z1942,Z1942⟩,⟨(R Z2776 u22 22),(R (R Z6932 u24 24) u88 88),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u1 Z201 1),Z3771,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1141,Z5068,Z1141,Z1141⟩,⟨(R Z2183 u108 108),Z5700,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u90 Z3009 90),Z7151,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z406,(R (R Z4125 u22 22) u86 86),Z406,Z406⟩,⟨(R u92 Z1438 92),(R (R Z5197 u22 22) u86 86),(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨Z2386,(R Z5816 u102 102),Z2386,Z2386⟩,⟨Z3209,(R (R Z7390 u44 44) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z659 79),(R Z4616 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1754,(R Z5307 u120 120),Z1754,Z1754⟩,⟨(R u49 Z2598 49),(R (R Z6797 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3351,Z7601,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3632,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4936 u76 76),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u104 Z2061 104),(R (R Z5417 u22 22) u86 86),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u63 Z2826 63),(R (R Z6987 u44 44) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z256,Z3832,Z256,Z256⟩,⟨(R u90 Z1262 90),(R (R (R Z5085 u22 22) u86 86) u120 120),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R Z2238 u108 108) u111 111),Z5725,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u127 Z3056 127),(R (R Z7204 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z460,(R (R Z4262 u22 22) u86 86),Z460,Z460⟩,⟨Z1491,Z5239,Z1491,Z1491⟩,⟨(R u104 Z2495 104),Z5871,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3225,Z7486,Z3225,Z3225⟩⟩,⟨⟨Z697,(R (R (R Z4735 u22 22) u76 76) u86 86),Z697,Z697⟩,⟨Z1799,(R (R Z5342 u22 22) u86 86),Z1799,Z1799⟩,⟨Z2653,Z6831,Z2653,Z2653⟩,⟨Z3418,Z7703,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3665,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z966,(R (R Z4963 u76 76) u120 120),Z966,Z966⟩,⟨Z2110,Z5492,Z2110,Z2110⟩,⟨(R u49 Z2927 49),(R (R Z7030 u44 44) u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3874,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u92 (R u90 Z1327 90) 92),(R Z5139 u102 102),(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨Z2340,(R Z5754 u102 102),Z2340,Z2340⟩,⟨(R u92 Z3106 92),(R (R Z7252 u44 44) u108 108),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨Z512,(R (R (R Z4303 u22 22) u86 86) u120 120),Z512,Z512⟩,⟨(R u90 Z1533 90),(R Z5265 u120 120),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2534 113),Z6733,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3257 127),(R (R Z7523 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z721,(R (R Z4787 u22 22) u86 86),Z721,Z721⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R Z5363 u22 22) u86 86),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2689,Z6853,Z2689,Z2689⟩,⟨Z3464,(R (R Z7754 u44 44) u108 108),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3536,(R (R Z7803 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R u15 Z761 15),Z4861,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1918 u102 102),(R (R (R Z5383 u22 22) u86 86) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2743 113),Z6893,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z179,Z3735,Z179,Z179⟩,⟨Z1023,(R (R Z5051 u76 76) u120 120),Z1023,Z1023⟩,⟨Z2154,(R Z5660 u120 120),Z2154,Z2154⟩,⟨(R Z2989 u26 26),(R (R Z7102 u44 44) u108 108),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z349,(R (R (R Z4060 u22 22) u76 76) u86 86),Z349,Z349⟩,⟨(R u92 Z1377 92),Z5174,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2363,(R (R Z5799 u102 102) u120 120),Z2363,Z2363⟩,⟨Z3175,(R (R Z7307 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z621 15),Z4498,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5287,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2570 113),(R (R Z6765 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3317,(R (R (R (R Z7558 u24 24) u44 44) u88 88) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3596,(R (R Z7847 u44 44) u108 108),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4916 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1948 u40 40),(R (R (R Z5405 u22 22) u86 86) u120 120),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z6948 u24 24) u88 88),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z225 65),Z3794,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1154 u24 24) u31 31),Z5072,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2187,Z5710,Z2187,Z2187⟩,⟨Z3018,(R (R Z7163 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z426 1),Z4158,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1454,(R (R Z5201 u22 22) u86 86),Z1454,Z1454⟩,⟨(R Z2395 u102 102),Z5843,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3213,(R (R (R (R Z7406 u24 24) u44 44) u88 88) u108 108),Z3213,Z3213⟩⟩,⟨⟨Z676,(R Z4620 u102 102),Z676,Z676⟩,⟨(R Z1761 u102 102),Z5312,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2621 113),(R (R Z6802 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3372,Z7611,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z88,Z3639,Z88,Z88⟩,⟨Z917,(R (R (R Z4942 u22 22) u76 76) u86 86),Z917,Z917⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u120 120),Z5460,(R (R u104 (R Z2077 u102 102) 104) u120 120),(R (R u104 (R Z2077 u102 102) 104) u120 120)⟩,⟨(R u127 Z2850 127),Z6997,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z265,Z3848,Z265,Z265⟩,⟨(R u90 Z1268 90),(R Z5093 u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2300,(R Z5735 u120 120),Z2300,Z2300⟩,⟨(R u127 Z3063 127),(R (R (R (R Z7210 u24 24) u44 44) u88 88) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z472,(R (R Z4274 u22 22) u86 86),Z472,Z472⟩,⟨(R Z1497 u95 95),Z5247,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 Z2518 49),Z6716,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3229,(R (R (R (R Z7496 u24 24) u44 44) u88 88) u108 108),Z3229,Z3229⟩⟩,⟨⟨Z706,(R Z4750 u76 76),Z706,Z706⟩,⟨Z1812,(R (R (R Z5349 u22 22) u86 86) u120 120),Z1812,Z1812⟩,⟨Z2660,Z6836,Z2660,Z2660⟩,⟨Z3436,(R (R Z7718 u44 44) u108 108),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z146,Z3683,Z146,Z146⟩,⟨Z973,(R Z4998 u76 76),Z973,Z973⟩,⟨Z2116,(R Z5589 u102 102),Z2116,Z2116⟩,⟨(R u113 Z2946 113),Z7043,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3880,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 Z1331 90),Z5143,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R Z2345 u111 111),(R (R Z5758 u102 102) u120 120),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u92 Z3115 92),Z7256,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4310 u22 22) u86 86),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1542,Z5269,Z1542,Z1542⟩,⟨(R u113 Z2538 113),Z6738,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3266 63),(R (R Z7528 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4792 u22 22) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 Z1850 104),(R (R Z5367 u22 22) u86 86),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2696 u120 120),Z6861,(R Z2696 u120 120),(R Z2696 u120 120)⟩,⟨Z3489,(R (R Z7760 u44 44) u108 108),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3498,Z7765,(R u1 Z4 1)⟩,⟨(R (R (R u15 Z741 15) u31 31) u47 47),(R (R Z4797 u22 22) u86 86),(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨(R u104 Z1863 104),(R (R Z5372 u22 22) u86 86),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u49 Z2701 49),(R (R Z6875 u44 44) u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z153,Z3699,Z153,Z153⟩,⟨(R (R Z996 u24 24) u28 28),(R Z5007 u76 76),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨Z2133,(R Z5605 u120 120),Z2133,Z2133⟩,⟨(R u113 Z2958 113),(R (R Z7085 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3885,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1355,(R Z5148 u102 102),Z1355,Z1355⟩,⟨Z2351,Z5770,Z2351,Z2351⟩,⟨(R u63 Z3128 63),(R (R Z7278 u44 44) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4426,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u31 31),Z5275,(R (R (R Z1628 u24 24) u28 28) u31 31),(R (R (R Z1628 u24 24) u28 28) u31 31)⟩,⟨(R u49 Z2543 49),Z6744,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3271 63),(R (R Z7536 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3560,Z7813,(R u65 Z29 65)⟩,⟨(R u15 Z766 15),Z4888,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1929,(R (R (R Z5388 u22 22) u86 86) u102 102),Z1929,Z1929⟩,⟨Z2755,Z6907,Z2755,Z2755⟩⟩,⟨⟨(R Z189 u76 76),Z3759,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1069,Z5060,Z1069,Z1069⟩,⟨Z2169,(R Z5675 u102 102),Z2169,Z2169⟩,⟨(R u90 Z2998 90),Z7133,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4086 u76 76) u102 102),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u92 (R u90 Z1424 90) 92),Z5189,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨Z2368,(R Z5807 u102 102),Z2368,Z2368⟩,⟨Z3194,(R (R Z7316 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z645 79),Z4550,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1729,(R Z5295 u120 120),Z1729,Z1729⟩,⟨(R u113 Z2575 113),Z6785,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3323,(R (R Z7563 u24 24) u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3614,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4921 u22 22) u76 76) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z2002 u40 40) u47 47),(R (R Z5410 u22 22) u86 86),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R Z6956 u24 24) u88 88),(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z237 65),Z3823,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z5078 u22 22) u86 86),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R (R Z2214 u44 44) u47 47),(R Z5718 u102 102),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u63 Z3035 63),Z7169,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4191 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1470 u31 31),(R (R Z5207 u22 22) u86 86),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2454,(R Z5857 u120 120),Z2454,Z2454⟩,⟨Z3218,(R (R Z7418 u44 44) u108 108),Z3218,Z3218⟩⟩,⟨⟨Z689,(R Z4698 u120 120),Z689,Z689⟩,⟨Z1773,(R (R (R Z5318 u22 22) u86 86) u102 102),Z1773,Z1773⟩,⟨(R u113 Z2633 113),Z6808,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3392,(R (R Z7625 u44 44) u108 108),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3649,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z941,(R (R (R Z4947 u22 22) u76 76) u86 86),Z941,Z941⟩,⟨Z2084,(R Z5473 u102 102),Z2084,Z2084⟩,⟨(R (R Z2882 u24 24) u40 40),Z7012,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R Z273 u22 22),Z3861,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u92 (R u90 Z1317 90) 92),Z5116,(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨(R Z2319 u47 47),(R Z5747 u120 120),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R Z3093 u28 28),Z7218,(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨Z492,(R (R Z4286 u22 22) u86 86),Z492,Z492⟩,⟨Z1510,Z5258,Z1510,Z1510⟩,⟨(R u113 Z2527 113),Z6723,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3241 63),(R (R Z7513 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z714,(R Z4759 u102 102),Z714,Z714⟩,⟨Z1818,(R (R (R Z5354 u22 22) u86 86) u102 102),Z1818,Z1818⟩,⟨Z2670,(R (R Z6843 u44 44) u108 108),Z2670,Z2670⟩,⟨Z3452,Z7727,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3508,(R (R Z7771 u44 44) u108 108),(R u1 Z12 1)⟩,⟨(R u79 Z747 79),Z4812,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1879,(R (R Z5376 u22 22) u86 86),Z1879,Z1879⟩,⟨(R u49 Z2719 49),Z6879,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z160,Z3706,Z160,Z160⟩,⟨(R u92 Z1004 92),(R Z5011 u76 76),(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2141,(R Z5618 u102 102),Z2141,Z2141⟩,⟨Z2968,(R (R (R (R Z7090 u24 24) u44 44) u88 88) u108 108),Z2968,Z2968⟩⟩,⟨⟨(R u79 Z334 79),Z3998,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5160 u102 102),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2356,(R Z5783 u120 120),Z2356,Z2356⟩,⟨(R u127 Z3153 127),Z7288,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z586 u28 28),(R Z4458 u120 120),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u92 Z1645 92),(R Z5279 u102 102),(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u49 Z2547 49),(R (R Z6750 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3291 127),(R (R Z7543 u24 24) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3577,(R (R Z7835 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R u79 Z787 79),(R Z4904 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1933,(R (R (R Z5394 u22 22) u86 86) u120 120),Z1933,Z1933⟩,⟨Z2765,Z6915,Z2765,Z2765⟩⟩,⟨⟨Z194,Z3763,Z194,Z194⟩,⟨(R Z1074 u86 86),(R Z5064 u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2180,(R Z5690 u120 120),Z2180,Z2180⟩,⟨(R u90 Z3004 90),Z7144,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4110 u76 76) u120 120),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u92 (R u90 Z1431 90) 92),(R (R Z5193 u22 22) u86 86),(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨Z2380,(R Z5813 u102 102),Z2380,Z2380⟩,⟨Z3200,(R (R Z7327 u44 44) u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z656 79),(R Z4604 u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1737,Z5302,Z1737,Z1737⟩,⟨Z2594,(R (R Z6793 u24 24) u88 88),Z2594,Z2594⟩,⟨Z3328,(R (R Z7592 u44 44) u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3618,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z4930 u76 76),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u104 Z2009 104),(R (R Z5414 u22 22) u86 86),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z2814 63),(R (R Z6966 u44 44) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z247,Z3829,Z247,Z247⟩,⟨(R Z1257 u26 26),(R (R Z5082 u22 22) u86 86),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2235,(R (R Z5722 u102 102) u120 120),Z2235,Z2235⟩,⟨(R u127 Z3049 127),(R (R Z7188 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4242 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1481,Z5218,Z1481,Z1481⟩,⟨(R (R Z2478 u40 40) u47 47),Z5868,(R (R Z2478 u40 40) u47 47),(R (R Z2478 u40 40) u47 47)⟩,⟨Z3222,Z7459,Z3222,Z3222⟩⟩,⟨⟨Z694,(R Z4722 u120 120),Z694,Z694⟩,⟨Z1789,(R (R Z5325 u22 22) u86 86),Z1789,Z1789⟩,⟨Z2645,Z6816,Z2645,Z2645⟩,⟨Z3399,Z7693,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3656,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z960,(R (R (R Z4951 u22 22) u76 76) u86 86),Z960,Z960⟩,⟨Z2104,(R Z5480 u102 102),Z2104,Z2104⟩,⟨Z2912,(R (R Z7027 u44 44) u108 108),Z2912,Z2912⟩⟩,⟨⟨(R Z295 u102 102),Z3866,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u90 Z1324 90),Z5131,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2329,(R Z5751 u120 120),Z2329,Z2329⟩,⟨(R (R Z3097 u28 28) u44 44),Z7245,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u90 Z504 90),(R (R Z4298 u22 22) u86 86),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 Z1527 90),Z5262,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2531 113),Z6728,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3250 127),(R (R Z7520 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z718,Z4779,Z718,Z718⟩,⟨Z1834,(R (R (R Z5360 u22 22) u86 86) u120 120),Z1834,Z1834⟩,⟨Z2683,Z6848,Z2683,Z2683⟩,⟨Z3460,Z7737,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3522,(R (R Z7789 u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z758,Z4855,Z758,Z758⟩,⟨Z1911,(R (R Z5380 u22 22) u86 86),Z1911,Z1911⟩,⟨(R u113 Z2733 113),(R (R Z6887 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z173,Z3722,Z173,Z173⟩,⟨Z1012,(R (R (R Z5026 u76 76) u102 102) u120 120),Z1012,Z1012⟩,⟨Z2145,(R Z5647 u120 120),Z2145,Z2145⟩,⟨Z2979,(R (R Z7094 u24 24) u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u79 Z343 79),Z4042,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u92 Z1371 92),(R Z5164 u102 102),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨Z2360,(R Z5795 u102 102),Z2360,Z2360⟩,⟨(R u127 Z3164 127),(R (R Z7293 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4482,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5283 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2551 49),Z6756,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3297 127),(R (R Z7554 u24 24) u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3591,(R (R Z7844 u44 44) u108 108),(R u1 Z38 1)⟩,⟨(R u79 Z794 79),(R Z4910 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1943,(R (R (R Z5400 u22 22) u86 86) u120 120),Z1943,Z1943⟩,⟨(R Z2777 u22 22),Z6936,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u1 Z211 1),Z3773,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1142,Z5069,Z1142,Z1142⟩,⟨(R Z2184 u108 108),(R Z5706 u120 120),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u90 Z3010 90),(R (R Z7158 u44 44) u108 108),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4126 u22 22) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 (R Z1445 u76 76) 92),(R (R Z5198 u22 22) u86 86),(R u92 (R Z1445 u76 76) 92),(R u92 (R Z1445 u76 76) 92)⟩,⟨Z2387,Z5822,Z2387,Z2387⟩,⟨Z3210,Z7393,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z660 79),(R Z4617 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1758,Z5308,Z1758,Z1758⟩,⟨(R u49 Z2607 49),(R (R Z6798 u24 24) u88 88),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3352,Z7604,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3633,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u90 Z904 90),(R (R (R Z4937 u22 22) u76 76) u86 86),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u104 Z2063 104),Z5442,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u127 Z2846 127),Z6990,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z258,Z3842,Z258,Z258⟩,⟨(R u90 Z1264 90),(R (R Z5086 u22 22) u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R (R Z2240 u108 108) u111 111),Z5731,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u127 Z3057 127),(R (R Z7205 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z463,(R (R Z4266 u22 22) u86 86),Z463,Z463⟩,⟨(R Z1494 u95 95),Z5242,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R (R Z2503 u108 108) u111 111),(R Z5872 u120 120),(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩,⟨Z3226,(R (R Z7490 u24 24) u88 88),Z3226,Z3226⟩⟩,⟨⟨Z702,(R Z4740 u76 76),Z702,Z702⟩,⟨Z1800,(R (R (R Z5343 u22 22) u86 86) u102 102),Z1800,Z1800⟩,⟨Z2654,Z6833,Z2654,Z2654⟩,⟨Z3420,(R (R Z7707 u44 44) u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3672,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z967,(R Z4965 u76 76),Z967,Z967⟩,⟨Z2112,Z5495,Z2112,Z2112⟩,⟨(R u49 Z2932 49),Z7032,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3875,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u92 (R u90 Z1328 90) 92),Z5140,(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨(R Z2342 u111 111),(R Z5755 u102 102),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3108,Z7253,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4304 u22 22) u86 86) u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1536,Z5266,Z1536,Z1536⟩,⟨(R u113 Z2535 113),(R (R Z6734 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 (R (R Z3263 u95 95) u111 111) 127),(R (R Z7525 u24 24) u88 88),(R u127 (R (R Z3263 u95 95) u111 111) 127),(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩⟩,⟨⟨Z722,(R (R Z4788 u22 22) u86 86),Z722,Z722⟩,⟨(R u104 Z1845 104),(R (R (R Z5364 u22 22) u86 86) u102 102),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2693,Z6854,Z2693,Z2693⟩,⟨Z3465,Z7755,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3540,(R (R Z7808 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R u15 Z762 15),Z4867,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1919 u102 102),(R (R (R Z5384 u22 22) u86 86) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2744 113),(R (R Z6896 u44 44) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z180,Z3739,Z180,Z180⟩,⟨(R Z1046 u22 22),(R Z5052 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2155,Z5661,Z2155,Z2155⟩,⟨(R Z2990 u26 26),(R (R Z7123 u44 44) u108 108),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z353,(R Z4074 u76 76),Z353,Z353⟩,⟨Z1387,(R Z5175 u120 120),Z1387,Z1387⟩,⟨Z2364,(R Z5800 u102 102),Z2364,Z2364⟩,⟨Z3177,(R (R Z7309 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z622 15),(R Z4502 u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5288,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2571 113),Z6768,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3318,(R (R (R (R Z7559 u24 24) u44 44) u88 88) u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3598,(R (R Z7848 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4917 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1950 u40 40),(R (R Z5406 u22 22) u86 86),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R Z2801 u86 86) u120 120),(R (R Z6949 u24 24) u88 88),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z226 65),Z3799,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1168,(R (R Z5073 u22 22) u86 86),Z1168,Z1168⟩,⟨(R Z2188 u108 108),Z5713,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3023 63),(R (R Z7164 u44 44) u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4162,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1456,(R (R Z5203 u22 22) u86 86),Z1456,Z1456⟩,⟨(R Z2396 u102 102),Z5849,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3214,(R (R Z7407 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨Z681,Z4622,Z681,Z681⟩,⟨Z1762,(R (R Z5314 u22 22) u86 86),Z1762,Z1762⟩,⟨(R u113 Z2622 113),(R (R Z6803 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3373,(R (R Z7618 u44 44) u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3641,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z922,(R (R (R (R Z4943 u22 22) u76 76) u86 86) u102 102),Z922,Z922⟩,⟨(R (R u104 (R Z2079 u102 102) 104) u120 120),Z5462,(R (R u104 (R Z2079 u102 102) 104) u120 120),(R (R u104 (R Z2079 u102 102) 104) u120 120)⟩,⟨(R u127 Z2852 127),Z6998,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z268 u22 22),Z3849,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1273,Z5095,Z1273,Z1273⟩,⟨Z2312,Z5736,Z2312,Z2312⟩,⟨Z3068,(R (R Z7211 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4276 u22 22) u86 86),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1499 u95 95),Z5248,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2522 49),(R (R Z6717 u24 24) u88 88),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3233 63),(R (R Z7497 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z708,Z4751,Z708,Z708⟩,⟨Z1813,(R (R Z5350 u22 22) u86 86),Z1813,Z1813⟩,⟨Z2664,Z6837,Z2664,Z2664⟩,⟨Z3437,(R (R Z7723 u44 44) u108 108),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z147,Z3684,Z147,Z147⟩,⟨Z974,(R Z5001 u76 76),Z974,Z974⟩,⟨Z2121,(R Z5595 u120 120),Z2121,Z2121⟩,⟨(R u113 Z2952 113),(R (R Z7048 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3881,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1332 90),Z5144,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R Z2347 u111 111),(R Z5759 u102 102),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R Z3118 u108 108),(R (R Z7260 u44 44) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4333 u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1545 90),Z5270,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2539 113),Z6739,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3267 63),(R (R Z7529 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4793 u22 22) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 Z1851 104),(R (R Z5368 u22 22) u86 86),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2697,(R (R Z6869 u44 44) u108 108),Z2697,Z2697⟩,⟨Z3491,(R (R Z7761 u44 44) u108 108),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3500,Z7766,(R u1 Z5 1)⟩,⟨(R u79 Z742 79),(R (R Z4798 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1868 u108 108),(R (R (R Z5373 u22 22) u86 86) u102 102),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2705 49),(R (R Z6876 u44 44) u108 108),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z157,Z3701,Z157,Z157⟩,⟨(R u92 Z998 92),(R Z5008 u76 76),(R u92 Z998 92),(R u92 Z998 92)⟩,⟨Z2134,(R Z5608 u102 102),Z2134,Z2134⟩,⟨Z2961,(R (R Z7086 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z320 15),Z3886,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1356,Z5150,Z1356,Z1356⟩,⟨Z2352,(R Z5771 u120 120),Z2352,Z2352⟩,⟨(R u63 Z3140 63),(R (R Z7284 u44 44) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4438,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1629 u28 28) u31 31),Z5276,(R (R Z1629 u28 28) u31 31),(R (R Z1629 u28 28) u31 31)⟩,⟨(R u49 Z2544 49),Z6746,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3272 63),(R (R Z7540 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3572,Z7815,(R u65 Z30 65)⟩,⟨(R u15 Z767 15),Z4890,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1930,(R (R (R Z5389 u22 22) u86 86) u102 102),Z1930,Z1930⟩,⟨Z2756,Z6909,Z2756,Z2756⟩⟩,⟨⟨(R Z191 u76 76),Z3760,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1070 u86 86),Z5061,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2170,(R (R Z5677 u102 102) u120 120),Z2170,Z2170⟩,⟨(R u90 Z3001 90),Z7135,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4088 u76 76) u102 102),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u92 Z1425 92),(R Z5190 u120 120),(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨Z2375,(R Z5810 u102 102),Z2375,Z2375⟩,⟨Z3195,(R (R Z7317 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z646 79),(R Z4592 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1734,Z5296,Z1734,Z1734⟩,⟨(R u113 Z2576 113),(R (R Z6788 u44 44) u108 108),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3324,(R (R Z7564 u24 24) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3615,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4926 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2004 104),(R (R Z5411 u22 22) u86 86),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2806,(R (R Z6958 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z238 65),Z3826,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R (R Z5079 u22 22) u86 86) u102 102),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2229,(R Z5719 u102 102),Z2229,Z2229⟩,⟨(R u63 Z3036 63),Z7170,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4192 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1471 u31 31),Z5211,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R (R (R Z2475 u40 40) u44 44) u47 47),Z5858,(R (R (R Z2475 u40 40) u44 44) u47 47),(R (R (R Z2475 u40 40) u44 44) u47 47)⟩,⟨Z3219,Z7445,Z3219,Z3219⟩⟩,⟨⟨Z690,Z4706,Z690,Z690⟩,⟨Z1785,(R (R Z5320 u22 22) u86 86),Z1785,Z1785⟩,⟨(R u113 Z2634 113),Z6810,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3394,(R (R Z7626 u44 44) u108 108),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3651,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z948,(R (R (R Z4948 u22 22) u76 76) u86 86),Z948,Z948⟩,⟨Z2095,(R Z5474 u102 102),Z2095,Z2095⟩,⟨(R (R Z2883 u24 24) u40 40),Z7013,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z275,Z3862,Z275,Z275⟩,⟨(R u92 (R u90 Z1318 90) 92),(R Z5118 u102 102),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨Z2326,Z5748,Z2326,Z2326⟩,⟨(R (R Z3094 u28 28) u44 44),Z7219,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u90 Z495 90),(R (R Z4290 u22 22) u86 86),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1516,(R Z5259 u102 102),Z1516,Z1516⟩,⟨(R u113 Z2528 113),Z6725,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 (R (R Z3247 u31 31) u47 47) 63),(R (R (R (R Z7517 u24 24) u44 44) u88 88) u108 108),(R u63 (R (R Z3247 u31 31) u47 47) 63),(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩⟩,⟨⟨Z715,(R (R Z4768 u22 22) u86 86),Z715,Z715⟩,⟨Z1821,(R (R Z5355 u22 22) u86 86),Z1821,Z1821⟩,⟨Z2671,Z6844,Z2671,Z2671⟩,⟨Z3454,Z7728,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3510,(R (R Z7782 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R u79 Z748 79),(R Z4829 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1881,(R (R Z5377 u22 22) u86 86),Z1881,Z1881⟩,⟨(R u113 Z2727 113),Z6880,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z161,Z3716,Z161,Z161⟩,⟨(R u92 Z1005 92),(R Z5014 u76 76),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2142,(R Z5619 u102 102),Z2142,Z2142⟩,⟨Z2971,(R (R Z7091 u24 24) u88 88),Z2971,Z2971⟩⟩,⟨⟨(R u79 Z335 79),Z4006,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5161 u102 102),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2357,Z5784,Z2357,Z2357⟩,⟨(R u127 Z3154 127),Z7290,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4466,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R Z1656 u88 88) u95 95),(R Z5280 u102 102),(R (R Z1656 u88 88) u95 95),(R (R Z1656 u88 88) u95 95)⟩,⟨(R u49 Z2548 49),Z6753,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3293 127),(R (R Z7544 u24 24) u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z35,Z3578,(R (R Z7836 u44 44) u108 108),Z35⟩,⟨(R u79 Z788 79),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1934,(R (R Z5395 u22 22) u86 86),Z1934,Z1934⟩,⟨Z2767,(R (R Z6918 u24 24) u88 88),Z2767,Z2767⟩⟩,⟨⟨(R u1 Z195 1),Z3764,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1075,Z5065,Z1075,Z1075⟩,⟨Z2181,Z5692,Z2181,Z2181⟩,⟨(R u90 Z3006 90),(R (R Z7147 u44 44) u108 108),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4120 u76 76),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u92 (R u90 Z1433 90) 92),(R (R Z5195 u22 22) u86 86),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨Z2381,(R (R Z5814 u102 102) u120 120),Z2381,Z2381⟩,⟨Z3201,Z7350,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z657 79),(R Z4608 u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1752,Z5303,Z1752,Z1752⟩,⟨(R u49 Z2595 49),(R (R Z6795 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3342,Z7595,Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3619,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z887 u22 22),(R Z4932 u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u104 Z2010 104),(R (R (R Z5415 u22 22) u86 86) u120 120),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z2815 63),Z6982,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z249,Z3830,Z249,Z249⟩,⟨(R Z1259 u26 26),(R (R Z5083 u22 22) u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z5723 u102 102),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u127 Z3050 127),(R (R Z7197 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z455,Z4250,Z455,Z455⟩,⟨Z1482,Z5235,Z1482,Z1482⟩,⟨(R (R (R Z2479 u40 40) u44 44) u47 47),(R Z5869 u120 120),(R (R (R Z2479 u40 40) u44 44) u47 47),(R (R (R Z2479 u40 40) u44 44) u47 47)⟩,⟨Z3223,(R (R Z7480 u44 44) u108 108),Z3223,Z3223⟩⟩,⟨⟨Z695,(R Z4726 u120 120),Z695,Z695⟩,⟨Z1796,(R (R Z5326 u22 22) u86 86),Z1796,Z1796⟩,⟨Z2647,Z6829,Z2647,Z2647⟩,⟨Z3412,Z7695,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3660,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z964,(R Z4955 u76 76),Z964,Z964⟩,⟨Z2107,Z5481,Z2107,Z2107⟩,⟨(R u49 Z2920 49),(R (R Z7028 u44 44) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3868,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u92 (R u90 Z1325 90) 92),(R Z5135 u120 120),(R u92 (R u90 Z1325 90) 92),(R u92 (R u90 Z1325 90) 92)⟩,⟨Z2330,Z5752,Z2330,Z2330⟩,⟨Z3099,Z7246,Z3099,Z3099⟩⟩,⟨⟨(R u90 Z505 90),(R (R (R Z4301 u22 22) u86 86) u120 120),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1530,Z5263,Z1530,Z1530⟩,⟨(R u113 Z2532 113),Z6729,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3253 127),(R (R Z7521 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z719,(R (R Z4784 u22 22) u86 86),Z719,Z719⟩,⟨(R (R Z1840 u40 40) u44 44),(R (R Z5361 u22 22) u86 86),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2687,(R (R Z6851 u44 44) u108 108),Z2687,Z2687⟩,⟨Z3462,(R (R Z7743 u44 44) u108 108),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3524,(R (R Z7790 u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R u15 Z759 15),Z4857,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1912,(R (R Z5381 u22 22) u86 86),Z1912,Z1912⟩,⟨(R u113 Z2738 113),Z6891,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z174,Z3724,Z174,Z174⟩,⟨(R u92 Z1016 92),(R (R Z5027 u76 76) u102 102),(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2146,(R Z5654 u102 102),Z2146,Z2146⟩,⟨(R Z2987 u26 26),Z7098,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4052 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u92 Z1375 92),Z5165,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2361,(R Z5797 u102 102),Z2361,Z2361⟩,⟨(R u127 Z3165 127),Z7296,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4490,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5284 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2568 113),(R (R Z6759 u44 44) u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3300 127),(R (R Z7556 u24 24) u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3593,(R (R Z7845 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R Z810 u76 76),(R Z4911 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1944,(R (R Z5401 u22 22) u86 86),Z1944,Z1944⟩,⟨(R Z2778 u22 22),(R (R Z6941 u44 44) u108 108),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u1 Z213 1),Z3774,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1145,(R Z5070 u120 120),Z1145,Z1145⟩,⟨(R Z2185 u108 108),Z5707,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u90 Z3011 90),Z7159,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4127 u22 22) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1447,(R (R (R Z5199 u22 22) u86 86) u102 102),Z1447,Z1447⟩,⟨Z2390,Z5833,Z2390,Z2390⟩,⟨Z3211,(R (R Z7400 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨Z669,(R Z4618 u102 102),Z669,Z669⟩,⟨(R Z1759 u102 102),Z5309,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2609 49),(R (R Z6800 u24 24) u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3357,(R (R Z7607 u44 44) u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u90 Z905 90),(R (R (R Z4939 u22 22) u76 76) u86 86),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u104 Z2065 104),Z5447,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z2847 127),Z6993,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z260,Z3845,Z260,Z260⟩,⟨(R u90 Z1265 90),(R (R Z5087 u22 22) u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2241 u111 111),Z5733,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 Z3061 127),(R (R Z7206 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z466,(R (R Z4270 u22 22) u86 86),Z466,Z466⟩,⟨(R Z1495 u95 95),(R Z5244 u120 120),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u49 Z2510 49),Z6713,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3227,(R (R Z7491 u24 24) u88 88),Z3227,Z3227⟩⟩,⟨⟨Z704,(R Z4744 u76 76),Z704,Z704⟩,⟨Z1808,(R (R Z5345 u22 22) u86 86),Z1808,Z1808⟩,⟨Z2656,(R (R Z6834 u44 44) u108 108),Z2656,Z2656⟩,⟨Z3432,Z7708,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z139,Z3680,Z139,Z139⟩,⟨Z969,(R Z4991 u76 76),Z969,Z969⟩,⟨Z2113,Z5504,Z2113,Z2113⟩,⟨(R u113 Z2940 113),Z7034,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z300,Z3878,Z300,Z300⟩,⟨(R u92 (R u90 Z1329 90) 92),Z5141,(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨(R Z2343 u111 111),(R Z5756 u102 102),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u92 Z3110 92),Z7254,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4306 u22 22) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 Z1538 90),Z5267,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2536 113),Z6735,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3264,(R (R (R (R Z7526 u24 24) u44 44) u88 88) u108 108),Z3264,Z3264⟩⟩,⟨⟨Z723,(R (R Z4789 u22 22) u86 86),Z723,Z723⟩,⟨Z1847,(R (R Z5365 u22 22) u86 86),Z1847,Z1847⟩,⟨(R Z2694 u120 120),(R (R Z6858 u44 44) u108 108),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3467,Z7758,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3553,(R (R Z7809 u44 44) u108 108),(R u65 Z26 65)⟩,⟨(R u15 Z763 15),(R Z4869 u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1920 u102 102),(R (R (R Z5385 u22 22) u86 86) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2745 113),Z6897,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z183,Z3741,Z183,Z183⟩,⟨(R Z1048 u22 22),(R (R Z5055 u76 76) u120 120),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2156,(R Z5663 u102 102),Z2156,Z2156⟩,⟨(R Z2991 u26 26),Z7129,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4077 u76 76),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1393 u95 95),Z5177,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2365,(R Z5801 u102 102),Z2365,Z2365⟩,⟨Z3182,(R (R Z7310 u24 24) u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z630 15),Z4538,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5292,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2572 113),(R (R Z6779 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3319,(R (R (R (R Z7560 u24 24) u44 44) u88 88) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3601,Z7849,(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4918 u76 76) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1977,(R (R Z5407 u22 22) u86 86),Z1977,Z1977⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R Z6951 u24 24) u88 88),(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z227 65),Z3810,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1174,(R (R Z5075 u22 22) u86 86),Z1174,Z1174⟩,⟨Z2189,(R Z5714 u120 120),Z2189,Z2189⟩,⟨(R u63 Z3024 63),(R (R Z7165 u44 44) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4166,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1464,(R (R Z5204 u22 22) u86 86),Z1464,Z1464⟩,⟨(R Z2398 u102 102),(R Z5850 u120 120),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3215,(R (R Z7408 u24 24) u88 88),Z3215,Z3215⟩⟩,⟨⟨Z682,Z4626,Z682,Z682⟩,⟨(R Z1763 u102 102),(R (R Z5315 u22 22) u86 86),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2623 113),(R (R Z6804 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3375,Z7620,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3642,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z936,(R (R (R Z4944 u22 22) u76 76) u86 86),Z936,Z936⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u120 120),(R Z5464 u102 102),(R (R u104 (R Z2080 u102 102) 104) u120 120),(R (R u104 (R Z2080 u102 102) 104) u120 120)⟩,⟨(R Z2855 u120 120),Z6999,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R Z270 u22 22),Z3854,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1287,Z5098,Z1287,Z1287⟩,⟨Z2314,Z5737,Z2314,Z2314⟩,⟨Z3071,(R (R Z7212 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R Z483 u26 26),(R (R (R Z4278 u22 22) u86 86) u102 102),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1500,(R Z5249 u102 102),Z1500,Z1500⟩,⟨(R u49 Z2524 49),Z6720,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3234 63),(R (R Z7498 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z710,(R (R Z4752 u22 22) u86 86),Z710,Z710⟩,⟨Z1814,(R (R Z5351 u22 22) u86 86),Z1814,Z1814⟩,⟨Z2665,Z6838,Z2665,Z2665⟩,⟨Z3439,(R (R Z7724 u44 44) u108 108),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z148,Z3686,Z148,Z148⟩,⟨Z980,(R (R Z5003 u76 76) u102 102),Z980,Z980⟩,⟨Z2122,(R Z5599 u102 102),Z2122,Z2122⟩,⟨(R u113 Z2953 113),Z7051,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3882,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1333 90),(R Z5145 u120 120),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2348,(R Z5760 u102 102),Z2348,Z2348⟩,⟨Z3124,(R (R Z7267 u44 44) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z550 79),(R Z4335 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1550 u86 86),Z5272,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2540 113),Z6740,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3268 63),(R (R Z7530 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4794 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 Z1856 104),(R (R Z5369 u22 22) u86 86),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2698 u120 120),Z6872,(R Z2698 u120 120),(R Z2698 u120 120)⟩,⟨Z3493,(R (R Z7762 u44 44) u108 108),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3505,Z7767,(R u1 Z6 1)⟩,⟨(R u79 Z743 79),Z4809,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1871,(R (R Z5374 u22 22) u86 86),Z1871,Z1871⟩,⟨(R u49 Z2706 49),(R (R Z6877 u44 44) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z158,Z3703,Z158,Z158⟩,⟨Z999,(R (R Z5009 u76 76) u120 120),Z999,Z999⟩,⟨Z2135,Z5616,Z2135,Z2135⟩,⟨Z2965,(R (R Z7087 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z3911 u22 22) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1357,(R Z5158 u102 102),Z1357,Z1357⟩,⟨Z2353,Z5772,Z2353,Z2353⟩,⟨(R u127 Z3151 127),(R (R Z7285 u44 44) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4442,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1630 u24 24) u31 31),(R Z5277 u102 102),(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,⟨(R u49 Z2545 49),Z6747,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3273 63),(R (R (R (R Z7541 u24 24) u44 44) u88 88) u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3574,(R (R Z7833 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R u15 Z768 15),Z4899,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1931,(R (R Z5390 u22 22) u86 86),Z1931,Z1931⟩,⟨Z2761,(R (R Z6912 u44 44) u108 108),Z2761,Z2761⟩⟩,⟨⟨(R Z192 u76 76),Z3761,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R Z1071 u86 86),Z5062,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2172,(R Z5678 u102 102),Z2172,Z2172⟩,⟨Z3002,Z7136,Z3002,Z3002⟩⟩,⟨⟨(R u104 Z386 104),(R Z4104 u76 76),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u92 Z1427 92),(R Z5191 u120 120),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2377,(R (R Z5811 u102 102) u120 120),Z2377,Z2377⟩,⟨Z3196,(R (R Z7318 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z647 79),(R Z4596 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1735,Z5297,Z1735,Z1735⟩,⟨(R u113 Z2577 113),Z6789,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3325,(R (R Z7565 u24 24) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3616,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z864,(R Z4927 u76 76),Z864,Z864⟩,⟨(R u104 Z2006 104),(R (R (R Z5412 u22 22) u86 86) u120 120),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z2808 63),Z6960,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3827,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1181 u95 95),(R (R Z5080 u22 22) u86 86),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2230,(R Z5720 u102 102),Z2230,Z2230⟩,⟨(R u63 Z3037 63),(R (R Z7174 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4206,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1478,(R Z5213 u102 102),Z1478,Z1478⟩,⟨(R (R (R Z2476 u40 40) u44 44) u47 47),Z5864,(R (R (R Z2476 u40 40) u44 44) u47 47),(R (R (R Z2476 u40 40) u44 44) u47 47)⟩,⟨Z3220,(R (R Z7448 u44 44) u108 108),Z3220,Z3220⟩⟩,⟨⟨Z691,(R Z4710 u120 120),Z691,Z691⟩,⟨Z1786,(R (R Z5323 u22 22) u86 86),Z1786,Z1786⟩,⟨(R u113 Z2635 113),(R (R Z6813 u44 44) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3395,Z7689,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3652,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z949,(R (R (R (R Z4949 u22 22) u76 76) u86 86) u120 120),Z949,Z949⟩,⟨Z2099,(R Z5477 u102 102),Z2099,Z2099⟩,⟨(R (R Z2884 u24 24) u40 40),Z7014,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z284,Z3863,Z284,Z284⟩,⟨(R u90 Z1320 90),(R Z5124 u120 120),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2327,Z5749,Z2327,Z2327⟩,⟨(R (R Z3095 u28 28) u44 44),(R (R Z7222 u44 44) u108 108),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4292 u22 22) u86 86),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5260,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2529 113),(R (R Z6726 u44 44) u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3248 127),(R (R Z7518 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z716,(R Z4775 u102 102),Z716,Z716⟩,⟨Z1822,(R (R Z5356 u22 22) u86 86),Z1822,Z1822⟩,⟨Z2681,Z6846,Z2681,Z2681⟩,⟨Z3456,Z7730,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3517,(R (R Z7787 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R u79 Z751 79),Z4839,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1894,(R (R Z5378 u22 22) u86 86),Z1894,Z1894⟩,⟨(R u113 Z2731 113),Z6883,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z164,Z3719,Z164,Z164⟩,⟨(R u92 Z1010 92),(R (R Z5022 u76 76) u102 102),(R u92 Z1010 92),(R u92 Z1010 92)⟩,⟨Z2143,(R (R Z5622 u102 102) u120 120),Z2143,Z2143⟩,⟨Z2976,(R (R Z7092 u24 24) u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z340 79),Z4018,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u92 Z1369 92),(R (R Z5162 u102 102) u120 120),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2358,Z5788,Z2358,Z2358⟩,⟨(R u127 Z3162 127),Z7291,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4470,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5281 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2549 49),Z6754,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3294 127),(R (R (R (R Z7552 u24 24) u44 44) u88 88) u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3579,Z7839,(R u1 Z36 1)⟩,⟨(R u79 Z792 79),(R Z4906 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1941,(R (R Z5398 u22 22) u86 86),Z1941,Z1941⟩,⟨(R Z2775 u22 22),Z6921,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u1 Z200 1),Z3765,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1129,Z5066,Z1129,Z1129⟩,⟨Z2182,(R Z5699 u120 120),Z2182,Z2182⟩,⟨(R u90 Z3007 90),Z7150,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R Z400 u88 88),Z4122,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u92 (R u90 Z1435 90) 92),(R (R Z5196 u22 22) u86 86),(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨Z2384,(R (R Z5815 u102 102) u120 120),Z2384,Z2384⟩,⟨Z3208,(R (R Z7365 u44 44) u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4610 u102 102) u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1753,(R Z5304 u120 120),Z1753,Z1753⟩,⟨(R u49 Z2597 49),(R (R Z6796 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3345,(R (R Z7600 u44 44) u108 108),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z888 u26 26),(R Z4933 u76 76),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z2029 u111 111),(R (R (R Z5416 u22 22) u86 86) u120 120),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u63 Z2824 63),Z6984,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z251,Z3831,Z251,Z251⟩,⟨(R Z1260 u26 26),(R (R Z5084 u22 22) u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z5724 u102 102),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u127 Z3051 127),(R (R Z7202 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z459,(R (R Z4254 u22 22) u86 86),Z459,Z459⟩,⟨Z1490,(R Z5238 u102 102),Z1490,Z1490⟩,⟨(R u104 Z2494 104),(R Z5870 u120 120),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3224,(R (R Z7481 u44 44) u108 108),Z3224,Z3224⟩⟩,⟨⟨Z696,(R Z4733 u76 76),Z696,Z696⟩,⟨Z1798,(R (R Z5341 u22 22) u86 86),Z1798,Z1798⟩,⟨Z2652,Z6830,Z2652,Z2652⟩,⟨Z3417,(R (R Z7700 u44 44) u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3661,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z965,(R Z4962 u76 76),Z965,Z965⟩,⟨Z2108,Z5487,Z2108,Z2108⟩,⟨(R u49 Z2921 49),(R (R Z7029 u44 44) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3873,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u92 (R u90 Z1326 90) 92),Z5136,(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨Z2331,(R Z5753 u102 102),Z2331,Z2331⟩,⟨(R u92 Z3101 92),Z7249,(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R Z507 u76 76),(R (R (R Z4302 u22 22) u86 86) u120 120),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u90 Z1532 90),Z5264,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2533 113),Z6731,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3254 127),(R (R Z7522 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z720,(R (R Z4786 u22 22) u86 86),Z720,Z720⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z5362 u22 22) u86 86),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2688,Z6852,Z2688,Z2688⟩,⟨Z3463,Z7745,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3525,Z7791,(R u65 Z23 65)⟩,⟨(R u15 Z760 15),Z4858,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1913,(R (R (R Z5382 u22 22) u86 86) u102 102),Z1913,Z1913⟩,⟨(R u113 Z2739 113),Z6892,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z177,Z3733,Z177,Z177⟩,⟨(R Z1019 u88 88),(R (R Z5028 u76 76) u102 102),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2153,Z5656,Z2153,Z2153⟩,⟨(R Z2988 u26 26),Z7099,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4058 u22 22) u76 76) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u92 Z1376 92),Z5173,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2362,(R Z5798 u102 102),Z2362,Z2362⟩,⟨(R u127 Z3166 127),Z7305,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z618,Z4494,Z618,Z618⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5285,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2569 113),Z6762,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R Z3316 u120 120),(R (R (R (R Z7557 u24 24) u44 44) u88 88) u108 108),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3595,(R (R Z7846 u44 44) u108 108),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4912 u76 76) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1946 u40 40),(R (R Z5402 u22 22) u86 86),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z2779 u22 22),(R (R Z6946 u24 24) u88 88),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u65 Z221 65),Z3793,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1153 u24 24) u31 31),Z5071,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R Z2186 u108 108),(R Z5708 u102 102),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3012,Z7162,Z3012,Z3012⟩⟩,⟨⟨(R u1 Z424 1),(R Z4156 u102 102),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1452,(R (R Z5200 u22 22) u86 86),Z1452,Z1452⟩,⟨Z2393,Z5837,Z2393,Z2393⟩,⟨Z3212,(R (R Z7401 u24 24) u88 88),Z3212,Z3212⟩⟩,⟨⟨Z671,(R Z4619 u102 102),Z671,Z671⟩,⟨(R Z1760 u102 102),(R Z5310 u120 120),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2610 49),(R (R (R (R Z6801 u24 24) u44 44) u88 88) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3359,Z7608,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z87,Z3637,Z87,Z87⟩,⟨(R Z913 u86 86),(R (R (R Z4941 u22 22) u76 76) u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u104 Z2074 104),Z5457,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u127 Z2849 127),(R (R Z6996 u44 44) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z262,Z3847,Z262,Z262⟩,⟨(R u90 Z1267 90),Z5092,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2295,Z5734,Z2295,Z2295⟩,⟨(R u127 Z3062 127),(R (R Z7207 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z470,(R (R Z4272 u22 22) u86 86),Z470,Z470⟩,⟨(R Z1496 u95 95),Z5246,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u49 Z2511 49),Z6714,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3228,(R (R Z7495 u24 24) u88 88),Z3228,Z3228⟩⟩,⟨⟨Z705,(R Z4747 u76 76),Z705,Z705⟩,⟨Z1809,(R (R Z5348 u22 22) u86 86),Z1809,Z1809⟩,⟨Z2658,Z6835,Z2658,Z2658⟩,⟨Z3434,Z7710,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z141,Z3682,Z141,Z141⟩,⟨Z970,(R Z4992 u76 76),Z970,Z970⟩,⟨Z2115,(R Z5507 u120 120),Z2115,Z2115⟩,⟨(R u113 Z2943 113),(R (R Z7039 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3879,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u92 (R u90 Z1330 90) 92),Z5142,(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R Z2344 u111 111),(R Z5757 u102 102),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u92 Z3112 92),Z7255,(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4308 u22 22) u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u90 Z1539 90),(R Z5268 u102 102),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2537 113),Z6737,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3265 63),(R (R Z7527 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4790 u22 22) u86 86) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1848,(R (R Z5366 u22 22) u86 86),Z1848,Z1848⟩,⟨(R Z2695 u120 120),Z6860,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3488,(R (R Z7759 u44 44) u108 108),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3557,(R (R Z7810 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R u15 Z764 15),(R Z4874 u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1922 u102 102),(R (R (R Z5386 u22 22) u86 86) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2750,Z6899,Z2750,Z2750⟩⟩,⟨⟨Z186,Z3756,Z186,Z186⟩,⟨Z1063,(R Z5056 u76 76),Z1063,Z1063⟩,⟨Z2167,(R Z5672 u102 102),Z2167,Z2167⟩,⟨(R u90 Z2995 90),Z7131,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4078 u76 76),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u92 (R u90 Z1421 90) 92),Z5183,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨Z2366,(R Z5803 u102 102),Z2366,Z2366⟩,⟨Z3188,(R (R Z7314 u24 24) u88 88),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z634 15),(R Z4542 u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1712,Z5293,Z1712,Z1712⟩,⟨(R u113 Z2573 113),Z6782,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3320,(R (R Z7561 u24 24) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3602,Z7852,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4919 u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z1999 u40 40) u47 47),(R (R Z5408 u22 22) u86 86),(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R (R Z6954 u24 24) u44 44) u88 88) u108 108),(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z232 65),Z3813,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z5076 u22 22) u86 86),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R (R Z2211 u44 44) u47 47),Z5715,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R u63 Z3025 63),(R (R Z7166 u44 44) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4186,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1465,(R (R (R Z5205 u22 22) u86 86) u120 120),Z1465,Z1465⟩,⟨(R Z2399 u102 102),(R Z5851 u120 120),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3216,(R (R Z7409 u24 24) u88 88),Z3216,Z3216⟩⟩,⟨⟨Z683,(R Z4662 u120 120),Z683,Z683⟩,⟨Z1765,(R (R Z5316 u22 22) u86 86),Z1765,Z1765⟩,⟨(R u113 Z2624 113),(R (R Z6805 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3378,(R (R Z7623 u44 44) u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3644,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z937,(R (R (R Z4945 u22 22) u76 76) u86 86),Z937,Z937⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u120 120),Z5466,(R (R u104 (R Z2082 u102 102) 104) u120 120),(R (R u104 (R Z2082 u102 102) 104) u120 120)⟩,⟨Z2860,(R (R Z7004 u44 44) u108 108),Z2860,Z2860⟩⟩,⟨⟨(R Z271 u22 22),Z3858,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u92 (R u90 Z1315 90) 92),Z5101,(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨(R Z2317 u47 47),Z5741,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3073,(R (R Z7213 u24 24) u88 88),Z3073,Z3073⟩⟩,⟨⟨(R Z484 u26 26),(R (R (R Z4280 u22 22) u86 86) u102 102),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1503,Z5254,Z1503,Z1503⟩,⟨(R u113 Z2525 113),Z6721,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3237 63),(R (R Z7499 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z711,Z4753,Z711,Z711⟩,⟨Z1815,(R (R Z5352 u22 22) u86 86),Z1815,Z1815⟩,⟨Z2666,Z6840,Z2666,Z2666⟩,⟨Z3445,(R (R Z7725 u44 44) u108 108),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z150,Z3688,Z150,Z150⟩,⟨Z986,(R Z5004 u76 76),Z986,Z986⟩,⟨Z2130,Z5601,Z2130,Z2130⟩,⟨(R u113 Z2955 113),(R (R Z7054 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3883,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u90 Z1339 90),Z5146,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2349,Z5761,Z2349,Z2349⟩,⟨(R u63 Z3125 63),Z7268,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4336 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1606,Z5273,Z1606,Z1606⟩,⟨Z2541,Z6742,Z2541,Z2541⟩,⟨(R u63 Z3269 63),(R (R Z7533 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4795 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z1857 104),(R (R (R Z5370 u22 22) u86 86) u120 120),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2699 u120 120),Z6873,(R Z2699 u120 120),(R Z2699 u120 120)⟩,⟨Z3495,Z7763,Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34754 ok34754)
