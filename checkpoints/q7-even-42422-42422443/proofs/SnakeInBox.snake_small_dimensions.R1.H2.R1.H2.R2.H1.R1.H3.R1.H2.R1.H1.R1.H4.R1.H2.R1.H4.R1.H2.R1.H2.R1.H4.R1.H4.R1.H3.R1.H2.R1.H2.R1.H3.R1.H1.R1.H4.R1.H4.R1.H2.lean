import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
private def s35579 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162419) (lf 7969939296925250109496) (lf 57349)) (node (lf 1269903) (lf 864791188308672528) (lf 1269903) (lf 1269903)) (node (lf 516143) (lf 860268901815189512) (lf 516143) (lf 516143)) (node (lf 16846250155) (lf 6936777487219280986120) (lf 16846250155) (lf 16846250155))) (node (node (lf 10268778631) (lf 3260781) (lf 10268778631) (lf 10268778631)) (node (lf 15637880969) (lf 963853889584152600) (lf 15637880969) (lf 15637880969)) (node (lf 1728595) (lf 891817739512496148) (lf 1728595) (lf 1728595)) (node (lf 138554908754148) (lf 6936804511016068513804) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 7748434236364146507923) (lf 107212853477404) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1433647) (lf 864785693971841068) (lf 1433647) (lf 1433647)) (node (lf 136354006220952) (lf 945860936517435434) (lf 136354006220952) (lf 136354006220952)) (node (lf 16846250203) (lf 7969939277134040809492) (lf 16846250203) (lf 16846250203))) (node (node (lf 7969822186296669536392) (lf 13087014990) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1405158271937331224) (lf 117660629778496) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 8929278100447367282850) (lf 1004423677276291154) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034753) (lf 9003056033251550101540) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1597575) (lf 3408193) (lf 8560181066288524214332) (lf 1597575)) (node (lf 6509830169) (lf 119854284357648) (lf 6509830169) (lf 6509830169)) (node (lf 1153027620231151776) (lf 1004423672310235144) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16980484325) (lf 8560136001704948105224) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476787339) (lf 3219847) (lf 11476787339) (lf 11476787339)) (node (lf 129205167038635) (lf 117658213859356) (lf 129205167038635) (lf 129205167038635)) (node (lf 5973368853) (lf 860278799299035172) (lf 5973368853) (lf 5973368853)) (node (lf 16577781975) (lf 9002956940865608237068) (lf 16577781975) (lf 16577781975))) (node (node (lf 3691192343) (lf 11677319203) (lf 3691192343) (lf 3691192343)) (node (lf 4362461201) (lf 9298276000423524368428) (lf 4362461201) (lf 4362461201)) (node (lf 6510321755) (lf 1062972119552196658) (lf 6510321755) (lf 6510321755)) (node (lf 114852565098911132447113276) (lf 7969741127546529169444) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14698111115) (lf 136352529055840) (lf 14698111115) (lf 14698111115)) (node (lf 33539064487963) (lf 136354072559706) (lf 33539064487963) (lf 33539064487963)) (node (lf 15906676901) (lf 1044956072647655516) (lf 15906676901) (lf 15906676901)) (node (lf 3211529) (lf 8707773021182350671910) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9463472261) (lf 3457359) (lf 8707908141265799938108) (lf 9463472261)) (node (lf 1351717) (lf 7084324427007554584600) (lf 1351717) (lf 1351717)) (node (lf 14564253833) (lf 1004396184787566604) (lf 14564253833) (lf 14564253833)) (node (lf 7584194665) (lf 6124985642184786214924) (lf 7584194665) (lf 7584194665))) (node (node (lf 11610988683) (lf 107212852920336) (lf 11610988683) (lf 11610988683)) (node (lf 33538124898341) (lf 1134992876326748188) (lf 33538124898341) (lf 33538124898341)) (node (lf 1761367) (lf 1004421475165995044) (lf 1761367) (lf 1761367)) (node (lf 136905775554793) (lf 9002749779680795328532) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 31337759301653) (lf 1597518) (lf 31337759301653) (lf 31337759301653)) (node (lf 102816619585683) (lf 837765194645454894) (lf 102816619585683) (lf 102816619585683)) (node (lf 1826911) (lf 909832140706365500) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345000124) (lf 7748461263454904713252) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 85837127663781805736230924) (lf 1134990677302771728) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9224227823600260169882) (lf 981886980865081402) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16577781959) (lf 6936606350433440595976) (lf 16577781959) (lf 16577781959)) (node (lf 3424537) (lf 7969840210036866383914) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208302727) (lf 3490145) (lf 8560262143176444936274) (lf 11208302727)) (node (lf 10847144912192639614982) (lf 105563317338136) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1053962173196812426) (lf 1044957718492545036) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846315731) (lf 8560027917512914272268) (lf 16846315731) (lf 16846315731))) (node (node (lf 2214731785) (lf 10939990040) (lf 2214731785) (lf 2214731785)) (node (lf 103915460059301) (lf 11543642156) (lf 103915460059301) (lf 103915460059301)) (node (lf 9076798001593970114710) (lf 909832139229970470) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9187586568371679461560) (lf 7748461254658811691028) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 101715094462613) (lf 981891933365026870) (lf 101715094462613) (lf 101715094462613)) (node (lf 93696104730989123407757334) (lf 105565330604086) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 942187) (lf 1044943978019749958) (lf 942187) (lf 942187)) (node (lf 2056415) (lf 8707755005684329529380) (lf 2056415) (lf 2056415))) (node (node (lf 8117288054694580748428) (lf 11677319184) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 103916399599773) (lf 1117010363385905238) (lf 103916399599773) (lf 103916399599773)) (node (lf 1908965) (lf 6936714436824497684488) (lf 1908965) (lf 1908965)) (node (lf 3309861) (lf 9003001997752602951730) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 90119) (lf 3424567) (lf 9002956965054864048184) (lf 90119)) (node (lf 1564823) (lf 864793387331960848) (lf 1564823) (lf 1564823)) (node (lf 1564847) (lf 860278797419986952) (lf 1564847) (lf 1564847)) (node (lf 68727060930667) (lf 7453313342881852227592) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10268778629) (lf 3457393) (lf 10268778629) (lf 10268778629)) (node (lf 1044936279761125512) (lf 83570400690200) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 6107586579) (lf 945860935041040404) (lf 6107586579) (lf 6107586579)) (node (lf 8121147495) (lf 8560117989505461846028) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182728842672787832836) (lf 11543085091) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 96218744414351) (lf 963864884700430380) (lf 96218744414351) (lf 96218744414351)) (node (lf 50033349713947) (lf 1004423674591936554) (lf 50033349713947) (lf 50033349713947)) (node (lf 2072701) (lf 9002956945263654748180) (lf 2072701) (lf 2072701))) (node (node (lf 1946378251) (lf 117660831187030) (lf 1946378251) (lf 1946378251)) (node (lf 106115288719513) (lf 136352327729216) (lf 106115288719513) (lf 106115288719513)) (node (lf 860261) (lf 1098993765584617535) (lf 860261) (lf 860261)) (node (lf 17249050817) (lf 6936804525309719674918) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 8707773033276978577468) (lf 7158066364012550996100)) (node (lf 10805813401) (lf 138546787385360) (lf 10805813401) (lf 10805813401)) (node (lf 1728707) (lf 1062954524547579912) (lf 1728707) (lf 1728707)) (node (lf 1957999) (lf 8707773004689676255240) (lf 1957999) (lf 1957999))) (node (node (lf 13624500363) (lf 3441021) (lf 13624500363) (lf 13624500363)) (node (lf 129204361715851) (lf 136349911810076) (lf 129204361715851) (lf 129204361715851)) (node (lf 679957) (lf 860288694903832612) (lf 679957) (lf 679957)) (node (lf 2039929) (lf 9003001976861882023948) (lf 2039929) (lf 2039929))) (node (node (lf 5838921751) (lf 878304193596047406) (lf 5838921751) (lf 5838921751)) (node (lf 7583834157) (lf 117659421818926) (lf 7583834157) (lf 7583834157)) (node (lf 6241869853) (lf 1004413779926663224) (lf 6241869853) (lf 6241869853)) (node (lf 139105067245757) (lf 6789167521225479897124) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 33537051025421) (lf 702645106632753168) (lf 33537051025421) (lf 33537051025421)) (node (lf 94905178124558541550665770) (lf 16912449632) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7449944167) (lf 1098999268176199772) (lf 7449944167) (lf 7449944167)) (node (lf 3178765) (lf 8117540261217354580006) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074117765) (lf 3359063) (lf 8560262136579375169606) (lf 11074117765)) (node (lf 1315106069256880132) (lf 774702705234247704) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 15638143113) (lf 1004403881369075724) (lf 15638143113) (lf 15638143113)) (node (lf 1990771) (lf 7969660049559096819724) (lf 1990771) (lf 1990771))) (node (node (lf 11611119757) (lf 1597456) (lf 11611119757) (lf 11611119757)) (node (lf 59927477723179) (lf 8043564137036567134252) (lf 59927477723179) (lf 59927477723179)) (node (lf 103367511432038939215151174) (lf 1044957720103157796) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303956283625) (lf 7969741118750436147220) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 31337759285257) (lf 1335392) (lf 31337759285257) (lf 31337759285257)) (node (lf 837769598262853778) (lf 864786792409727022) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 778319) (lf 972882535489667132) (lf 778319) (lf 778319)) (node (lf 1056891) (lf 8707691955289546227748) (lf 1056891) (lf 1056891))) (node (node (lf 103914386186381) (lf 85768349646864) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723839311931) (lf 9150548936441364922432) (lf 68723839311931) (lf 68723839311931)) (node (lf 1908841) (lf 9002641686692668473352) (lf 1908841) (lf 1908841)) (node (lf 3440925) (lf 9002857878166480322602) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208417415) (lf 3195235) (lf 9003002015344788996178) (lf 11208417415)) (node (lf 12282290311) (lf 10201333784) (lf 12282290311) (lf 12282290311)) (node (lf 15906611403) (lf 1099000914021089292) (lf 15906611403) (lf 15906611403)) (node (lf 2007157) (lf 6789149493632830849036) (lf 2007157) (lf 2007157))) (node (node (lf 3422724115) (lf 864780748853870616) (lf 3422724115) (lf 3422724115)) (node (lf 130304812884139) (lf 819749695416352812) (lf 130304812884139) (lf 130304812884139)) (node (lf 5973401625) (lf 1004421475300212774) (lf 5973401625) (lf 5973401625)) (node (lf 8389615731) (lf 8707691946493453205524) (lf 8389615731) (lf 8389615731))) (node (node (lf 88520954912905) (lf 1135014320695902262) (lf 88520954912905) (lf 88520954912905)) (node (lf 101717107859607) (lf 12214599734) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990885) (lf 1004418179181199434) (lf 1990885) (lf 1990885)) (node (lf 2023615) (lf 8707773020082839044132) (lf 2023615) (lf 2023615))) (node (node (lf 8117414157133615890572) (lf 95665028186128) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 139101174472877) (lf 119854284406874) (lf 139101174472877) (lf 139101174472877)) (node (lf 8255283307) (lf 8707601867903835865096) (lf 8255283307) (lf 8255283307)) (node (lf 3227943) (lf 8117414170323392626744) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1106053) (lf 3211577) (lf 9002983986652628320312) (lf 1106053)) (node (lf 8191210140627507527822) (lf 105560632983568) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8657575997) (lf 1004403881100640264) (lf 8657575997) (lf 8657575997)) (node (lf 13429788193594314408036) (lf 8560117987306438590472) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 2885787659) (lf 3375481) (lf 2885787659) (lf 2885787659)) (node (lf 90067113590792198824411146) (lf 94568469331996) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 133605361344659) (lf 990896931314827284) (lf 133605361344659) (lf 133605361344659)) (node (lf 7986798647) (lf 7748479264659274694668) (lf 7986798647) (lf 7986798647))) (node (node (lf 702645114753925252) (lf 981891932693938220) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 855780147877691534) (lf 981879284283686956) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 104576584825608357357895706) (lf 1062972119015325738) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 70926889492573) (lf 9002983966861419020308) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 6107389979) (lf 1135024762163740707) (lf 6107389979) (lf 6107389979)) (node (lf 136901614297241) (lf 16643981390) (lf 136901614297241) (lf 136901614297241)) (node (lf 7315693605) (lf 1004423677678944344) (lf 7315693605) (lf 7315693605)) (node (lf 3187075) (lf 7453331373773036159014) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 3293509) (lf 9002956967253887303740) (lf 2483101701)) (node (lf 303139) (lf 6346382606463792283672) (lf 303139) (lf 303139)) (node (lf 1468229559387742214) (lf 1099000913752653832) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 7449927727) (lf 8707836055084459556872) (lf 7449927727) (lf 7449927727))) (node (node (lf 80999653353768227677749252) (lf 3383707) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8633859947400709554314) (lf 864776897878818844) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 958553) (lf 846766896274964516) (lf 958553) (lf 958553)) (node (lf 70926621024345) (lf 6272631656766815633428) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 14429659287) (lf 981891932828155950) (lf 14429659287) (lf 14429659287)) (node (lf 1369155863667130412) (lf 136351119769646) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 68725987057693) (lf 990896933730746424) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719037) (lf 8117333094534983532580) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 51129237020685) (lf 819738698689216528) (lf 51129237020685) (lf 51129237020685)) (node (lf 103916399648923) (lf 8043618185729653817398) (lf 103916399648923) (lf 103916399648923)) (node (lf 7449927719) (lf 1099005865245966440) (lf 7449927719) (lf 7449927719)) (node (lf 3293453) (lf 8707854085975643488294) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1006706695) (lf 3391835) (lf 7969939306820854759498) (lf 1006706695)) (node (lf 15369281669) (lf 95667712540696) (lf 15369281669) (lf 15369281669)) (node (lf 50033081278475) (lf 1004411577950584844) (lf 50033081278475) (lf 50033081278475)) (node (lf 8255332403) (lf 9002677717688710758412) (lf 8255332403) (lf 8255332403))) (node (node (lf 5301739535) (lf 13086867472) (lf 5301739535) (lf 5301739535)) (node (lf 7315234853) (lf 9297942734051098345516) (lf 7315234853) (lf 7315234853)) (node (lf 135804250415255) (lf 1099000915631702052) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905641238713) (lf 6936741465019331723284) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 48932092846089) (lf 1597552) (lf 48932092846089) (lf 48932092846089)) (node (lf 8929061901273685835922) (lf 963865985285799982) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12986944728738600517664) (lf 1044957721713770556) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 115457138689183988937637950) (lf 7969840206738331500580) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121506840682645) (lf 11543085072) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738221912093) (lf 105560633245760) (lf 35738221912093) (lf 35738221912093)) (node (lf 1621357445551800420) (lf 7748299118475156291592) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3440927) (lf 9002983978956046925866) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1122313) (lf 3178857) (lf 8707854113463434182744) (lf 1122313)) (node (lf 11208532105) (lf 819738702581776408) (lf 11208532105) (lf 11208532105)) (node (lf 1810573) (lf 1004393986301149204) (lf 1810573) (lf 1810573)) (node (lf 8121131109) (lf 8707610877302113878028) (lf 8121131109) (lf 8121131109))) (node (node (lf 10403094675) (lf 981891931351760920) (lf 10403094675) (lf 10403094675)) (node (lf 130303739076749) (lf 819749697698054188) (lf 130303739076749) (lf 130303739076749)) (node (lf 8120967257) (lf 1044957720237375526) (lf 8120967257) (lf 8120967257)) (node (lf 8255332443) (lf 8117414150532183326740) (lf 8255332443) (lf 8255332443))) (node (node (lf 119307280490633) (lf 107214866743354) (lf 119307280490633) (lf 119307280490633)) (node (lf 9076653869361651925142) (lf 105565599039546) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990887) (lf 1044946177043005514) (lf 1990887) (lf 1990887)) (node (lf 9445859000902036996286) (lf 8117540260117842952228) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 188431) (lf 12482723856) (lf 188431) (lf 188431)) (node (lf 1135012671898730668) (lf 138546787516512) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 7181262891) (lf 8560036922513145774088) (lf 7181262891) (lf 7181262891)) (node (lf 3195179) (lf 7969885253729721565240) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 8707908139066776682552) (lf 1597573)) (node (lf 4362346525) (lf 117654187327504) (lf 4362346525) (lf 4362346525)) (node (lf 141300197728417) (lf 909832137216704520) (lf 141300197728417) (lf 141300197728417)) (node (lf 13429788191944845590572) (lf 7453331357280361742344) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9597722763) (lf 3473785) (lf 9597722763) (lf 9597722763)) (node (lf 102816082665643) (lf 95667980976156) (lf 102816082665643) (lf 102816082665643)) (node (lf 1089990970752647314) (lf 1062954525352886292) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130775) (lf 8707709956493916209164) (lf 16712130775) (lf 16712130775))) (node (node (lf 85772108734596) (lf 107213927350316) (lf 85772108734596) (lf 85772108734596)) (node (lf 8781505959233624260750) (lf 1116987273641721900) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9224371956933029675162) (lf 990896933328093234) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68726792364093) (lf 8707908119275567382548) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698127515) (lf 1135026961187029027) (lf 14698127515) (lf 14698127515)) (node (lf 16711622809) (lf 14362214486) (lf 16711622809) (lf 16711622809)) (node (lf 15906709733) (lf 1062972122102333528) (lf 15906709733) (lf 15906709733)) (node (lf 3293443) (lf 8560136018197622521894) (lf 3293443) (lf 3293443)))) (node (node (node (lf 106501) (lf 3162443) (lf 9002983988851651575868) (lf 106501)) (node (lf 1351843) (lf 702645112269930520) (lf 1351843) (lf 1351843)) (node (lf 1777863) (lf 1004392886252634124) (lf 1777863) (lf 1777863)) (node (lf 131407344877742) (lf 8707908112678497615880) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 9887652997285959254020) (lf 107212852977692) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3020251173) (lf 9298140883638609985564) (lf 3020251173) (lf 3020251173)) (node (lf 761877) (lf 1004413778584485924) (lf 761877) (lf 761877)) (node (lf 113643749955258445950812216) (lf 7969732111551181389844) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14429642887) (lf 12483584058) (lf 14429642887) (lf 14429642887)) (node (lf 11289668611578869858322) (lf 819750796135940142) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 14832853149) (lf 1062954527768805432) (lf 14832853149) (lf 14832853149)) (node (lf 139104664395965) (lf 7969795170742057713700) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 85837127537679366701088780) (lf 981868287690473488) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 7010609527555859234970) (lf 9298023804341949300790) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16577798375) (lf 5460866824533992112136) (lf 16577798375) (lf 16577798375)) (node (lf 3227925) (lf 7969822195638356869162) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2617434119) (lf 3375457) (lf 9002983996548232970314) (lf 2617434119)) (node (lf 56628003266567) (lf 783709905562746904) (lf 56628003266567) (lf 56628003266567)) (node (lf 1486246157188947978) (lf 1004421473555382284) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 16443662547) (lf 6936714439023520940044) (lf 16443662547) (lf 16443662547))) (node (node (lf 95667109314694) (lf 13087146000) (lf 95667109314694) (lf 95667109314694)) (node (lf 33538124849165) (lf 11543363628) (lf 33538124849165) (lf 33538124849165)) (node (lf 9076798002144061571270) (lf 860288695038050342) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136904835801273) (lf 9002776801278559600660) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 84628054252196339615170568) (lf 864791194952532022) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 65424767508531) (lf 1116988373153480750) (lf 65424767508531) (lf 65424767508531)) (node (lf 843877) (lf 1099000917242314812) (lf 843877) (lf 843877)) (node (lf 2105567) (lf 9002857874867945439268) (lf 2105567) (lf 2105567))) (node (node (lf 121506572181645) (lf 981879282806915088) (lf 121506572181645) (lf 121506572181645)) (node (lf 11658900734477227884572) (lf 1135012667536048192) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 16712016103) (lf 8707529810309797806088) (lf 16712016103) (lf 16712016103)) (node (lf 3178789) (lf 8707908131370195288106) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1188959098322862084) (lf 3342697) (lf 9003074076237361938520) (lf 1188959098322862084)) (node (lf 15637733513) (lf 864774698855563288) (lf 15637733513) (lf 15637733513)) (node (lf 61028197556295) (lf 860288693830090772) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135043461982863588) (lf 8560054939110678544396) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161207443) (lf 1135014318682636312) (lf 14161207443) (lf 14161207443)) (node (lf 1062944631225090188) (lf 864785691690139692) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16711885015) (lf 1099000915765919782) (lf 16711885015) (lf 16711885015)) (node (lf 16980599003) (lf 8117459186528457113620) (lf 16980599003) (lf 16980599003))) (node (node (lf 119309428007049) (lf 107215269527616) (lf 119309428007049) (lf 119309428007049)) (node (lf 35737953558553) (lf 12483166266) (lf 35737953558553) (lf 35737953558553)) (node (lf 1925315) (lf 1099000918181838922) (lf 1925315) (lf 1925315)) (node (lf 8658067553) (lf 8560280132286187012132) (lf 8658067553) (lf 8658067553))) (node (node (lf 1319055) (lf 786448) (lf 1319055) (lf 1319055)) (node (lf 1564735) (lf 105014501302310) (lf 1564735) (lf 1564735)) (node (lf 15906726059) (lf 8117333079141820743688) (lf 15906726059) (lf 15906726059)) (node (lf 3359023) (lf 7969903268128231079992) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 90117) (lf 3227955) (lf 8117513249515194957880) (lf 90117)) (node (lf 1564827) (lf 963870381587218448) (lf 1564827) (lf 1564827)) (node (lf 1581247) (lf 1004384089891045384) (lf 1581247) (lf 1581247)) (node (lf 15772246187) (lf 8117369107938839773192) (lf 15772246187) (lf 15772246187))) (node (node (lf 10268778631) (lf 3309933) (lf 10268778631) (lf 10268778631)) (node (lf 101166211170440) (lf 963853890657894424) (lf 101166211170440) (lf 101166211170440)) (node (lf 6107619411) (lf 1004411578487455764) (lf 6107619411) (lf 6107619411)) (node (lf 138555110105316) (lf 7748461250260765179916) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 1220629) (lf 107212853608476) (lf 1220629) (lf 1220629)) (node (lf 3154468903) (lf 9150449846254446313516) (lf 3154468903) (lf 3154468903)) (node (lf 1794139) (lf 1004418177033715754) (lf 1794139) (lf 1794139)) (node (lf 16846250171) (lf 8117513229723985657876) (lf 16846250171) (lf 16846250171))) (node (node (lf 7969822190145161576584) (lf 13087146062) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1405189058732695606) (lf 119859653066816) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1876069) (lf 1044957723190165586) (lf 1876069) (lf 1876069)) (node (lf 8657969249) (lf 9003074047650059616292) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1204363) (lf 3506497) (lf 9002902924058358759484) (lf 1204363)) (node (lf 4362346513) (lf 1135026961187029008) (lf 4362346513) (lf 4362346513)) (node (lf 1153027620231119008) (lf 1044940126038065160) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15906676909) (lf 8707709954294892953608) (lf 15906676909) (lf 15906676909))) (node (node (lf 13624270987) (lf 3375485) (lf 13624270987) (lf 13624270987)) (node (lf 129204227498123) (lf 119857237147676) (lf 129204227498123) (lf 129204227498123)) (node (lf 761939) (lf 1004393987374891044) (lf 761939) (lf 761939)) (node (lf 16577781943) (lf 8560262104693537964044) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838675991) (lf 11678277678) (lf 5838675991) (lf 5838675991)) (node (lf 7583834159) (lf 100067235512366) (lf 7583834159) (lf 7583834159)) (node (lf 68725987057755) (lf 1098983324385181746) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792886373586534460) (lf 8117315080136474017828) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14698373275) (lf 138551552344160) (lf 14698373275) (lf 14698373275)) (node (lf 32439015923739) (lf 138553095848026) (lf 32439015923739) (lf 32439015923739)) (node (lf 16443547813) (lf 1044957723861254236) (lf 16443547813) (lf 16443547813)) (node (lf 3227913) (lf 7969939287029645459494) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10000343173) (lf 3490127) (lf 9003056046445689634876) (lf 10000343173)) (node (lf 1315075282931302404) (lf 774702704026288152) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1908953) (lf 860285394758287372) (lf 1908953) (lf 1908953)) (node (lf 8657969261) (lf 6789068428839538032652) (lf 8657969261) (lf 8657969261))) (node (node (lf 95118293049477) (lf 107213926793232) (lf 95118293049477) (lf 95118293049477)) (node (lf 24741897609229) (lf 95669054717996) (lf 24741897609229) (lf 24741897609229)) (node (lf 48934106587207) (lf 990896932388569124) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775554777) (lf 6789149498030877360148) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 48929945346057) (lf 14362894422) (lf 48929945346057) (lf 48929945346057)) (node (lf 133603213631667) (lf 837765195719196718) (lf 133603213631667) (lf 133603213631667)) (node (lf 794719) (lf 1004413780195098684) (lf 794719) (lf 794719)) (node (lf 9445872513899808129212) (lf 7969822192339821985828) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 86322065875085) (lf 783712100156669968) (lf 86322065875085) (lf 86322065875085)) (node (lf 1548349) (lf 105560633098304) (lf 1548349) (lf 1548349)) (node (lf 16577781927) (lf 7969624018563054534664) (lf 16577781927) (lf 16577781927)) (node (lf 3490073) (lf 8117414162626811232298) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 8707836095766389784658) (lf 13355786375)) (node (lf 12282355879) (lf 10201186328) (lf 12282355879) (lf 12282355879)) (node (lf 1810635) (lf 1062954524816015372) (lf 1810635) (lf 1810635)) (node (lf 16846315699) (lf 8707601870102859120652) (lf 16846315699) (lf 16846315699))) (node (node (lf 10035172900632860393480) (lf 13087473688) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 95119232770189) (lf 136350985551916) (lf 95119232770189) (lf 95119232770189)) (node (lf 1777753) (lf 1004413778718703654) (lf 1777753) (lf 1777753)) (node (lf 9445854497302006923448) (lf 7969822183543728963604) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 119307280507029) (lf 107214598307894) (lf 119307280507029) (lf 119307280507029)) (node (lf 101717107957927) (lf 12214452278) (lf 101717107957927) (lf 101717107957927)) (node (lf 13060808272824844976162) (lf 1062958376529264710) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 2056383) (lf 7969903257133114802212) (lf 2056383) (lf 2056383))) (node (node (lf 8117414157133615939732) (lf 864786790262095888) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 139100906021037) (lf 1135024762163822678) (lf 139100906021037) (lf 139100906021037)) (node (lf 2040041) (lf 7969732104954111623176) (lf 2040041) (lf 2040041)) (node (lf 3326245) (lf 7305757431078695960632) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 286727) (lf 3506487) (lf 8117540271112959230008) (lf 286727)) (node (lf 1826967) (lf 102261024309264) (lf 1826967) (lf 1826967)) (node (lf 1581121) (lf 1004393985495842824) (lf 1581121) (lf 1581121)) (node (lf 68726792478765) (lf 7748461248061741924360) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1122437) (lf 3482023) (lf 1122437) (lf 1122437)) (node (lf 127555698213000) (lf 1116976278525444120) (lf 127555698213000) (lf 127555698213000)) (node (lf 133605361377491) (lf 1004418175557320724) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147479) (lf 8707691942095406694412) (lf 8121147479) (lf 8121147479))) (node (node (lf 86321931657363) (lf 11544059948) (lf 86321931657363) (lf 86321931657363)) (node (lf 131403384971431) (lf 963864885774172204) (lf 131403384971431) (lf 131403384971431)) (node (lf 67626072629275) (lf 1044940128319766570) (lf 67626072629275) (lf 67626072629275)) (node (lf 68727732084845) (lf 8117540251321749930004) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3959660571) (lf 117655261069347) (lf 3959660571) (lf 3959660571)) (node (lf 136902151184567) (lf 138551351017536) (lf 136902151184567) (lf 136902151184567)) (node (lf 7047258149) (lf 1098993770618060882) (lf 7047258149) (lf 7047258149)) (node (lf 17249018049) (lf 7969822193439333613606) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1089541) (lf 3195205) (lf 7969939299124273365052) (lf 1089541)) (node (lf 12953329821) (lf 136347495825424) (lf 12953329821) (lf 12953329821)) (node (lf 21744091140) (lf 1062924286098661384) (lf 21744091140) (lf 21744091140)) (node (lf 7584211023) (lf 7969939270536971042824) (lf 7584211023) (lf 7584211023))) (node (node (lf 7453250302387237781643) (lf 3506557) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 129205167022219) (lf 138548935098396) (lf 129205167022219) (lf 129205167022219)) (node (lf 7852417045) (lf 1004403882979688484) (lf 7852417045) (lf 7852417045)) (node (lf 66528306077785) (lf 8707908114877520871436) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10268893331) (lf 878307492130979886) (lf 10268893331) (lf 10268893331)) (node (lf 7583670289) (lf 119858445107246) (lf 7583670289) (lf 7583670289)) (node (lf 68725718605853) (lf 1004418177973239864) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067180221) (lf 6936741473815424745508) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 51129237069837) (lf 774702701744422928) (lf 51129237069837) (lf 51129237069837)) (node (lf 94905178124558541550665754) (lf 16643981424) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7986815079) (lf 1099000919389798492) (lf 7986815079) (lf 7986815079)) (node (lf 3195149) (lf 8560262118987189125158) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074183301) (lf 3408215) (lf 8707836089169320017990) (lf 11074183301)) (node (lf 10773348923200854310916) (lf 774702706307989528) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 127557845958792) (lf 860290892316508172) (lf 127557845958792) (lf 127557845958792)) (node (lf 7852679251) (lf 8117234002149041668108) (lf 7852679251) (lf 7852679251))) (node (node (lf 774704907278172292) (lf 107214597963792) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 59926403964941) (lf 783720899605282860) (lf 59926403964941) (lf 59926403964941)) (node (lf 103367511432038939215151126) (lf 1062954526426628132) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956283609) (lf 8707610881700160389140) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 48929945329673) (lf 1597536) (lf 48929945329673) (lf 48929945329673)) (node (lf 1089973376620322978) (lf 864786793483468846) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1827035) (lf 990896933999181884) (lf 1827035) (lf 1827035)) (node (lf 1056887) (lf 9002839860469435924516) (lf 1056887) (lf 1056887))) (node (node (lf 121508719730843) (lf 85769423388688) (lf 121508719730843) (lf 121508719730843)) (node (lf 33539064438813) (lf 981890278326222912) (lf 33539064438813) (lf 33539064438813)) (node (lf 66528037642343) (lf 6051198663690790535176) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490077) (lf 7969885246033140170794) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355901063) (lf 3228003) (lf 8707908153360427843666) (lf 13355901063)) (node (lf 15503646887) (lf 10201464856) (lf 15503646887) (lf 15503646887)) (node (lf 14832722061) (lf 860277698713649172) (lf 14832722061) (lf 14832722061)) (node (lf 68727597867123) (lf 6936723446222775697420) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3422773267) (lf 107212584894488) (lf 3422773267) (lf 3422773267)) (node (lf 130303739125901) (lf 7896026213243641315372) (lf 130303739125901) (lf 130303739125901)) (node (lf 66526963769431) (lf 990896932522786854) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389615723) (lf 9002839851673342902292) (lf 8389615723) (lf 8389615723))) (node (node (lf 101715631349909) (lf 107214866595898) (lf 101715631349909) (lf 101715631349909)) (node (lf 135801968418983) (lf 12214730806) (lf 135801968418983) (lf 135801968418983)) (node (lf 1876163) (lf 972888583004946506) (lf 1876163) (lf 1876163)) (node (lf 1958111) (lf 7969939285930133831716) (lf 1958111) (lf 1958111))) (node (node (lf 270363) (lf 1116988373152940048) (lf 270363) (lf 270363)) (node (lf 139101174472861) (lf 1135026961187078234) (lf 139101174472861) (lf 139101174472861)) (node (lf 7315742795) (lf 9002749773083725561864) (lf 7315742795) (lf 7315742795)) (node (lf 3309863) (lf 8560136028093227171896) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138821) (lf 3277113) (lf 8560280143281303289912) (lf 1138821)) (node (lf 1318945) (lf 1116998268757737488) (lf 1318945) (lf 1318945)) (node (lf 96718788228421268288241696) (lf 860290892048072712) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 110016824881924623630630956) (lf 8707691939896383438856) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5033271307) (lf 3408249) (lf 5033271307) (lf 5033271307)) (node (lf 90068884532267570048622626) (lf 774704905331245084) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1089990970954113218) (lf 1004423673115541524) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7986667575) (lf 7969840193544191967244) (lf 7986667575) (lf 7986667575))) (node (node (lf 85772108734610) (lf 94568939520044) (lf 85772108734610) (lf 85772108734610)) (node (lf 1071961176664260774) (lf 9150566939844758159404) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510733439179) (lf 1098983323848310826) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366109) (lf 8560280123490093989908) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537361555) (lf 1135024766928781398) (lf 10537361555) (lf 10537361555)) (node (lf 12953526425) (lf 16912449614) (lf 12953526425) (lf 12953526425)) (node (lf 958565) (lf 1044953873624399960) (lf 958565) (lf 958565)) (node (lf 3219847) (lf 7748479278952925855782) (lf 3219847) (lf 3219847)))) (node (node (node (lf 73733) (lf 3342661) (lf 8117540273311982485564) (lf 73733)) (node (lf 319523) (lf 85772107743256) (lf 319523) (lf 319523)) (node (lf 15503909063) (lf 860268902083624972) (lf 15503909063) (lf 15503909063)) (node (lf 7449731119) (lf 9002983960264349253640) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887580933094851559428) (lf 3473791) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8633913990596238000266) (lf 9150449837458353291292) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 729109) (lf 891817740586237988) (lf 729109) (lf 729109)) (node (lf 66527500640313) (lf 6789140490831622602772) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12282159251) (lf 107214061436974) (lf 12282159251) (lf 12282159251)) (node (lf 1369155863667130384) (lf 138550143057966) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 8389369885) (lf 1004423675531460664) (lf 8389369885) (lf 8389369885)) (node (lf 141304224653501) (lf 8560054952304818077732) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 51131384569877) (lf 837753097467133968) (lf 51131384569877) (lf 51131384569877)) (node (lf 103916399583387) (lf 7896071254737473241142) (lf 103916399583387) (lf 103916399583387)) (node (lf 7986798631) (lf 1099005867393450088) (lf 7986798631) (lf 7986798631)) (node (lf 3326221) (lf 9003001991155533185062) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2617319431) (lf 3490139) (lf 9002956974950468698186) (lf 2617319431)) (node (lf 1026915284114751620) (lf 6715398552731947221016) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1486246157188972619) (lf 1004413776973873164) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 7718199347) (lf 6125057699778824273932) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301985295) (lf 117660831105040) (lf 5301985295) (lf 5301985295)) (node (lf 4094009357) (lf 100067101294636) (lf 4094009357) (lf 4094009357)) (node (lf 135804116164807) (lf 860280998456541222) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641107641) (lf 7969759133148945661972) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 84626873552489231146975240) (lf 16912449571) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1499191) (lf 981880383795314734) (lf 1499191) (lf 1499191)) (node (lf 106390194929471084095537184) (lf 1062954528037240892) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105595) (lf 8117414159328276348964) (lf 2105595) (lf 2105595))) (node (node (lf 103914654638221) (lf 819749693805658128) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723839311917) (lf 1116998268757999680) (lf 68723839311917) (lf 68723839311917)) (node (lf 1621361843598311524) (lf 7969660047360073564168) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3473695) (lf 8560280135584721895466) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13745036271623) (lf 3211625) (lf 9003002018643323879512) (lf 13745036271623)) (node (lf 15637733541) (lf 837753101091291160) (lf 15637733541) (lf 15637733541)) (node (lf 1941645) (lf 860280997248581652) (lf 1941645) (lf 1941645)) (node (lf 13724936103172250681444) (lf 9002758782482003574796) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12013707411) (lf 107212585041944) (lf 12013707411) (lf 12013707411)) (node (lf 130304812884109) (lf 9150404810258172526636) (lf 130304812884109) (lf 130304812884109)) (node (lf 6510288921) (lf 1062954526560845862) (lf 6510288921) (lf 6510288921)) (node (lf 8255135803) (lf 8560136008302017871892) (lf 8255135803) (lf 8255135803))) (node (node (lf 119309428007061) (lf 107214866874426) (lf 119309428007061) (lf 119309428007061)) (node (lf 9076653869361651826838) (lf 117660227125306) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892547) (lf 1044957722653294666) (lf 1892547) (lf 1892547)) (node (lf 2105473) (lf 8560262117887677497380) (lf 2105473) (lf 2105473))) (node (node (lf 86441664369572614215221262) (lf 12885426192) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1135012671898730652) (lf 1135043453861691488) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16040960235) (lf 8707610875103090622472) (lf 16040960235) (lf 16040960235)) (node (lf 3244331) (lf 8560181064089500958776) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138823) (lf 3277117) (lf 9003056044246666379320) (lf 1138823)) (node (lf 6509830173) (lf 117655261069328) (lf 6509830173) (lf 6509830173)) (node (lf 869299194305118368) (lf 1004413776705437704) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13429788193594314358828) (lf 7748479262460251439112) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 10403029131) (lf 3506553) (lf 10403029131) (lf 10403029131)) (node (lf 96218878664843) (lf 100066027552796) (lf 96218878664843) (lf 96218878664843)) (node (lf 8929206034056095482002) (lf 1062972117538930708) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130743) (lf 9002857861673805905932) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237015) (lf 1116987276527599660) (lf 1237015) (lf 1237015)) (node (lf 4362461229) (lf 1135001672419639340) (lf 4362461229) (lf 4362461229)) (node (lf 9224371956933029609626) (lf 1004423675128807474) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658419804) (lf 9003056024455457079316) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12550627475) (lf 1135026965952036954) (lf 12550627475) (lf 12550627475)) (node (lf 1116998273120780440) (lf 138552827412566) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16443580645) (lf 1098997064119550015) (lf 16443580645) (lf 16443580645)) (node (lf 3318163) (lf 8707709970787567370278) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 3244363) (lf 8560280145480326545468) (lf 2483200005)) (node (lf 1368227) (lf 6420241640352802766872) (lf 1368227) (lf 1368227)) (node (lf 1908935) (lf 860278797688422412) (lf 1908935) (lf 1908935)) (node (lf 62129856946281) (lf 9003056017858387312648) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9887652997286160605188) (lf 1597475) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 4094009387) (lf 85769423945756) (lf 4094009387) (lf 4094009387)) (node (lf 7852498965) (lf 945860936114782244) (lf 7852498965) (lf 7852498965)) (node (lf 113643491687329514818043960) (lf 8117306064141126238228) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14429905047) (lf 13087752250) (lf 14429905047) (lf 14429905047)) (node (lf 11289920815357227327522) (lf 819750797209681966) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 139103053766813) (lf 1062972119954849848) (lf 139103053766813) (lf 139103053766813)) (node (lf 139104127525053) (lf 8560090981101837107236) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 85837127663781805736280084) (lf 83569326358544) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9224227824150620029098) (lf 963870383332311094) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15638257831) (lf 6051162634893771505672) (lf 15638257831) (lf 15638257831)) (node (lf 3277077) (lf 8560118005998136262698) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4765048839) (lf 3408225) (lf 8560280153176907939914) (lf 4765048839)) (node (lf 56628540137479) (lf 9150368770466037219352) (lf 56628540137479) (lf 56628540137479)) (node (lf 15772377291) (lf 990896930777956364) (lf 15772377291) (lf 15772377291)) (node (lf 16443662515) (lf 7305649320498383061004) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140973581) (lf 136352529055760) (lf 1140973581) (lf 1140973581)) (node (lf 59927477723173) (lf 117659287601196) (lf 59927477723173) (lf 59927477723173)) (node (lf 8191327264458147414166) (lf 860290894061338662) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445854497302812360920) (lf 6936804515414115024916) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 84628054252200188107210760) (lf 107214598160438) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 65424767508503) (lf 1135002771931398190) (lf 65424767508503) (lf 65424767508503)) (node (lf 876645) (lf 909835989198389318) (lf 876645) (lf 876645)) (node (lf 2105535) (lf 7969885242734605287460) (lf 2105535) (lf 2105535))) (node (node (lf 121508719730837) (lf 94564442800144) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115557187757) (lf 9298276011418640646208) (lf 106115557187757) (lf 106115557187757)) (node (lf 1908967) (lf 9002677715489687502856) (lf 1908967) (lf 1908967)) (node (lf 3195173) (lf 9003074050948594499626) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1188963496369373188) (lf 3178861) (lf 9003056064037875679324) (lf 1188963496369373188)) (node (lf 12416491657) (lf 9150449835259330035736) (lf 12416491657) (lf 12416491657)) (node (lf 43435743043599) (lf 1004403881905946644) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135043461982863588) (lf 8707628891700623392780) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12013756563) (lf 13087506460) (lf 12013756563) (lf 12013756563)) (node (lf 1062952877763674252) (lf 7896071249239915102252) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14564384921) (lf 860290894329774122) (lf 14564384921) (lf 14564384921)) (node (lf 16980598971) (lf 8707754996888236507156) (lf 16980598971) (lf 16980598971))) (node (node (lf 6789122479188201341064) (lf 1116998271643877440) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 66524816023607) (lf 136351925076026) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925283) (lf 972892981051457618) (lf 1925283) (lf 1925283)) (node (lf 8658067521) (lf 8707854084876131860516) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564833) (lf 917520) (lf 1564833) (lf 1564833)) (node (lf 532543) (lf 118760074371160) (lf 532543) (lf 532543)) (node (lf 16040943819) (lf 8707628889501600137224) (lf 16040943819) (lf 16040943819)) (node (lf 3211569) (lf 8117477220718175928376) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 155653) (lf 3326259) (lf 8560235107285029503032) (lf 155653)) (node (lf 1826971) (lf 100063074762768) (lf 1826971) (lf 1826971)) (node (lf 1564859) (lf 860277697908342792) (lf 1564859) (lf 1564859)) (node (lf 9224444023324234301610) (lf 6936804508817045258248) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1122439) (lf 3342701) (lf 1122439) (lf 1122439)) (node (lf 127555698213028) (lf 9150548914451132366872) (lf 127555698213028) (lf 127555698213028)) (node (lf 7718232147) (lf 909832138022010900) (lf 7718232147) (lf 7718232147)) (node (lf 2023543) (lf 7969822179145682452492) (lf 2023543) (lf 2023543))) (node (node (lf 15944596496403) (lf 1135014318951071772) (lf 15944596496403) (lf 15944596496403)) (node (lf 3154468879) (lf 9298023798844391161900) (lf 3154468879) (lf 3154468879)) (node (lf 51133398278219) (lf 972882534281707562) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846119099) (lf 8560235087493820203028) (lf 16846119099) (lf 16846119099))) (node (node (lf 7969822190145161560200) (lf 138551552344142) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1405189058732695576) (lf 12885688384) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 7315726437) (lf 1062964973599031378) (lf 7315726437) (lf 7315726437)) (node (lf 8657838145) (lf 6936741474914936373286) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1597579) (lf 3522881) (lf 7969903270327254335548) (lf 1597579)) (node (lf 6509830161) (lf 7516979216) (lf 6509830161) (lf 6509830161)) (node (lf 1630403) (lf 1044957718224109576) (lf 1630403) (lf 1630403)) (node (lf 16980484269) (lf 9002857859474782650376) (lf 16980484269) (lf 16980484269))) (node (node (lf 11476885643) (lf 3391869) (lf 11476885643) (lf 11476885643)) (node (lf 102816082649227) (lf 10469769244) (lf 102816082649227) (lf 102816082649227)) (node (lf 7852499027) (lf 860280998322323492) (lf 7852499027) (lf 7852499027)) (node (lf 16577650871) (lf 8707836057283482812428) (lf 16577650871) (lf 16577650871))) (node (node (lf 3691175943) (lf 13087653934) (lf 3691175943) (lf 3691175943)) (node (lf 7583686673) (lf 102266258800686) (lf 7583686673) (lf 7583686673)) (node (lf 53332555816989) (lf 891817741928415288) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067245805) (lf 8560036937906308562980) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1286173) (lf 136352529055856) (lf 1286173) (lf 1286173)) (node (lf 67623924949019) (lf 917600) (lf 67623924949019) (lf 67623924949019)) (node (lf 1099008067021611172) (lf 1062970471157170268) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3293449) (lf 8707809049979369701414) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074084997) (lf 3539279) (lf 9003074060844199149628) (lf 11074084997)) (node (lf 1315106069726666786) (lf 7895981166252251250712) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 1777801) (lf 1004400582834143244) (lf 1777801) (lf 1777801)) (node (lf 8657969257) (lf 6936642381429482881036) (lf 8657969257) (lf 8657969257))) (node (node (lf 10537246853) (lf 107214061027344) (lf 10537246853) (lf 10537246853)) (node (lf 59926403964965) (lf 6715398563727063498796) (lf 59926403964965) (lf 59926403964965)) (node (lf 65426781003847) (lf 1004423674189283364) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775554745) (lf 6936723450620822208532) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 18143619751945) (lf 14630469667) (lf 18143619751945) (lf 18143619751945)) (node (lf 133602945163411) (lf 9297996778346138517550) (lf 133602945163411) (lf 133602945163411)) (node (lf 778331) (lf 945860937725395004) (lf 778331) (lf 778331)) (node (lf 9335178535360133824700) (lf 8117396144929766834212) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 103914386186389) (lf 10469212176) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738222026797) (lf 963875879816708160) (lf 35738222026797) (lf 35738222026797)) (node (lf 15503777959) (lf 8117197971152999383048) (lf 15503777959) (lf 15503777959)) (node (lf 3375389) (lf 8560136020396645777450) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208351879) (lf 3539297) (lf 9002984000946279481426) (lf 11208351879)) (node (lf 11745419399) (lf 117657945423896) (lf 11745419399) (lf 11745419399)) (node (lf 1941707) (lf 1062972117002059788) (lf 1941707) (lf 1941707)) (node (lf 16309182643) (lf 9002749775282748817420) (lf 16309182643) (lf 16309182643))) (node (node (lf 1204243) (lf 878301993096364056) (lf 1204243) (lf 1204243)) (node (lf 130303739125925) (lf 138550008840236) (lf 130303739125925) (lf 130303739125925)) (node (lf 6510288983) (lf 1004418176765280294) (lf 6510288983) (lf 6510288983)) (node (lf 9445854496202495295672) (lf 8117396136133673811988) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 101715094462601) (lf 107214598438966) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107957911) (lf 117659958689846) (lf 101717107957911) (lf 101717107957911)) (node (lf 1892581) (lf 1062972120894373958) (lf 1892581) (lf 1892581)) (node (lf 2023663) (lf 8117477209723059650596) (lf 2023663) (lf 2023663))) (node (node (lf 8117414157133615939724) (lf 963865983540641808) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 139100906021021) (lf 1117010363386036310) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925227) (lf 8117306057544056471560) (lf 1925227) (lf 1925227)) (node (lf 3162407) (lf 7453331383668640809016) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 155659) (lf 3522871) (lf 8560262128882793775160) (lf 155659)) (node (lf 1564815) (lf 963875879145439248) (lf 1564815) (lf 1564815)) (node (lf 4362575929) (lf 860280996443275272) (lf 4362575929) (lf 4362575929)) (node (lf 68727060930661) (lf 7969822176946659196936) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1253513) (lf 3277173) (lf 1253513) (lf 1253513)) (node (lf 127555698196616) (lf 1116976278525575192) (lf 127555698196616) (lf 127555698196616)) (node (lf 120410953375891) (lf 972882532805312532) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147447) (lf 9002839847275296391180) (lf 8121147447) (lf 8121147447))) (node (node (lf 86321931657349) (lf 13087637548) (lf 86321931657349) (lf 86321931657349)) (node (lf 131403384971407) (lf 9150548925446248644652) (lf 131403384971407) (lf 131403384971407)) (node (lf 104575551798932480008470554) (lf 1044957720505810986) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68727732019293) (lf 8560262109091584475156) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 6107144219) (lf 117660831318102) (lf 6107144219) (lf 6107144219)) (node (lf 12416639129) (lf 786510) (lf 12416639129) (lf 12416639129)) (node (lf 7852630117) (lf 1099000918718709842) (lf 7852630117) (lf 7852630117)) (node (lf 141304157634752) (lf 8560118003799113007142) (lf 141304157634752) (lf 141304157634752)))) (node (node (node (lf 872488965) (lf 3227973) (lf 8560235109484052758588) (lf 872488965)) (node (lf 12953329817) (lf 138546787516432) (lf 12953329817) (lf 12953329817)) (node (lf 1630279) (lf 1062972116733624328) (lf 1630279) (lf 1630279)) (node (lf 7584210991) (lf 8117513223126915891208) (lf 7584210991) (lf 7584210991))) (node (node (lf 1155085) (lf 3539325) (lf 1155085) (lf 1155085)) (node (lf 6862972516324592599178) (lf 8043645193033766928412) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 761945) (lf 846766894127480868) (lf 761945) (lf 761945)) (node (lf 66528306077753) (lf 9003056020057410568204) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10268893319) (lf 107214061289518) (lf 10268893319) (lf 10268893319)) (node (lf 7583834129) (lf 11677728814) (lf 7583834129) (lf 7583834129)) (node (lf 8389402717) (lf 972882535221231672) (lf 8389402717) (lf 8389402717)) (node (lf 141304224719085) (lf 7453250307880231714852) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 33537319477261) (lf 783709901133381648) (lf 33537319477261) (lf 33537319477261)) (node (lf 94905178124558541550600218) (lf 16912449648) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047274567) (lf 1062977068226936936) (lf 7047274567) (lf 7047274567)) (node (lf 3244301) (lf 8707836071577133973542) (lf 3244301) (lf 3244301)))) (node (node (node (lf 738671712145571973) (lf 3424599) (lf 9002983994349209714758) (lf 738671712145571973)) (node (lf 11611185285) (lf 9150359763266782461976) (lf 11611185285) (lf 11611185285)) (node (lf 1663051) (lf 1004406080392364044) (lf 1663051) (lf 1663051)) (node (lf 7852679219) (lf 8559955859918876213260) (lf 7852679219) (lf 7852679219))) (node (node (lf 1171471) (lf 105564055535632) (lf 1171471) (lf 1171471)) (node (lf 4094009381) (lf 783720900679024684) (lf 4094009381) (lf 4094009381)) (node (lf 119311441748167) (lf 1062972118612672548) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303956283577) (lf 9002758786880050085908) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 48932092846101) (lf 917539) (lf 48932092846101) (lf 48932092846101)) (node (lf 1089971177395601554) (lf 9150449847353957941294) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1827031) (lf 1004423675799896124) (lf 1827031) (lf 1827031)) (node (lf 1007735) (lf 7305757420083579682852) (lf 1007735) (lf 1007735))) (node (node (lf 88521223348365) (lf 1116978477548142608) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570860077) (lf 981890279399964736) (lf 68723570860077) (lf 68723570860077)) (node (lf 66528037642341) (lf 6789068426640514777096) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522845) (lf 8707809052178392956970) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13356032135) (lf 3309923) (lf 9003056058540317540434) (lf 13356032135)) (node (lf 8486322024707295297670) (lf 136349643374616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15906463885) (lf 1004392886789505044) (lf 15906463885) (lf 15906463885)) (node (lf 8121131123) (lf 7969741114352389636108) (lf 8121131123) (lf 8121131123))) (node (node (lf 5570453523) (lf 963859940656201752) (lf 5570453523) (lf 5570453523)) (node (lf 103915460010125) (lf 8043600165833586163756) (lf 103915460010125) (lf 103915460010125)) (node (lf 53332287348761) (lf 1004423674323501094) (lf 53332287348761) (lf 53332287348761)) (node (lf 8389615707) (lf 7305757411287486660628) (lf 8389615707) (lf 8389615707))) (node (node (lf 119307817394325) (lf 963877535123947578) (lf 119307817394325) (lf 119307817394325)) (node (lf 7010591510958326464662) (lf 136351656640566) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1876131) (lf 1004421477716131914) (lf 1876131) (lf 1876131)) (node (lf 1958079) (lf 8117513238520078680100) (lf 1958079) (lf 1958079))) (node (node (lf 270359) (lf 1135002771930857488) (lf 270359) (lf 270359)) (node (lf 139100905906333) (lf 1135026961187209306) (lf 139100905906333) (lf 139100905906333)) (node (lf 7315742763) (lf 6789149491433807593480) (lf 7315742763) (lf 7315742763)) (node (lf 3326247) (lf 8707709980683172020280) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 8707854095871248138296) (lf 1204357)) (node (lf 2214830105) (lf 1135012667535654928) (lf 2214830105) (lf 2214830105)) (node (lf 106115557171361) (lf 891817738707189768) (lf 106115557171361) (lf 106115557171361)) (node (lf 13429734148749317144620) (lf 9002839845076273135624) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5033385995) (lf 3424633) (lf 5033385995) (lf 5033385995)) (node (lf 90068884478223274941366282) (lf 9150359765465805717532) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 981902380672499858) (lf 1044940126843371540) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130803) (lf 8117414146134136815628) (lf 16712130803) (lf 16712130803))) (node (node (lf 83572884127876) (lf 107213927219244) (lf 83572884127876) (lf 83572884127876)) (node (lf 1071961176664260750) (lf 9298140892434703007788) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9224371956933029675210) (lf 972882534818578482) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329366077) (lf 8707854076080038838292) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537361547) (lf 119859854442586) (lf 10537361547) (lf 10537361547)) (node (lf 16711688377) (lf 119861129461846) (lf 16711688377) (lf 16711688377)) (node (lf 7852564517) (lf 1044957723592818776) (lf 7852564517) (lf 7852564517)) (node (lf 3227907) (lf 7969840207837843128358) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409392645) (lf 3162439) (lf 8560262131081817030716) (lf 1409392645)) (node (lf 352291) (lf 7084252369413516525592) (lf 352291) (lf 352291)) (node (lf 14430036103) (lf 1004384090159480844) (lf 14430036103) (lf 14430036103)) (node (lf 16040943791) (lf 8707854069482969071624) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887652990688889487364) (lf 3506559) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8633913991695749628042) (lf 981870487116922908) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7852466197) (lf 1004411579561197604) (lf 7852466197) (lf 7852466197)) (node (lf 113643749955258445950943320) (lf 6936714443421567451156) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14429642899) (lf 107214061568046) (lf 14429642899) (lf 14429642899)) (node (lf 1466419) (lf 6863008546213539004462) (lf 1466419) (lf 1466419)) (node (lf 12839492374438441861148) (lf 1044940129259290680) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139104664527069) (lf 8707628904894762926116) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 51131384569869) (lf 864774695634010128) (lf 51131384569869) (lf 51131384569869)) (node (lf 138001394393259) (lf 8043645207327418089526) (lf 138001394393259) (lf 138001394393259)) (node (lf 6912794663) (lf 1099008064269221996) (lf 6912794663) (lf 6912794663)) (node (lf 3457297) (lf 9003074048749571244070) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4764803079) (lf 3277149) (lf 8560262138778398425162) (lf 4764803079)) (node (lf 1368103) (lf 7084333434206809341976) (lf 1368103) (lf 1368103)) (node (lf 1486237360290619402) (lf 1004418175020449804) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16577896691) (lf 6272631652368769122316) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222795) (lf 119859854393360) (lf 11745222795) (lf 11745222795)) (node (lf 7315365933) (lf 102266124582956) (lf 7315365933) (lf 7315365933)) (node (lf 118211661586583) (lf 860285396503117862) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956185305) (lf 8560054943508725055508) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 84628054144109948558278664) (lf 16913031292) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 31339772796967) (lf 9298140893534214635566) (lf 31339772796967) (lf 31339772796967)) (node (lf 12987084341976450695200) (lf 1062972120223285308) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105591) (lf 8560136017098110894116) (lf 2105591) (lf 2105591))) (node (node (lf 121508719763613) (lf 864785690750451728) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723839311901) (lf 1135012667535917120) (lf 68723839311901) (lf 68723839311901)) (node (lf 1621361844068098148) (lf 8117233999950018412552) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3490079) (lf 8707854088174666743850) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13745036271621) (lf 3228009) (lf 8707908156658962727000) (lf 13745036271621)) (node (lf 12416508041) (lf 7896071238244798824472) (lf 12416508041) (lf 12416508041)) (node (lf 15906611341) (lf 1004396185324437524) (lf 15906611341) (lf 15906611341)) (node (lf 139104933028083) (lf 6789167508031340363788) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161191059) (lf 107212585173016) (lf 14161191059) (lf 14161191059)) (node (lf 846771849111306380) (lf 9297978762848117375020) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8120901657) (lf 1062972118746890278) (lf 8120901657) (lf 8120901657)) (node (lf 16980599027) (lf 8707709960891962720276) (lf 16980599027) (lf 16980599027))) (node (node (lf 119307817394313) (lf 963875884313002048) (lf 119307817394313) (lf 119307817394313)) (node (lf 9076653868811560468630) (lf 119859250413626) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892515) (lf 1062972121162809418) (lf 1892515) (lf 1892515)) (node (lf 8658067577) (lf 8707836070477622345764) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319067) (lf 14362001424) (lf 1319067) (lf 1319067)) (node (lf 1135011022429847708) (lf 1135043453861691504) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16846266603) (lf 6789167505832317108232) (lf 16846266603) (lf 16846266603)) (node (lf 3309867) (lf 9002902921859335503928) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 9003074058645175894072) (lf 1204359)) (node (lf 2214797329) (lf 1117010363385823248) (lf 2214797329) (lf 2214797329)) (node (lf 1153027620231151800) (lf 1004418174752014344) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16980484331) (lf 7969840191345168711688) (lf 16980484331) (lf 16980484331))) (node (node (lf 11476770955) (lf 3539321) (lf 11476770955) (lf 11476770955)) (node (lf 129204361732267) (lf 102265050841116) (lf 129204361732267) (lf 129204361732267)) (node (lf 729171) (lf 1098983322371915796) (lf 729171) (lf 729171)) (node (lf 16577880279) (lf 9002902897670079692812) (lf 16577880279) (lf 16577880279))) (node (node (lf 1677910035) (lf 1116999921515298860) (lf 1677910035) (lf 1677910035)) (node (lf 3154485265) (lf 1116987273641852972) (lf 3154485265) (lf 3154485265)) (node (lf 9224371956382669815962) (lf 1044940128856637490) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658288700) (lf 9003074038853966594068) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698111123) (lf 13087146080) (lf 14698111123) (lf 14698111123)) (node (lf 1531963) (lf 14630518874) (lf 1531963) (lf 1531963)) (node (lf 15638241445) (lf 1098997069152944216) (lf 15638241445) (lf 15638241445)) (node (lf 3350935) (lf 9002857875967457067046) (lf 3350935) (lf 3350935)))) (node (node (node (lf 172037) (lf 3293515) (lf 8707854098070271393852) (lf 172037)) (node (lf 1400995) (lf 94568200896536) (lf 1400995) (lf 1400995)) (node (lf 1630345) (lf 1004393985764278284) (lf 1630345) (lf 1630345)) (node (lf 7584211053) (lf 9003074032256896827400) (lf 7584211053) (lf 7584211053))) (node (node (lf 95118293049483) (lf 107214866432035) (lf 95118293049483) (lf 95118293049483)) (node (lf 3020251149) (lf 1134992876326617116) (lf 3020251149) (lf 3020251149)) (node (lf 958485) (lf 1004418176631062564) (lf 958485) (lf 958485)) (node (lf 113643749955258445145505848) (lf 8560027921910960783380) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 7896026202252887867526) (lf 12885426211) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11289920813158002606098) (lf 9297978763947629002798) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16980353181) (lf 1098983324787834936) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513900345131228) (lf 6936804524210208047140) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 85837127663781805736280076) (lf 83570400100368) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9224227824150620029082) (lf 8043645209526441345082) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16040911047) (lf 6272523563778688778248) (lf 16040911047) (lf 16040911047)) (node (lf 3293461) (lf 8707691958588081111082) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9597689991) (lf 3440993) (lf 9003074068540780544074) (lf 9597689991)) (node (lf 10847144912193109418018) (lf 100065759117336) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 14698504331) (lf 1004423672578670604) (lf 14698504331) (lf 14698504331)) (node (lf 16577880275) (lf 7969732107153134878732) (lf 16577880275) (lf 16577880275))) (node (node (lf 1140973577) (lf 138551552344080) (lf 1140973577) (lf 1140973577)) (node (lf 59926403915789) (lf 119858310889516) (lf 59926403915789) (lf 59926403915789)) (node (lf 9076798002144061571222) (lf 1004406082137194534) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445854497302812360888) (lf 7305739396888977145876) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 84628054252200188107194376) (lf 963870386754863158) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 65424633258007) (lf 9298276001523035996206) (lf 65424633258007) (lf 65424633258007)) (node (lf 876647) (lf 1004418178912763974) (lf 876647) (lf 876647)) (node (lf 2056439) (lf 8117459195324550135844) (lf 2056439) (lf 2056439))) (node (node (lf 121508719730829) (lf 1116987273641295888) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557187741) (lf 7516979278) (lf 106115557187741) (lf 106115557187741)) (node (lf 16712016101) (lf 6272631650169745866760) (lf 16712016101) (lf 16712016101)) (node (lf 3227941) (lf 7969822200036403380274) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1188963496839159814) (lf 3195245) (lf 9003074078436385194076) (lf 1188963496839159814)) (node (lf 15637880997) (lf 9298023787849274884120) (lf 15637880997) (lf 15637880997)) (node (lf 12322920488879339945998) (lf 860290892853379092) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 138555110105330) (lf 9002776796880513089548) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 14161240211) (lf 878301993364799516) (lf 14161240211) (lf 14161240211)) (node (lf 8707709974640019669132) (lf 8043645201829859950636) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 136903762043033) (lf 1004406082405629994) (lf 136903762043033) (lf 136903762043033)) (node (lf 16846315739) (lf 9002902902068126203924) (lf 16846315739) (lf 16846315739))) (node (node (lf 7969714099905612644488) (lf 117660831105102) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 66524279136281) (lf 138550948364346) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990851) (lf 1004421478253002834) (lf 1990851) (lf 1990851)) (node (lf 8658034801) (lf 9003001990056021557284) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826977) (lf 16643981328) (lf 1826977) (lf 1826977)) (node (lf 516155) (lf 860264503768612872) (lf 516155) (lf 516155)) (node (lf 16040943787) (lf 9002776794681489833992) (lf 16040943787) (lf 16040943787)) (node (lf 3244337) (lf 8560199078488010473528) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 286725) (lf 3359031) (lf 8707809059874974351416) (lf 286725)) (node (lf 1237135) (lf 1116992771199516688) (lf 1237135) (lf 1237135)) (node (lf 1564855) (lf 1004392885984198664) (lf 1564855) (lf 1564855)) (node (lf 1941613) (lf 7305739390291907379208) (lf 1941613) (lf 1941613))) (node (node (lf 10268778629) (lf 3285391) (lf 10268778629) (lf 10268778629)) (node (lf 127554490237064) (lf 981868289167409176) (lf 127554490237064) (lf 127554490237064)) (node (lf 7718264915) (lf 1004413777510744084) (lf 7718264915) (lf 7718264915)) (node (lf 8121147507) (lf 8117396131735627300876) (lf 8121147507) (lf 8121147507))) (node (node (lf 1946361877) (lf 878297596391964716) (lf 1946361877) (lf 1946361877)) (node (lf 91277957943849737030778894) (lf 1116987273641574444) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 67626072694859) (lf 990896932791222314) (lf 67626072694859) (lf 67626072694859)) (node (lf 9298289549712696230074) (lf 8707809040083765051412) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1269787) (lf 981902379597906006) (lf 1269787) (lf 1269787)) (node (lf 12953526455) (lf 12885819456) (lf 12953526455) (lf 12953526455)) (node (lf 7852597349) (lf 1062972121699680338) (lf 7852597349) (lf 7852597349)) (node (lf 17249050873) (lf 8707628905994274553894) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1597587) (lf 3547567) (lf 8560199080687033729084) (lf 1597587)) (node (lf 6510092321) (lf 136347495694352) (lf 6510092321) (lf 6510092321)) (node (lf 1663171) (lf 1062924286098399240) (lf 1663171) (lf 1663171)) (node (lf 1135037413930598572) (lf 8117477194329896861704) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 13624369291) (lf 3416479) (lf 13624369291) (lf 13624369291)) (node (lf 129205167055019) (lf 10469900316) (lf 129205167055019) (lf 129205167055019)) (node (lf 958547) (lf 860285396368900132) (lf 958547) (lf 958547)) (node (lf 9150697582724241866934) (lf 9002983962463372509196) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5838659591) (lf 878301994572759086) (lf 5838659591) (lf 5838659591)) (node (lf 4362444817) (lf 105564793733166) (lf 4362444817) (lf 4362444817)) (node (lf 8389369947) (lf 1004411580903374904) (lf 8389369947) (lf 8389369947)) (node (lf 139105067245789) (lf 8707610890496253411364) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 33537051025429) (lf 138551552344176) (lf 33537051025429) (lf 33537051025429)) (node (lf 94902964506261946789871642) (lf 16643981408) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1892455) (lf 1062972122370768988) (lf 1892455) (lf 1892455)) (node (lf 3326217) (lf 9002956955159259398182) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000375941) (lf 3424597) (lf 9002956972751445442630) (lf 10000375941)) (node (lf 10773348923200854310916) (lf 8043555118842196099096) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1908873) (lf 860288693293219852) (lf 1908873) (lf 1908873)) (node (lf 13577380161132323242088) (lf 7748299120674179547148) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11610988677) (lf 1335312) (lf 11610988677) (lf 11610988677)) (node (lf 33538124898317) (lf 7084333445201925619756) (lf 33538124898317) (lf 33538124898317)) (node (lf 47834326425623) (lf 1044940127917113380) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775325369) (lf 7748380189865518874644) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 31338296188949) (lf 14631329882) (lf 31338296188949) (lf 31338296188949)) (node (lf 133603213598867) (lf 7896071250339426730030) (lf 133603213598867) (lf 133603213598867)) (node (lf 778327) (lf 1004418178241675324) (lf 778327) (lf 778327)) (node (lf 9445872510601273245884) (lf 8560118002699601379364) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 121506572230805) (lf 864776894657298448) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738222026781) (lf 963875880890449984) (lf 35738222026781) (lf 35738222026781)) (node (lf 9076870068535266164902) (lf 8707493781512778776584) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391773) (lf 8707709972986590625834) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355835527) (lf 3162467) (lf 8560280157574954451026) (lf 13355835527)) (node (lf 15503581351) (lf 119856968712216) (lf 15503581351) (lf 15503581351)) (node (lf 1663117) (lf 1098983321835044876) (lf 1663117) (lf 1663117)) (node (lf 9224480056519836713138) (lf 6272640659568023879692) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1812111379) (lf 878304192119652376) (lf 1812111379) (lf 1812111379)) (node (lf 103915460059277) (lf 7084369473998944649260) (lf 103915460059277) (lf 103915460059277)) (node (lf 8120901719) (lf 972882534013272102) (lf 8120901719) (lf 8120901719)) (node (lf 2056315) (lf 8560117993903508357140) (lf 2056315) (lf 2056315))) (node (node (lf 119307280507017) (lf 1116992774085738550) (lf 119307280507017) (lf 119307280507017)) (node (lf 135802102669491) (lf 119858981978166) (lf 135802102669491) (lf 135802102669491)) (node (lf 1925349) (lf 1099000917913403462) (lf 1925349) (lf 1925349)) (node (lf 2023647) (lf 8560199067492894195748) (lf 2023647) (lf 2023647))) (node (node (lf 8117414155484147122316) (lf 95663954444304) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115557073053) (lf 9298276023513268551766) (lf 106115557073053) (lf 106115557073053)) (node (lf 7449976939) (lf 8560027915313891016712) (lf 7449976939) (lf 7449976939)) (node (lf 3211559) (lf 7969840217733447778360) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 9518673074317735018500) (lf 3178809) (lf 8707836081472738623544) (lf 9518673074317735018500)) (node (lf 1826959) (lf 105559559241744) (lf 1826959) (lf 1826959)) (node (lf 4362575905) (lf 860288693024784392) (lf 4362575905) (lf 4362575905)) (node (lf 68727060930605) (lf 8117396129536604045320) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1138699) (lf 3252619) (lf 1138699) (lf 1138699)) (node (lf 1400875) (lf 1134990677303492632) (lf 1400875) (lf 1400875)) (node (lf 133605092909203) (lf 1004421474092253204) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986896951) (lf 7305757406889440149516) (lf 7986896951) (lf 7986896951))) (node (node (lf 702645114753925252) (lf 878301994438541356) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 131403384938639) (lf 981879283209945132) (lf 131403384938639) (lf 131403384938639)) (node (lf 104576584825608357357961242) (lf 1062954526829281322) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926889558125) (lf 8707836061681529323540) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 6107127827) (lf 1117010366271782998) (lf 6107127827) (lf 6107127827)) (node (lf 16711622839) (lf 917582) (lf 16711622839) (lf 16711622839)) (node (lf 893029) (lf 990910678095855704) (lf 893029) (lf 893029)) (node (lf 3162371) (lf 8707691956389057855526) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3260741) (lf 8707809062073997606972) (lf 1409359877)) (node (lf 105563922071704) (lf 1135043453861691408) (lf 105563922071704) (lf 105563922071704)) (node (lf 1468229558850871302) (lf 1098983321566609416) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 7449927759) (lf 9002956938666584981512) (lf 7449927759) (lf 7449927759))) (node (node (lf 24740957921293) (lf 3359103) (lf 24740957921293) (lf 24740957921293)) (node (lf 8633913991695816810658) (lf 864776896805077020) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 6241853461) (lf 860290893927120932) (lf 6241853461) (lf 6241853461)) (node (lf 66528305946681) (lf 9003074034455920082956) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12282175639) (lf 963877534318641198) (lf 12282175639) (lf 12282175639)) (node (lf 1369129474180087824) (lf 11677859886) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 6510321693) (lf 1004421476508172344) (lf 6510321693) (lf 6510321693)) (node (lf 141304224719069) (lf 7969759141945038684196) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 33537050976269) (lf 10200743952) (lf 33537050976269) (lf 33537050976269)) (node (lf 103916399648939) (lf 138555109113976) (lf 103916399648939) (lf 103916399648939)) (node (lf 7047274535) (lf 1062977070374420584) (lf 7047274535) (lf 7047274535)) (node (lf 3260685) (lf 9002983976757023670310) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1105927) (lf 3359067) (lf 9003074066341757288518) (lf 1105927)) (node (lf 15369347237) (lf 9297933715856727310360) (lf 15369347237) (lf 15369347237)) (node (lf 58829979639883) (lf 891817738975625228) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986896947) (lf 8707529812508821061644) (lf 7986896947) (lf 7986896947))) (node (node (lf 3154255887) (lf 107215269134352) (lf 3154255887) (lf 3154255887)) (node (lf 3020201997) (lf 9150368781461153497132) (lf 3020201997) (lf 3020201997)) (node (lf 135804250415315) (lf 1098983323445657636) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905641238745) (lf 6789167512429386874900) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 48930482233353) (lf 1335408) (lf 48930482233353) (lf 48930482233353)) (node (lf 1089973376418857106) (lf 95665028448302) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12987084341976450695256) (lf 1044940129527726140) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1007727) (lf 7453331372673524531236) (lf 1007727) (lf 1007727))) (node (node (lf 103914654638229) (lf 783720896249823248) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723570860061) (lf 9298140903429819285568) (lf 68723570860061) (lf 68723570860061)) (node (lf 13282196226605860044900) (lf 6936642379230459625480) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359007) (lf 8560262121186212380714) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7305658333200028598407) (lf 3342691) (lf 8560280160873489334360) (lf 7305658333200028598407)) (node (lf 12416508069) (lf 138548666662936) (lf 12416508069) (lf 12416508069)) (node (lf 1941725) (lf 860278798225293332) (lf 1941725) (lf 1941725)) (node (lf 8389599349) (lf 8117315066942334484492) (lf 8389599349) (lf 8389599349))) (node (node (lf 10134659219) (lf 963877532842246168) (lf 10134659219) (lf 10134659219)) (node (lf 130304812884133) (lf 819749696624312364) (lf 130304812884133) (lf 130304812884133)) (node (lf 66526426882073) (lf 1044940128051331110) (lf 66526426882073) (lf 66526426882073)) (node (lf 8389615675) (lf 7969840197942238478356) (lf 8389615675) (lf 8389615675))) (node (node (lf 101715094446217) (lf 981891933633462330) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653869361651925158) (lf 138550679928886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925351) (lf 1004423676739420234) (lf 1925351) (lf 1925351)) (node (lf 1827007) (lf 9002956954059747770404) (lf 1827007) (lf 1827007))) (node (node (lf 221207) (lf 12214255632) (lf 221207) (lf 221207)) (node (lf 864795044787617948) (lf 136347495825504) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 8255266891) (lf 6936723444023752441864) (lf 8255266891) (lf 8255266891)) (node (lf 3162411) (lf 9002857885863061717048) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 9003002001051137835064) (lf 1335429)) (node (lf 2214830097) (lf 6443089936) (lf 2214830097) (lf 2214830097)) (node (lf 141300197728441) (lf 1004411577682149384) (lf 141300197728441) (lf 141300197728441)) (node (lf 13429788193594314407980) (lf 7305757404690416893960) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 5033517067) (lf 3449251) (lf 5033517067) (lf 5033517067)) (node (lf 90068884532266470469812234) (lf 9297933718055750565916) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1089988771729391762) (lf 1044957719029415956) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130791) (lf 8560136003903971360780) (lf 16712130791) (lf 16712130791))) (node (node (lf 85771907383428) (lf 94565516541987) (lf 85771907383428) (lf 85771907383428)) (node (lf 1071961176664227982) (lf 94565516967980) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8191345281055680184474) (lf 1004421476105519154) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329235005) (lf 9003001981259928535060) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12550643867) (lf 119859854573658) (lf 12550643867) (lf 12550643867)) (node (lf 136902151184537) (lf 14362083414) (lf 136902151184537) (lf 136902151184537)) (node (lf 827429) (lf 1062968272133914712) (lf 827429) (lf 827429)) (node (lf 3252619) (lf 8117414160427787976742) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483134469) (lf 3293511) (lf 8707836083671761879100) (lf 2483134469)) (node (lf 417827) (lf 702645111196188696) (lf 417827) (lf 417827)) (node (lf 1035945575395639430) (lf 860277698176778252) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911023) (lf 9003001974662858768392) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887652997286160605194) (lf 3539327) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1417261) (lf 981870488190664732) (lf 1417261) (lf 1417261)) (node (lf 958557) (lf 909832139095752740) (lf 958557) (lf 958557)) (node (lf 113643749955258445950943288) (lf 7748371182666264117268) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12282159239) (lf 13087719478) (lf 12282159239) (lf 12282159239)) (node (lf 63225878470707) (lf 7084369475098456277038) (lf 63225878470707) (lf 63225878470707)) (node (lf 16980353243) (lf 1044957721445335096) (lf 16980353243) (lf 16980353243)) (node (lf 139104664527037) (lf 9002776810074652622884) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 85835946946058649289785356) (lf 963853888912556048) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 138001394393243) (lf 864791191529979958) (lf 138001394393243) (lf 138001394393243)) (node (lf 16040927463) (lf 1099008066416705644) (lf 16040927463) (lf 16040927463)) (node (lf 3178773) (lf 6936804527508742930474) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2617368583) (lf 3318163) (lf 8707836091368343273546) (lf 2617368583)) (node (lf 56628540203047) (lf 783709904489005080) (lf 56628540203047) (lf 56628540203047)) (node (lf 1486246156383641610) (lf 972882532268441612) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 16846332147) (lf 6789140486433576091660) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745222791) (lf 13087014928) (lf 11745222791) (lf 11745222791)) (node (lf 7315234829) (lf 105564659515436) (lf 7315234829) (lf 7315234829)) (node (lf 135804116066455) (lf 1004400584578973734) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956054201) (lf 8707628896098669903892) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 84628054252200188107210772) (lf 878304194132918326) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 31339772796951) (lf 95665028595758) (lf 31339772796951) (lf 31339772796951)) (node (lf 12987084341976450662432) (lf 1098983325056270396) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105583) (lf 8707709969688055742500) (lf 2105583) (lf 2105583))) (node (node (lf 103914386137229) (lf 963864884028997648) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723570745373) (lf 1116998268758130752) (lf 68723570745373) (lf 68723570745373)) (node (lf 16712016103) (lf 8559955857719852957704) (lf 16712016103) (lf 16712016103)) (node (lf 3522847) (lf 9003001993354556440618) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9739988966106397196292) (lf 3309929) (lf 9003056061838852423768) (lf 9739988966106397196292)) (node (lf 15637880999) (lf 864774697781821464) (lf 15637880999) (lf 15637880999)) (node (lf 129757137682572) (lf 860285395295158292) (lf 129757137682572) (lf 129757137682572)) (node (lf 139104933028069) (lf 6936741460621285212172) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013723795) (lf 1116999920173121560) (lf 12013723795) (lf 12013723795)) (node (lf 1062952877763674276) (lf 837764096207568940) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 66526963769369) (lf 1098983323579875366) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980599019) (lf 9002857866071852417044) (lf 16980599019) (lf 16980599019))) (node (node (lf 119309428072601) (lf 105564055797824) (lf 119309428072601) (lf 119309428072601)) (node (lf 1515577) (lf 12483035194) (lf 1515577) (lf 1515577)) (node (lf 1990891) (lf 1098989372571549770) (lf 1990891) (lf 1990891)) (node (lf 8658067569) (lf 9002983975657512042532) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319063) (lf 14630469648) (lf 1319063) (lf 1319063)) (node (lf 1135012671898615964) (lf 122604942254092) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 15906726091) (lf 6936741458422261956616) (lf 15906726091) (lf 15906726091)) (node (lf 3326251) (lf 7748542339243313807416) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 7969885255928744820796) (lf 1335431)) (node (lf 4362346521) (lf 119853210615824) (lf 4362346521) (lf 4362346521)) (node (lf 9445602264933595545760) (lf 972882532000006152) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15906726061) (lf 8117414143935113560072) (lf 15906726061) (lf 15906726061))) (node (node (lf 13624254603) (lf 3187075) (lf 13624254603) (lf 13624254603)) (node (lf 102815948431499) (lf 105563585773596) (lf 102815948431499) (lf 102815948431499)) (node (lf 7852466259) (lf 1099000914557960212) (lf 7852466259) (lf 7852466259)) (node (lf 16577880247) (lf 7969939272735994298380) (lf 16577880247) (lf 16577880247))) (node (node (lf 1677910023) (lf 1135014320024813612) (lf 1677910023) (lf 1677910023)) (node (lf 7583686701) (lf 1135001672419770412) (lf 7583686701) (lf 7583686701)) (node (lf 1810525) (lf 1044957721042681906) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672121417788) (lf 6936723459416915230756) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550627467) (lf 136350381572192) (lf 12550627467) (lf 12550627467)) (node (lf 33539064487979) (lf 14630649946) (lf 33539064487979) (lf 33539064487979)) (node (lf 16443613413) (lf 1099000919121363032) (lf 16443613413) (lf 16443613413)) (node (lf 3178761) (lf 7969885243834116915238) (lf 3178761) (lf 3178761)))) (node (node (node (lf 303109) (lf 3359055) (lf 9003002003250161090620) (lf 303109)) (node (lf 1466531) (lf 6715389545532692463640) (lf 1466531) (lf 1466531)) (node (lf 15638143175) (lf 860280996711710732) (lf 15638143175) (lf 15638143175)) (node (lf 7584211049) (lf 6051198665889813790732) (lf 7584211049) (lf 7584211049))) (node (node (lf 10537246859) (lf 107212584452112) (lf 10537246859) (lf 10537246859)) (node (lf 7315234859) (lf 1116978477548830748) (lf 7315234859) (lf 7315234859)) (node (lf 12544308438262711205908) (lf 972882533879054372) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 113643749955257345633878072) (lf 8707601874500905631764) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1253401) (lf 13087801408) (lf 1253401) (lf 1253401)) (node (lf 11289920815357025861650) (lf 8043618181331607306286) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 138553297944732) (lf 1099000916973879352) (lf 138553297944732) (lf 138553297944732)) (node (lf 9445872513900345131196) (lf 7305739405685070168100) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 85837127663780156267462668) (lf 1116976278524854288) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9224227824150619963546) (lf 9150449853951027707962) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16040911015) (lf 6789032397843495747592) (lf 16040911015) (lf 16040911015)) (node (lf 3375385) (lf 9002839863767970807850) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10134560903) (lf 3473761) (lf 8117540285406610391122) (lf 10134560903)) (node (lf 10847144907794593103878) (lf 102264782405656) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15772246155) (lf 1044940126306500620) (lf 15772246155) (lf 15772246155)) (node (lf 16577880243) (lf 8117306059743079727116) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140957193) (lf 878296495538143256) (lf 1140957193) (lf 1140957193)) (node (lf 59927477723149) (lf 11543511084) (lf 59927477723149) (lf 59927477723149)) (node (lf 9076798002144061472918) (lf 1004411579695415334) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445854497302812229816) (lf 7453313349478921994260) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 84122774184073) (lf 963877534855512118) (lf 84122774184073) (lf 84122774184073)) (node (lf 93696104730989123407855638) (lf 102266795671606) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942183) (lf 1004423676470984774) (lf 942183) (lf 942183)) (node (lf 2056431) (lf 8560181053094384680996) (lf 2056431) (lf 2056431))) (node (node (lf 6936696433977169445004) (lf 1135001672419213328) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 139101174472891) (lf 117655261151318) (lf 139101174472891) (lf 139101174472891)) (node (lf 16712016101) (lf 6789140484234552836104) (lf 16712016101) (lf 16712016101)) (node (lf 3260709) (lf 8560136024794692288562) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1188963496839159812) (lf 3244397) (lf 9003074085033454960744) (lf 1188963496839159812)) (node (lf 15637717129) (lf 83570400542744) (lf 15637717129) (lf 15637717129)) (node (lf 12322920488879339913230) (lf 1004406080929234964) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 136355885498596) (lf 9002812825677532119052) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 14161436819) (lf 981891931620196380) (lf 14161436819) (lf 14161436819)) (node (lf 1062952877763625100) (lf 864785692898099244) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16711884953) (lf 891817740988891178) (lf 16711884953) (lf 16711884953)) (node (lf 16846315707) (lf 9002920916466635718676) (lf 16846315707) (lf 16846315707))) (node (node (lf 7969822190145161576596) (lf 119859854393422) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 66524816023577) (lf 12885540928) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990819) (lf 990907379560972370) (lf 1990819) (lf 1990819)) (node (lf 8658034785) (lf 8707908128071660404772) (lf 8658034785) (lf 8658034785))) (node (node (lf 1269911) (lf 16912449552) (lf 1269911) (lf 1269911)) (node (lf 516151) (lf 1004379691844468744) (lf 516151) (lf 516151)) (node (lf 16846250187) (lf 6789203534629336137736) (lf 16846250187) (lf 16846250187)) (node (lf 3326257) (lf 8707773031077955321912) (lf 3326257) (lf 3326257)))))))
set_option maxRecDepth 524288 in
private def p35579 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe240c150e18de606441d550db8a9610143828770a1b3199407f834c83d319542c086970cfd079e0f381f503d13f762b190f50c3109262c5824890ff16d402d84308f4301e43c8c7db049722843d040058b060014806859d1e8608c401f879104960014806859d1e861664873479b85b6092a3c8c005201a1f843cd88310b3a3d0c01f87908fcb075c08b46e58c82184a002c0051c1a1b947a182310066160c12480051c1a00cc2c190ec8f2f01b422546e5800a383401987e51ff2160c2d0900f085620b43cb887f0bd643a480886410c22185438982d7201611c474246e18dca1d543704ee3a1f61f7241cc23104911f968749011097a12dc2538ee32016400407a8fdc8f23160c21545618e261862002d0e92022440c00284631ff1001600290e920221f9432590010ac2023c01185830ad615a486c88290f2220e422c850309313f762b58569094e43823f2cfdd201e160c8749011000a4364418879b0fc216847a182310fca09227eec00521d240442c190d910521e444338fdd1ff202a47dc82350bda158c2d6843d1fe1436621580391d0a026c86c4fdd8bd6001401190e92022160c433843d1fe216b42b190db046a3f747dc8fe70e2a027430c82df1d093f7611a82371f72438c7ee50db811e008c2b5856910f61e4441c84590a06129c86d50f590f6227c43350b98c821852859c231006e0b7412541c98bd61852002d0e92022001402184bd1dc5001600290e9202215b42b58029097a07223f7c5ed059618523f3c7150c2d072677180f5094e4002031c22902fd001600881c90fca403c0028fe700c600e401e8e851dc60bb40eb80ca80c707243f2900f000a3f9c2b685671a5a34bc7a180371d0a018c7dc82e721ee0aca031c1c900c23e2c3f2900f0466018c7f885ad009e0c0c3f390b88fcb168487c40058b0643a4808804f00c23e2c0318ff10b5a00740e490f51f720b242f68715000a1e448594005859217b400182330ada15a43f287ef1002098414b800506a60e741a88fdca1eb072487a90f9807e3d0a87ac1c900be01740088d2d1a5e00e401e8e851dc60b8c41ac0cb0386073410841c98b0615b42b3883521ea3d0c0e48fb921f23a1417182b10602018c7f880611f1608cc2d6804f085620a43c887e504bd43de02f805d002243dc1d98210a1f307247dc883500c23e2c87a8f430b42403c0318ff10b5a007416b85a1201e08cc874901121f217ac7fc8463220712dc80550f98b0610ac414879110ce1684807856321fe193438a8fdd21c63f9a0e4c83500c23e2c87a8f430b42403c0318ff1046616b402790e92022160c2f681c9056e43e415b85ed04660bb47f387150c820c0c309825f2203200c43d41c9906a43d47a185a1201e17b487490110b0607247f382c90e2a43fe215861921fb20b487dc88f10fd072641a80611f1643d47a185a1201e17b41198583057e072487cce85012210ac41487910fde0c0c14a41c980be01740088d2d1a5e43dc10881c9019543de0e980caa1eb01847c582330b06092241ac0631fe2013c00e8834a1e70c0c7dc48358fb21e4441a85ad21d240442b58569086213042538497200143c62d690ef8c821742874c5830b463d0c01f90e921db1f84875c79b106210aa874c5a31e8600fc2c190e9048d437e86f87eea1d3168c7a1859f21cf0b4480750e58d4a04ec1b850e38ada15a41d7834ea1c340042898498a1bf227c41450dd81be383286dc4992001436625e8ee30046004c6968d2f085612dc01c803320163a1470681d90132044486bc16902be084286ac6630e0a0d3a869c6a5027613723ddc8870f75434605c8839113e1ea2867c6c10d921dc2866c7c310c6226a865c1f903ee0c5c3b28372a1930ffc090868d06c21af440388b11121046637c85188227046400a81128c37027406546178c36156c30b50c7a18e05ac08750c7a17a08440b0810ea18b17ac30c50c39fda09bc7cd50bd81e203bc10850b9857e42e284bc5af216a174c3a3d0bd0fc90c5620483148e8b1d143a987468fdb08fc84b479d8f3a1fb241bc857106d20f641e87eea183227c41c50bf8f2220d285ac007000216bc12f4005800e001485a50bd913e21c2796c5ed0bd63cb285dc89f0fdd42e600380030bda0a5285bc7150c3121ce09882108f271e4c43950b5873e193419f50b390f61862858c7f10fe920f644f887a8fcf1f9c12f431188120c423f8c79b10791f9e3f388a10fe1200e44f87e48fe7200c44787f2a15f08e412950ad8b5e174a855c0f5022d42a642f87b591161ed209cc135027200a2853c137026600a2095c12d025600a2210c4030841429637c81990a31428e1ee822b0841228e40a88b111451a0e079834c8cfb1a0c2b4867ca1430b4416782b91cf5427e7ba82d71cb942767c182d71cc9426e16b82bd1f8d2a1627984f109ca2a1284cc4ad09464002743ce8701be383a84bc0f30cb60d3284ac1f703fe0792849c229025e060a848c1f9040207924bcc3630735091e1188246925708ec2b8834304d923663ad8753032e0ef2467c8d912f2233c192892a91b3424449a832111b14246191832d1189423e3ad8759211b01940348210a1170c8c19689eaa11309bc17f5087808e045a842c49d095a3c0a841d083210a00b40188e3ea10b420c6e580371b71420e0178035007636ea840c2270825) (ReplayFast.packedGroup 6 0x15562a1855486c30ffc1b042618466098212ec23304b9097e119825e87530ff41d4430788020c1a122c23104890cfe11b833e867708dc19d482787f64202209c3fb082514362a2850c8a231514288447d8a9211f23e8c8270fa1209641388249033209c40c480d904e20320f9c86303e51f2e43187ca9087218c421481d90c6214a3e1c8630f851ffe40e87fe8fc720743f147b3903a1eca3d3c81d0f4d201640e8804801f215c00747b190ae1ec2444c88b111121064458840908f225c423484d912e2132446c8a711492146453885090d722c4435479991621e62427c8b1109d21264588848907f22c441f481591622052403c8b1100d221e443888c90ab221c42a481b910e206a409c887102520ee447883a8ffb223c3fe47ad911e1eb2408c8a110211fee45087fa90cf227c433478f913e1e3a3a8c8b30ea121be45b875090db22d43a8486b915e1d422b1c86b0ac521a6434856290cf219c2b147d790de158a3eac86d0ac507ce3ea81f28fa71f4c0f947d18fae07ca3e7c7d103e51e663e781f2801f1e6400747958f2a003a3c7c78f001d1e6e118858d0f350e9e1fe83a687570ff41d543ad87fa0eb2287c5450a1d13262a384c88997151c265447f8a9211fa2a9c5430aa5153e2a1854e8aa3150c2a85085896642128d9c22723653b262028ec88233152c08c516d880645b28a1c54d2285463611e918ca2e710148b951838852460a899c2392265471e112911ea27717c489d50b38b2242ca86ac23f21a943861fe90e0a14b14ec852431388120c4a18cc40906310ab611e82ac856308f415842af847a0aba28ac54b0a29118621384608d0708fc341436f880e0dba1b9c40706e50dd62038374892710a424943c1880a0f021ddc40507750ee620283b884db08ec13642b3847a0aca1a4c23f06910d3611f834c893710a424d449588521252270c54d09c1137e2a684de89bb153426e436d880e0db21b8c40706e1428e20290a286a308fc1a8434b847e0d2a1a7c23f069d0ad611e82b4886f109421b44998852126226cc54d09b1136e2a684da883b100c20e441f8806107a20dc403083514762a5851c8a33152c28c45178a96145a28dc54b0a3546e621291b8a36b0e448da517d885245f28b0c23d22c1448e1159122a1a7153486950d9847e4362872c40721c947160ab91c390ba1f0644b87c0a38307141084809912e20228c7c19703bd3b1e763918ea37f08ac21051bd845a10823cbc0610f2d46ee3b8830f042146e603685c5086d46de06b80d5005146d6203869b025e0dc28d9c5430f0a154a8d8c78509e614bc0839199221646b28d7c4b1094e12f478044978852125a763c4a7097a3b1a8d6c219078e46ae0c581baa3531dfc2a391a30906213c42888b1114e2164425912703da132a8d3c77f09e214bc8cc91a5843621940dd87cd904e1f328d1c1910de6120c2874ec98df60eea2abc5430aad39b67648f95035e39b2540c4f509e2139c54051a19e1a12e4837519f880e04bc1b6519d8a861dfc89386b52337217444ac897112946662a1821b0a5e154a8cbcbc709062f326e2d1971b8a06cc0da8db89b8b37540d78dc4a32f373c6e081b11c3d465678b84a920d1464e3aa875d0e79125e3328496a323065405e81dea31f3b342548fa6a0633bdc2549030892f03fc24b4e919d2212a4722518d884e180c2c043bd880a0ef28c5c1f503fe05ea8c4c5ed0122158c14a886f0fef20743fb518783fa082c0bd5185a2f208a40ff81e2a30703d424c5181894612b47b5517f8a9a14028bec54b0a9a124a2e1c5c30b7e1dc28bdc29907750cf611b833ca2f308a40bd5177864a2d328bac42901ea125a8b9c6fb077945c68b88eb709463aea8b8c4b909523db28b7c5ed046a0b247ee516d8f12107a8b5c429092d45a62d680550ba601ec8b3c8770f4b215c3d243bf880a0efa8b2c4050df60efa8b1c19703c9458630180a905650c5e2048316a2bf100c115841a84a708e42d18252a2bb02442f680b1229a455273dce7b1cee0afc74c4e7b85aa0aec73d509b85a6426a8adc5890ba50a4611a80910521456618991578c6e18d42c05155846a024414b5153886e112a8a8d15102a2052c72151519d0a0524724514f847209bc1b8826ca29b42ec3d4514ba29645345b0837f16d945361bc837d1711452e5368a5d06f629828a4c04b021d451e3ae87530dc545163bb871ca28704c426e5141880a195c32d83c0a27f07d40ff817ca27b101432b865b077544ee11a8097052d44e611c82ed226520c642b8830a26f07d40ff8182a26b168c33d47bd90ae1ef2899c04904a544c62cf87370cf544be39c867ca25b38b42538e36a257159c2b48706a25316642dd9104a24f13c42a951258f121d0a891c3eb0f121082890c77b0825447e2a187830aa944762c7842aa16f163485b511ba20a1e1c3b85119884a153421b4801812e0a520c2c89f100106060c081f703090d7e1ff835e80ef00cc2158077222f092c4155115806610aa889c42500ce10da888c029214e0d141b8510f8a9a04e4014819304211fe645887f8a21b150c2aa81b92217216c3e3c8a70f8d442611691078262060a882c6f70dea1602211c4030f160e2c21151038806108a87cc6f90a761d0a87bc53b07da1d1287ac82310c3218c43050e987d21cfa873c047217a00a2871c12f045a)) (q (ReplayFast.packedGroup 6 0x65c10852a7832e0efa952c19908b6146a936c12924d94a8e00990aea543073c85e529f813a4a72926d24d08554a762fc82b096630f9459845118de6144294dc53d0e854a660cb91728f9f196c33f47cb83161bcc29283ad0f9606f23e4c299077d06de02080ca82a7062c1fe82170f9206dc06d80df0f9e1f040a947c98f921f143e0879901ba054a946d28d033a0d2294bc59f0cf54a560298260a5270c441038374a51b4364946834aa5231804159528f8dda1c7a946c6630a3149ee296927a826704cc1b6528b86220a948535289868246da943c47d250b210442f528381920f848b152778a5a088493b528181e60d2293fc13b09bd49f629686ef24f745148e591c6a4f304c426f527789e649d62a991cb0e3947ae3bc91eaa4e7099418b5271a36e0c5a937c429084e145a936c69306bd49ae1c3910324d31d543ab92588f9b1f340de47cb8f96205a933c7c10f9d49960b98112a4c71f3438e5261808e032a92fc29b0629495e131831306221d9492b525d81be070292dc4630a394966131831724af081c1b9525584c60dba5d5c3db1755494e2159251816a1ecc41951dba3b610aa927c833085549362e9924b8f2620aa924c07104aa1724145524789e646ca922c04300be00a2921d039097a3bba920d1cb0aa548fe2cd867e94db086c279810714da466291ec12f02fd48ee2b385770cfd2e4614f8b90a443011490ec5a1215d4866426885ca39b0a3c1df51a3820e06e25d7c85110b52eae8e68299084207d40fc921c974f1d7c8fd4ba183f21082424c84910b2155a5c8c34100512dee0c58b7a9713064c0ca802896f70f3c90c4b6d83320792598c19722c92b8e0f18211214e1fb2536d1c302b927f63aa875d0e851f4e3d9888486bb2e9c4fe92210fa60d745d5832d06560c945c48ae3166208ac8af912308420e1c1c98baf239a2db45368b7b07fe04842a1835d0192468c5c891c701a221643cc81870322079429c8ba0a4731a743b852378c6611f232fc65f0ee148d61159162a467012c1295231809642ba917c5d3245b1e4c3ed522b88c211da914c757062d489e411922590c2155a911c039017148861128ba6a43f180415a51a386ba147c29191a303c9485e14c91fb040245928fbc21723ba18c61e78630a3bb14c4554c7790aa91f4e3e98aa8a37b1e248de51cd85321d4c3ab83bf040247ea3e9cba713fa1f4c5c489fd065a2eaa3e9c35d242e07d41168a6d239a2ebc3c4841d06ee0e1c5d58b6d02420ffc1ae878323ee2e443e9818d03162e845bd811921b245ca3e9c0d10c56150c10b87d30f32210442c847d238e113429291dca39b485c0fc81f5042e14c43bc85551756216440a835d239a0f5c1e78ae316f60c9490f8b30a39b0d741958ae3064a2cc48e68b7b243f0a6490ed1fb24371d7c1df51cd8a62062c37791e3239a02b4303835d06562b8c17d828f064a2cc414c8b7b0316486637783aca42f150c10b835d0842106c3a9878907260e1c5d58baf14da2db429883ff0242471c42c883f172218ac068879908fa061c0c6818b089a2e845bd851d21b20ef290ac5f9055d21ce2a6887290431c7c4468820a42704340858028a423210c436435d97560d7490883eb17120fb41948ae2a4232ebc5d58ba713fa48441968b88a4230d741e183e707ba2b8c5bd860f0dde14b48e6415b8aae470c0ad51cd8f0647348e3520f8f2621f2906c07104aa0a1a905c311062e18d415951f78436147c2aa885d09e6041c8fb435d93fa2eac1ae832b15c54826103817aa407429c1b951ff81a611fa1aecbab06ba0fa48ff435d86ba2b8c9018baaa40f1c1428e5205845a0e4c8815203865627f2900c10702ad0d761ae8baa8c631bbc0c583fd0a621de410d854310b2216c40a87c7111a0eb41d581bb037a1c7c38e90c9012217b432680e90c2a21ec85d818510ce0a5419e86910c6221aa1aecaa9175e2e9c1ae91ff97120cb44fe435d87b62dec377818b07fa14c43bc821b0a860f0c2aa885910b620543e3888d075606ec0de871f066a27f48ff80db0c7a1e64435811b06ba1a141b88b6ca3ff0e4c0838a6ca3bf18ac8ef51fd802a0d321a3c6ff03360d1c1e051fb85320c528fcd0d9078147de3e081568f9b1f3445651f583221bcc1d64511832214428f9c34106d947c60fc820702f947be0978372a3db0ac41e051eba39a15528f4c1990a35479e16e90b31dc618628f1c21b23c5479608381baa3c7471c8f0d10b0379477e068847ca3bb2e8437c851aa3b71e3c41451d9831a1bb48ebc4830a1d47561ed834ea3a71bb428751d1840e060a8e7c553239b1c7c8e5c88d10b545668ac8822a39310ac8ddc8310fa91fde3fb87d6a35321ac42c51a383322e828cec22b2205017e02e805f0421462600787d4a2f708b4881515d83e621b28acc8610aa944a63bc91278a62154a890c61b01960354188511190322192886c0ff0cca0d3a865c011003a045a864c71d0b1a1c7a840c409237520d60238834916f109c8a948b5846a4622459c407222122c634591a8915f13c48ce48a788124562452c21b22192286165915c913f1dfc893489786fa43222b0c58d0ac1223e2a291a2911710248bd4863847644a242bc3fb224120062f8880090a707ec86542498462092219cc2370671090e1188242852708d41494297846a0a5a14ac2350529) (ReplayFast.packedGroup 6 0xc14592832111410e8e2049316860b087c28f8c6f17f20fe420384090dde1dec3dc8cf70e3a1a0445588ad0cb6209466a885707460de40a08b23060a07ca3dcc4bd18dd1ede04887b70f7242ec3d68295064202c22b0d2eb19421014201856119d60bbc1f84ceb8ac24bac6508673187631bc20281fb0406100c97d8cda910f196c1a54561a5d632843398c3b18de221c66d81af03f6080c0ef84030ac22a7a443c673080a07ec101840305de1cec97e4561a5d632843398c6f03f6080c2048cdb0ac2077c54c8323154d19ce2d082f1226515869758ca1080a06bc1e383d118760bc456a4385a5d6328420284070812100c940804b19aa0e142b08cf30b4242bc99082ef19d6334a2b0c561070a33dc20287630eb6100c303867319b61cfc38a8b8b155622061e38b7c8ce70e1467b858d0ac2101c202928119aa040c9758ca108060f0c1f983ef0e120adc99082ed19a630ec2f680910c3221ec44190bb0f620a5405a931f06421c242c685ed0c322204443864d08064ca41d18673234e2e12994c5ed080a10242018b71164a455419190bb10f6184a2b0c385080e10149408cd525d6328402587630eb610242018561215e159c2d082af19e6334c99481db0e7a0fc22b0c385080e10149408cd525d6328420484032642334c2b08cf305de33ae66d839f16e22c9419089f08ac3101c202928119aa0e149908cd325d6328412782b7034a33dc2f693292272076c61d8ceb012215843e980b8a653181c67b8763080a1d6c66d873f0e2a0e7c5be532199ee4bac65087630eb6102420182e505c233cc39f8cdb0e2a4c6e5c5931796660c8c5d64385880a4bac650804b0812168c85782b7070a4c6c0d2932119a60b8c61d80b9011e024c98b5321834a0adc98f80c918754c7e04880b8a6374bac650820903f6044c98d839926424c7c0c1532187321d6c3b4827f19c14c6e9758ca10096045c011811326360e142d190af080a102433e867f0aee0ad46699321011a3022990c2b725d632849908c3b01224c9e06f80b4a6431d8c3ad82ed08e21d0a98fc6cf05154c762068b70a6374bac650804b0b4642bc1788c3b05ca334c04882ef19b60e1415b875b0ed202e405a81a5036a037c6758c090e6a09ec13f81130cfa33860b886e2870b4bac650804b0b4642bc15b8407080a4a0466a81fb04061ea485d931b19b60e1467982e505e2334c61d839f227633842348ceb03ca06d454e4385a6361ecc44287af10261ea40c290bb19b64bac650804b0b4642bc15b8407080a4a0466a838518760b8c669839f0bda44ec14b8ce1001a023c98e92eb1942168c203840525023354340864926414c7630387630eb611ac3a1438599b64bac650804b0b4642bc15b8407080a4a0466a931f19d64c8c669931d0a7a4bac650804b0b461014204867d0d021aa42bb82b50046045409f839919b210341c2531da5d6328402585a3215e1014204811700460ad498e8577264b1c243405323873e17b48aa531d856e101420482b50bca4c72990d2eb1942168c20284090d0215dc15a8cd3073e0cfa98fc0ad0c0e1d8c3ad81fb0406147c0da871903ca1d0c555531b8f6622149758ca10096168c85782b7080a100c17782e119e6334c2f6931b07e61c2498ec58f0c314c6e9758ca10096168c85783ed0cfa4bac650804b0b4642bc1708cd30f5242ec15b9139187602441778cf30bda0a543d988850f561e4c354931b19ce18542c285e319dd339e66c92eb194208240fd8403064619041928cef04fe1b3c6048ce7030605444da531ba5d6328402585a3215e0bbc679827d19de161432085d4a6331eb43ee531799c2180c15a5315880e100c0b9930d8da60e6a975d2eb261a0a0460480312627165c988d0ed10714c3e32c923ea61b33bc985c58b007e4c268768248a60f076484353058e6a19f2981c6590e6a1a02980c641170e4bfe597832113f54bf60f083eea5f7077c0d792f9953e2a741e48aaaa5ef1cec1f952ef813a0ab22e7c7db0f261f7487d858b05a2190430a855d0b9d4bae975820903f64bbc046817aa5eb16b48ad52efa5d60904977817105054bce2669174a5e31abc1ae52ef841207ec0468182a5d7336420384032296178c97552ed81ea0452975c24105094ba639b83f081cb101420380e501d20d2466a52e78cb2460a962c4ef25894b961fe86ef10d54b8e403881ea5c308f411d8312a5bf123c270465f8cc6197a96ec6ef0e3d497e01491b724bd4b6e18a8317053a099c2c0523781a648da943c22501a24a1c2ab52d9845a106a96bc22125ab055c3e0885d0aad4b4e0d187050a3149d63bc9274a5a3062c37783aaa59f0f8c8b252cd8d460dd2965c3e70841423e3ab908f062d0d86349812906c14b0e1ca92c2a1470c5c905875721454b261eb83cf15ed4b1e29881bca58b048c34584caa5871e2c881480d901a2192873c09d047a439a8f0c21b031a14948f085528f97086c3e552b186fa4ac2960c37d02424afe3468360a57b0b5c1688e60a5770b5c1688e56a5733a2c1678f48a56f3dfc1678eaaa13f427c80c86af20fd427e35586b320393a9684f82d1059e3a9295ac13b09c1056e110815aa5671a2c35c4aeb8242048c57552b182424aaa957c19303bd03e607e80f904214ab60f29163032a0aca955c77f044213dc0ad4bc18dde1bb45e052a9880a))) (q (q (ReplayFast.packedGroup 6 0x9049a2400781ca30341388bf9000e3492606cbf91a3a001e6148bf90fca03940038cb30066163c6118c15181e0adc1718c0d0c8217b460c4c0f8fca303c0724cb3800e4d645fc400781ca09c461487e5198e19042c284070812018413685a70ae233ac6598bf90002001c01e8c6b0ba221c43c990bf086213048ba8cbb090a128c4348cc30bd611ac65b4c2997f230a4665847317f230a4692c039186d30a6072827118523476019803917f930a607282710fca00cc6118c2905e2303e1378c0e96970c741938b4a99ff190416b861498bf16b42e84c05980a220a60cc5d1241e1852602c7b12641300699187f50f624c7a5fcc7e501ca2fe41389345198e10ac415879304e209d49a18ca897f31f940728c011a3a2fe46118c15085620a4419882b21761ecc3c985d10c8230a469a846508e6303460c8bfd0be2025c15e80b5064a0a525fccc0118be03943f28d1d222a20b487d882b0f2620cc3d987a719d62fe46928c0519fd34960728ceb25fe34d46738d5b1ac60adc2f590b8980b039467584070812100c60285d10baa169c136826f009e34949a5807a980b039467586411ac611942398d5b189e025c06f82bd01692fe66008c5f01ca1f9468e911510561e4c41987a700aa16b497a933f00f2174409f8325065a2fe46024c5f81ca1f9468e9115105a43ec41987a7105242ec6758d6125d2342c02a823500f2037c62f847308ce36b46b885ed057e2004796c3250c2933ce192832d14a9301660280e519d609bc9a44c0581ca1f9468e847319e633ac137932a98031f940728ceb268a331c6598c050b5a015488a883310561e9c3c980790ba24d44320847319951f96072827304ee1f946008ca918d612f49a94c018b2e039413982790fca30047968838980300ec9128c009e5b1f9407282790fc220c498b8c01007610aa3f2c0e504f209cc3f28f2d0b2a4d649884f2d8fca039420384090b7609b400d804f04f209cc9898caf180a164c9ac842b10661e9c03c935103ae4984239846708e20adc1738ccb19863cb438990fea62730142c99359085620cc3d3807926b64d4266dc71919b528262068ad68fcb039413c827326b24c4c20380e5081209cc13c93590b7609b400e804f002209dc2028403180a32a466787e526a230dc03c87a30f4e1eb441991150b1e332c9ae8caf081a0b4c50480bb13aa0f3c3128a14a6bb08240fd87370cfa045436781828fcb101c072840904e616ec136801d00224d743f28caea6bb039413c827326b24d6e233847108e632dc6618ccb0bd6163c38c82d521fd4d6601f803318094d5e32c8580a6ab07646c75353880e09e410481fb04ee05ec139840318d6333c2598cbf0d9e452a9a8c0df186d4d3e17f82f50bf20ad29a6c033106620ac3d3879300f60df48ad50dfa1be10aa9a5c13f0d52452a99dc02d26754d266928c4700aa4cea607cc0f0b4642bc1388ce7181a1024201804917fa0af49a3c9d115860c8456b4c0f84e21d6c3b486dd181e0d7299cc6ad25e94cae69c90f11a494ba66758d6104e2308c02a8033085620cc3d38ce705c64cec62f4ce7880a101c20482af19ce0ab268ec5890b1e36b41378d1d1a1634d617283a29a3b16242c78dad0b2636c46758271080a100c69a932b1a3a4ce46a782ef25d14d162c48597198d43368668156a68733ac65992f50d66111465f53418a26124a997c03f265e20e299fc05500f5303e61786ad181d4cf6356835ca677037c03c5339880a101c201839f16e22d7c1bd837908960d7427f8a5ea66f15dc33d53358cb245d2999c011003a0452998c7370d014cbe3ed879325e94cb698b8838a6571014203840906960d242b8801d04d94ca604e82b4a643024405a4c1599d6101c20485a70b5a09b40308c14a62f1f84980c83122294bfe202840925fb180c05482b4a5f700c412452efa45a1742975c5ed10cd4896018802f18d5202e912880aa45f162c90ad22f04913b8e27784f7143133de50e89bf09da289a679ccc704de34d2677c00f0fc133ae203840900db1714036826c99cf15bc00d826c99b716441238ee3218933662cb8cd5807e30ea669c15100f5328604b85f108b131be04980b8987743b41234c0990161f0c0ab4bf9880e10242018b3706fa2952450c405080e03fc33283508ac3101420492ee874710142049214870b075c1f740e581ca4bac650838504fe00cc6044385881233bc1c283a319e6190497f43a381ca00ac9758ca10b4219cc8578c3b05de00b466d8c09081a09ec66c43858812100c59389f3064a2e1a072c561070a31bc0728cdb25d6328413e827f19b20e8c6044561870a1584679840908064c0467743a3841207ec2018377081a05240bd8a6081cb0e142b092eb194203941d18763080a1d6c20182ed22720fbc2d181dd0e790e8e61d856119e64bac650840908060e8c06f8c0904fe33bc32087b9970e1ede1908b2e8747158467992eb19421edc13f83a319dd1ede2b087b719b231bc10481fb181205ec0a489ae8f6f30ec67992eb194209ec13e8c0919de037c1d1c64113f503961e192eb1942101420183f307e20adc12782e105da039466943058b0a42e2072cc3b070a07ec10181e1034a03942018409164e158467992eb19421ee467b867d170e1904673827d19dd03961c2856119e617b463780e5080a10243db81090746) (ReplayFast.packedGroup 6 0x358464b8d4b1b0612746ca8d6308e231842a68445136e037c6124d639ac2325c6a58d83094e36cc24e8d950a96118c238846f1ae631846d785eb0072163c6b88d630a7e1c2439c8d5105be43fa6b8c58f18c20adc6b88883218a1c246bbc4ff0cf935c601c90ea9ac715340ed8d5105be2b6a6b0c4bd095236cc69e8d829aaf1eb43d14d418f5a1e52663ccc718b2350424e8d4b18a9354e2a6854b0c92192c62a849b81ea126a6a0cc35198e12cc62c4d258bf2189a663ccc71a8230d2663cc610b1215346a9859f198e00fc0198c3917fe48c40b882e504e214046208c3d0d520c0c84b4cc79a9631546ab8d250f4e21e466384a30d524c1462e4d578b12153428086a9198e43ac43b4d539a9631542538c689a9715342a58d389a8b03cc8a44d41897a12a46348c551a7b19648be4d3981ea1252698c1db0a7d34062e88d0100f1348e6918c509a4b153409f817117fe4cfc03d8c5100a6348e8dc8c3c9a330bbc683c5a12461331e2c4854d25ea31448dc90ad187932763bc872299331c140d183be992b08b41cb9102992308ec11c82849913150c296866f113e466c35c4c85871a0dca640d24b0ba131e607c916a98ef3b8c67b4c7380b6097a633c2d9048d316e37c8514989f0fb417f4c47812602d2621c1990a3930fe1d7834e88af024c2f58456986f17b4165915498671bec39f4c198b5a174a606c36306992ff635292b48f7b0a7c0cf83b88abf03b419f855f048d1b96202840303b630322afc1850fb111b62368c371832001c01f85970dca310c61980e90f7a311c1aa88390fb2200c0c2833d0abe0984029805b17fa313c22084b318ad1ef625c84b3097a316c62b8c670da644ba372c6e518ee12e425e8d19187e348a372cc730dca1ef425c84b7094612b464a8c9d1912320464647bd98e61b943de84a9096612f463c8da91b4235fc6c78c818b361964367867e98f312f40748c730b2e00fc003823310721f6461f8db118f20a0461780530f1e025c2358d7698f3001c20384091a7a0d541818b228f7b32546488c3f193a12c4646800718f216d421f8c808dcb001c2d786e50f7a324463c8c3f193931e62cb803f000e08cc32688390fb2219c2f8846b19091ef600385af0b2e00fc25b84a3095a32746448c8d0cb21ef463c835510721f644018d068f7b165c01f86d30cfa44c43848c99058a331a372c597007e101c20180e9097212cc25e88390fb21f8440187bd0dca06940ee81091b52363c09f930d000e16bc6988d1386aa341e181825c8dcb165c01f88390fba43ec3ec880321761f8c202840307de001c2d78233056e0bcc3728db50bda0c0c3eb8293066e0972372c405080630fc1f98da50e1217b43724c7398fa31cc25c84bd1a0e30fc6894c7d85ce1582631c597048930fe202840303ba303639c83f288db30dc61f8c4b08da354c01f859718fa20e43ee90fb095212f46a28d570cb2318c67d92ff0ac230346a082b70ace4c948624c6398fa11b46a9803f0b2e20e43ec90bb000e08cc1628c631a823296181880097f3167c340446d807e165c41c87d917f233ec85d800704660ae4181880108da3502631c4b908d6352a61fcc37194a00fc2cb8c3b056e0b0416d8c3f0746318a652cc371832329268ec14b00f5343e006833e9a030c9412f4cbb8b2e00fc2154ca5994a31dc25c84711a3132a62f68618994b001c2028407080631ac65284a9097a12e42598ca906aa2d7c5b08ceb078a03245694ca99976165c01f8ca9199f0b6c61d4ccb87922b5a65dcbf91a263404683859f260532a66da8d391b0a365c68786590da632a46064cb78da619fa654c5670cfd329e369867c994b165c01f8c730ac22fe460682b7193217942b38577048e1f7487d90b70c324c9464e4c6b800e10142048cc2913b209444e4c37983230dc68e8ca9196e32bc6538c6b007a12a425e84b31976333c65f86590da619fc33e85830ace167c3848c0d199632941648cc78bda43fa661c39f198d329e2028cb7195e30646538c371a3a32a46618ca5073e001c2048cc786062c92661c047195e001c119856117f2303415b8ccb0bca159c2bb858f1a4a330c66786810cfe1c243688fdd0b5e331a692c75b0c9a194c6678cbb01ea460c34090f9022d330e00382330ec61d6c20384090cd21c5439f8b331fba095c5b74805867e20143eb4cb7983234746548c371a4a32ec2028403196e330c0ee83f30e72333c25e8c6b1ab703d48434d25895212742538c6b197e4c546674d1d986e10142018d1d1a4a356c65d84a918d6075c1f94d5b9a4a34742028403196e0fcc0ee8cc29a4b34946534d1d994e3474692ccaf000e0d542038403081a2d8268ecca71a3a32ec0038355080a101c2048403196e330c0ee83ef05ce2c8c1818ca4996f12e46358047196d347625384a3199e1ce46614d0b8ace4cda675c405080e100c5af8b61078e2a6a65bc1d7215532ce3ce883298470b8c2b04c19981e308c60c4c298bda1852611c8a1095212f460a8d8a983322846448c15094e327260ac405080e221a607c405080e4a02606c40508124ca25fcc405081217e499447e58126141422c40e58b164c22003c7e5000e03942c5842b10661f8c3f280070492039607287e5807e001a072c0e5000e090c3f0883117f210aa072c7e501ca001c15b82b919ce342a5fcc7e5000e)) (q (ReplayFast.packedGroup 6 0x35e62a685af0b5a35926b4c16f0229350e2928bf096232c6c2928b14849305bc0874037891211942449155048202b417c82fd04921f7487d87e10f620b3c01b858b08c62c446d38d112642037c6168445095a3662588c54b0c8242e430b8b17162217b42918d0889130bf4244858b006e43b41244c87834a02e2630c16f0225122601c8488961715342a593028913321c2448b0b18c2352c2538d869a531534355915b25ea16bc6b24c6188de3182585cc61190e12242378d4b05fa35d46c38ccd1b6e024c91982b7131630b4222849d1b31262e2c4879581be494a244cc8718c20bf498a8d4b1a521e5432084888f2b17ac049858505ae42e444187b1188e02e406f81a5183a023408944898c0e02b42a6854b0912334416b924f05fe2c2c2418b10891317ac04985850a960b5c85c887b110643ec86087b108b2311c05c80df034a14fc38485850a9a120c244848713161e547ee804f0b4e16bc2d69119182e09c466f4d299a961d642a681fd0a9635a465c8d790c82493c2108d43232e1034694827b1836037c981531598c2321c6a582d7262a129c6b4531585fa161498a82fd0b0a10aa98ac5eb01264c362a58833105a1ecc87d80b90c32069426353058b5e014c12f53039442120c50d52b58b16091a6b2cd65237233d2927c1db0a9636b2908c5f9056545f62d785ad19ff328c8dc8cb4990f3184643803905fa1624215882d21f611bc64d85eb19fd34c6908847e98c331846988c93190712dc64f4c718a9a16bc2d68c712372320a6d9cdb30d5a1aac6974db39b3e1acc69f4da382e645fa698cd3118c2352c6d18daf896e36326d1c4a31a61092601c82489b2b004c1594d8390661f8c1244d73a372112a6b3c2750895357e2a68cf92372359a24dc54d0a96126a698cc611b56352c68fc4a71b0134362a685af0b5a332667691b91abd318605682fd1a7a332468f80931a1a36042c4803908ee34c42158829106643043f18c6108b2121c24488670f1e16b46b98d5e98c3167c2f285f11a1231846628247056e0b6431387371a9935ce2a691b919da10f40298c209a6308c411a8cc518c23422686cd1f012602b423b8d73094634f46988589007234346a84d73812634f428285291a6216246b0c0391aa302e469bc7b3249d34c615b9233059e32f268fcd3d1ad2128c6b74d0d8a9614bc2998b0f0c4a2faa667c52d1745332669e8c930946322a64bc0f3069d31861729232987f168c5334c018cb630fa533c045215d0bf65338d3d1b06152c6b084a3192e368c17e8d510e7234c217ec2fd1992165c01f8db3199e36ba17eca671a7a360c24e8d950a9a0bf409f85010da634dc2518da31ac2325c3b0875903fa0814919804b056e045408980f3034a07640ed8d1f077a31846a8841f180236bc1728d0d073e4c72600c0390b1e10ac60088331a1a1ecc8aa80b9012635ca868c2210efe154c6dad19b0d7935c6079804b0229358e0ed811285fb0bf46d18d7105fa368c6a58d62984b0bb46d042fda2fa0bf46b985eb184a152c2388c61012600e46da853f034a358464b8d4b03b6360c6a8848305be434422c4db588e231846da873914cd36d638482fd1ae6024c8be858f0bd6181c61287610eb2354439f82df1a7a18646c18db510f545f66d78db394ce11bc6d18d3d1ae1299e6d98a671a96129c6c14a679b6612f464b44a585de42ba17ec54d0a960bf46c184a508c2008c24a44a585fa360c2bb917c85fb0bf42338c6085fb45545338c250ede1dac107820b0eb207f410287670a9602b42548c9708ca36bc17e92b51b464c0c98281e5094a0f9c18a930d0e2636cc2d1867d0d020e6437185710aee196c0b8846105164c4e00d914ea61b120c5e78bed26130c8c5aa44a5a46612946d9530594ce45542548c9708ca36bc17e92b51b464c0c0258c250ec21d64102854b260a354408b80f3078248141f953058e3206d42418ab8a607299c2548c9708ca4ad417e87610eb21d0c39e923307da3382974c58f21fd338610791550ed60c542d1804b0ede082c3ac87670a96045c011801d01e611842b78577229e19fc1cc8ce105154ad653384a9192e119417e92b503b64ba439c84a71b654ba62a5853ea56b36bc8aa8761040a35441df92b522aa343416580910bda152c29f81a5021600e405c8c010f66347c442834f216e196c6d952b5a2aa02b43b087590e7e36c617d923285fb45546868a670952325c2328daf0bda02b43b082051992164416e80371b620bf41df92b50e1243fa95acdaf05ba4ba46a880370a9614fc0d2810b18024ad47718d1ea5d335446d780ad0ec21d640fe82051b461d0c0f28719036a2a5a95acd511b5e1d843ac8db30e7e489638a8ae49b6300dc2328daf05ba16448aa8d0d012236c40d280b90f621f8412351558a9643ae054860308c136c62a584a3094e36c46d150ad81e63b8e32d834e9b6336cc6d6c7390a7d131e384853e88f7131c262847b08f24572533ca671b5a35ca533c46314cd36b66128db11b0636b46308a671dc611bc6d74ee3812600e42c785eb085620a46dad0c1090611626d8d17d1a96325c32c84bd1b6536b62388a669b53225435e4da58c5603448ae4da18b4644ca6c5c37507353616079811494cf368c2a58a690a42299a6bfc65b0d0130966128da31ac6352c6b8c4a31b05358e25c8c96984b) (q (ReplayFast.packedGroup 6 0x2d525adcb5b1a7a357a5adc4bd0b922d6a61ac3e50e81305e2f285eb013e338a605c0f3022d2fb621e8bec97ef075c9304bed99be4c2c1388cb4967716b42d78b3b16cf12f42548d5f1a7a2d525b2c82d21f618425adcd4b08212d562a68ce52372357259dc5c916752d4e2a68c172372302a59dc40f167600fc2ac88390fc220c42ac842a969f1b742804b438a9a348a5a0c8030f3d2cfe0238114967715348be4b11846a0aec6524b0b813a0ac24ccc59f266126463698da2922f0e6c354924c8a8313d45344507806e11cc663449b807e4c42208c037186a10442398c9a89130d8c1a5409f8a96027c2304411881e31b417e858b007e10ac41987e305a2091a207c48908e2122401b8c35081e31a417e8b1118a216b424d8cc718ca16146a58c550822076c932849f18b110466328c69122e354c6a58c550ec21d642a6854b189a1cfc8b78c4122aa314c2f582d51fba26642418990881f2c44628849b198e31946a58c5517ee0bf43b5820f0eb215340fe85410a9648cc927826f189a108418b82fb0c82465c5859155081e10441908c53169e2d445a985090a0e11ea588ccc718ca352c62a82fd0ed6083c3ac854d03fa152c8dc8b1118d2493c21083170c82465c585832116a2120c5a94b119a96129c62a49178a961c2438a853f03b6313224dc2fd04161d643b38c4909360dcc61e89170dba4cf463449179a9631542a6854b0fda31141aa8b670edf120c5b24613a17e21fa2d3c17122fd126e2a691b918a231246638c6505fa1d640fe910304e219042d685851a9631542a6854b17fe01548778871217e10c42d3849b1882465c5859155081a0c9c6298c4d0bd60b8448b88668b4f352c2428c54893708d42c292ea891300dc17e87610eb2153410284890b4e126c384873d0e86168c91982e122720adc9678c4118ca42b42f685850c823114309887b10fa200c3c9876f18922c4461e91b921e23142588c5af1a251dbe2c2913904de42e461e449b8b4e122401b82fd0ed61d84107875903fa08142a5849b0ede2d6c5f68c7105c6108418a83bf16222d54856826f1676369c67a8d551a223484181839f167e148c5a04b3b840a1d841df820f0ed60c5459d8d1b1a9a34246768641073e0c0c5a14b3b841e1dac18a854b0e32337459d8cfc98e3012c3ac81fd04a62d542108b1097db1dac3b0820f0eb2081417681d7227209bc18b83f707ea159c2b49205070e4524341802323d92d6e17e876b041e152c62e8c650e261c646348c4d24660b841378315188230f459dc3030c822d4c2918b568edf0bf43b5820f04161d9c3b7837316b631746328c49187a1c4c38c8c69189a48cc3f682e1188a0c5462083550606190459d4b5b8ece1d645ad8c710dc62fb40b88bf58192044a5adc04b0eb207f41298bf50eb207f45ad4c718eb207f41769103162219f45aa4bf5883e2c445aacdb716aa36aa5f6c76f05152d5638c8d588edf2d5433e87592466168c3b386e30d0215c432d84ff00961dbc3b5820f041607f410287670226045400e914f062a0b8c17081e496ab2d543ac81fd18d236dc6d587191ab20bb45adc1d722060fda5aac75903fa440c588cb550e261c5c6328b111aa92d5662e8da70e2a3534588c2ed03ae0fda560c34d0781126e2d38489006e0bf424d8b111582369c3208bac96231dac107875903fa152c5f6864118ca0bb41718421062a4c245e74ac19622190463284671a962c5224dc75900960bf43b3825309361b740fe875922062b043208db71a761ab4590832917b52b06560854b17da2c462908bf09583369c6d58d330c821ab45fa449b8096094c13792310ace15a424d8ac11a3e36aa560c20f0ed60c5c2a58b5516222b043208c6508ce2c52560cd4315812d56107876b062e152c5888b5522aa118404f8c651882190415f8b1e96ab1d640fe8477162a075c3208421163e28b41938bd8962b35d42828d8696232c545f6831f16a9169e6498489193631c464f87130ec21d6439e85a719360bf43b5820f0eb207f43208b1f145a0c9c18e8bd916b6440c1378316952f2c4454b4c71806e30d46d085a79926122464d8037186a0bf43b58761041e1d640fe82ed05c631fc3a1831508421c643208bd916b60c845164489806e19cc66340378912119401b42c7858e06d405c403789120bf469485a7006e455463a85850072340a01bc5a71926320c2d38c931a5200dc2d38c6d0b4612248aa8c750bda0b2c17e8c710b0a00e46bc90ff0c924c922d3c0370912169c2318cc51a96128c65e45a79a52122423185a69a0710ac2f682cb012200e49864ce1a496456a2d3d1550b4e34246a584a31a05169e17e8d4b24a6169c2f682cb0b0a00e46868d790c9233842518d8c99c3168c67086808b4f455417e876f0ed6083c10587670a96169c2d785ad1abe168c67086810aee196c230801b2232337c18a914e9af300e42f682cb046a158c7ee87ad0a664c7a686c23500960bf42a58d0d1b56168c67086810c9215dc2b184610f5a008c6bc5253896e347a85cc5af21dd34a617e85891a51338691987610eb21d0c1f68ce1022534a601c82fd091200dc694842a9af34c7c0d281169a5320ac3c988330f66326c666804b1af24554688854b0ba61aa46948db70b4648cc33f82b70aee4c7c23081a50046045a694c6a91a521ab46cc8da31a75) (ReplayFast.packedGroup 6 0x16c8148c68835b06d413a8de901be00b405d87b3106633f20d4c75f0eae168c137827b0e7e1c5c231851f0b062bdc6598dc71c5200e404981ad03522b820d6c5831aa906a66138c2b105220cc40187b3017202d40d681a901b60c9463480590fa221948e38ade996716bc6db4af79ce23e848528df28e2f159c2b2863906021c5c85c8cfd19664c12549c87d0ace1d7c3ab847108ce1d0c880864115262c7c1ce87150e322bdc7b285eb060a21ec44190bb100620c489d8cfd1e62379404e827505623c8c1808c69087a016c7ae4af78b4609bc13d8fb315ee38da880c75f0eae11c43a1846710fa172488085a51ed244648b4cf27050e45a4438916f087a3d828b7d2f50d5219f28b4c5672176200c5888f35013a0ac41808c69087a016c7b051198ace159413a8de919fa20a485d863906020c2c4008f34a203168c137827b15c211c438b8fc3217342e45724fc380a600cc67e88291066200c3d39305064a01e238bcfb51f621c5c572487d90fa2c047e150f18b5e159c2c185650c7210f41808f4d00b643be12f9029996610aa7e1ce991eae09ec8778e2308c6262c049902890fb160c3af875708e2119c3a190ef0c822c7c7e18f4f0bd60c14441887d10621e4c67e8de104ea3c7c7eec5af0ba13f0e2b385a304de09ec7ee908f0b5e014c8788fc3013a0ac4180825f0fd643fe4188cfca1e316bc18185ed04be440418250ef9eae40f42d184b720893f267e482d505a6398a7e4ce5905ae3d5a7e1cfc30e263f22862c5eb25d142e671e87171c694296049898aa11f3e5c3898f9c9fbb38943898e1e960319045704af799fa16bc6bc4a93963e2bdc54983c9237e2c026dbc0331b3333f4680c053105220cc41588030f4e1e4c6804d87864a17426bcd24b1aa535d63af83bb077a0c2c05282b09adb0c2c1574a9395264b2458f498b8072262a6b2c5892499157e329855e98f334f463c4d5fa5c2497a6aed15725b5356606b9272916b0b2c45a48b38afa22ca672c69d19c921262908848858f02441634d55807210aa644c7751911354e2c290ee9a9b4af495b4d4384364b1a69dc77924ed22c627588b091df086c4774a8b95022a2a01dc4eb007534a62c790c49a470b249914d2181ae423a67cc52923b1227e2a1889e98eb0b2c67c4137826e31d268fc031256932160978c849a371a7496f4d17879e4b42689c5392549344610d91dc900308d440048278f0a209a686c2eb253d340e081840e99e3152c8524b5396a633c267fc3f107ee065c1e04cfd8b12445267cc0910bda0a5267ad20b055933b60258ce983b6045a672c57f0afa04e4014843509bd338e85e811699bf14849234cdd8d4a49fa66bc5b70b721dc2666c22b259532262788c8886bf1a341af4cc7850616741454cb987c20a6464c4cb7813a026418a4cb58aaa4a1423f4ca58332146264dc6fd1935328e0ff81f703c1326e0cc848b0a72146264ac5fb08c131fe033821098eb09a41b94c71896e12f47894c698b5e097a4cfc23b084a171488248ef8a4a154a476c8ed11de160219ec4eb0679263e4c784ed133d3196279852f1e15314e54f810714c131461e38aa497c30f1c5504a8b950a2a2c54284e917c13136068862b08fd312604e82b2988b1d5c3af873c98831e1c36d4c3d8f163252616c22b083d305e095817a909313944478baf0aa1141e10d81ba890f086c0de433d8efe4aca04fc64d067900ee3bf822110924b12005c00b167617242c4803b006e103c20885071a96121c60b8c59198236646be8d17046200fc32991c90bca17ac04f8d6c982f172401d84111a96103c2c4849b182d2fb60eb809d05ce4982243c00b0b9200ec207841116a61fb41b18d4b090e2fb460dc49d1a552fb62e4800b0076103c2088d4b090e2fb460bc49d19792fb63598b958b122cec01f9214890f162424d8cc081cb196c33d400b8016121c5ca844501c92e562c485c9006600ec01b932d187103962e480e517fd2d6e1708314928b0ebc1b8400b9686002c01d85890a9a172420784111a9632f401f8839265e4c5c3548c1d02e21402005cb430016121c01d85890a9a17242088507199a00fc41c932f0fc21aa43d28501027e05c499f8c2c890f172424345a78efe4782005c5c90016121e01d840e80172d0c2e4803b094610440058033007e301c6628171090b0764089400b8b122cec2a585a716b642fc2428867001610c42418944890b15342a58485090e2e525adc8290855169e2c485e50bd6027c65c932f10721aa498b85a718352d4e59d820b0ece17245a98ce9007600dc2078411187a328c6a582310b1633945f6899106e61fb466b865316b6141c41c8cf50fb2305c4334bed894e33e25adc03d007e103c6514b5396a630f423884ad19d92d4e2e480e5806e00ee5a9803b01c92d4e2e48b5316b62d9e25e8cd096b72d6c25e826f19f12d6e08184bd096633e46cf8271169d2d4e2548b431a7a32f46728589007a12cc6be826f04e234ac0818c1d230e2d4a5aac5a3196d2d4e8bf81490d5245a25a7c7590a9a1d9c8c38b4e968717245a18b5316ce103a5a9c54d19fd2d0e5f68b53167617245ad8b551882357c6248c45095600dc2398b42989300c42c590ef05a221e43f192b4988b15346b24c418b9231045f68411188a09042a68d730b920a1a622c24113220a32620cb5b0952))))) (q (q (q (ReplayFast.packedGroup 6 0x12263af875704c612244ea4a158b3a168c3b287570dba28541ae909f1e7535d62d78d64942b1d5c2d1859d142a1d9436e8f651aea0d727b3c055205135d62318d750d5a384c74590a51ffd3d962d18a15198e36dc3ab9103045607d42b48c4507ea311c3af826306160f0423b834d21b2008c9698c949e7711140028db58d5a41e24c5c091131535d67578e3d214a4172659c32d13b928563ab85670aca012450a82711b6e440c640c1f903a6186c1888638942b1d5c2d180490ad2331c50a910303ea074c065802319020d34642c263188d3206024861b0b461d7c3ab83c109120fd250ac75f0eae273c131830b13aa1cf40ee80cb07de008c04d8ac093ab0c2c3af876b0eae1d941f883f7032e074c4ea908082a702dc6db8a15070e0e4c1ca827b04de0ddc0a98c46959f1bcc8d441a9864a2b3a0a9c5a3060206a41e18ad906ba28f44e88ad30a9204843378ae507d60f7c5488ad5020e054a623cac3064a274250acdb7072a09ec13784710b46311450a8c2b95ca2bde337835c958f075c0878a978046032a50ac5a30b063ed46598e3c93ab32041e049cf939e0c9419189d4939f2b1c19689ce891311c439e41a99f6a3abc71e80bb81be2b8a05bc75f0eae06a457b80b701760b5450a8f550b361cfc2448f650eae10745c34a158eae10743af85a30e7e3e44244c41d142902ee0d48af7016e02ec2f08488941336d42ab47ad82761c4e13183728913430c3ab80b7083a28247a3436384c6321205dc7570ebe168c39f8ae115ca1d5c2d187650b3a1b7405d841d0e2a282480d40bb883a2b942d1859d208615a430480bb065a42e205dd0430e2640ec2388e9708c6409c04980391856311c3d490c108b2140c2539183205902de05d859b0b463d5416a8ae10176168c2cd8f5505aa1d5c3d680b7072610848df81f506c639840898ebd035e2a421b1c75f0eae11c423387431ef2146c54b40b78176166c2d18f550b0602dc730836304ea10f47928f5f05aa3d9c4e843638b46166c73080391eaa0b542b485671bce0a1c06f8363091235b479d8f332642453469140b788e202ec3d6859b0b463d5416a875f0eae1d0c05b47ad8e121eb43f4c3950cf91eb62d1859b1eaa1c647bc85831aea09d421e8f251ebe11c473085b500b60b547b389d506460f5412f80030f5a1fa27b3c0390b6a016c19290ee9aeb168c2cd8f550e323de416a85831bce00cc23884631cc23d9c06f8d37188d02ee3af87570e7e35d487882d5017643fc58f40bb8ebe1d5c39f8d7521e20b541bb864301760e541c98421070e084c87f8b21149e2c6c57a84f71b5336a42ab50ff8e2a43fa05dcd7521e243fc38a80baa2031a3435e4da990ba1a346d440bb85aa1d7c3ab873f016f37cc58240038176000c05b50ff8bc23e02878cd75218717847aa50298066430a6bac75f0eae1cfc2b485670b061674137827b1aea0b5c16a82bf1d2e410c7cc8e211f8a00cc029809d189240a450a90f117b20c9c86150f185aa0b5c74b871308e240ea861c079211f445c88a4a1586520cac3078a149aeb1d7c3ab873f1aea48948478ae4a16b466c2ab508f84f6167471d8d750e3241ec2388fb31d5935d613d859d1c42410c84789df01be35d474b508fa0861c4c4e8903b01be11c474b4d7588e212dc81d4c2ba08612f47794af7835235d485a8c2b211e1d5c20e875f0e7e167480c840d15ae3cc457b50b98cde2c0a85ac59b0b463dfa615c1a91aea30ac847c5e11efd40a63af8757084246fc1c381f5019647f41de4c2b8ebe1d5c39f859d04a230ac16982bb15ee3aac7ec8329065627cc8df861a9857167413d8e3904a22b846db8757084246fc615861b1f873aac7d9c0df13a130ae0fa875f0eae0efc6154fb190be3e8644486469aeb41042ce8f56835335d40d48b010eae190420e8f91970e3d9619389fa9c6b175487f88769aeb06a42e485671c6a35d42d18f571f920aec79a809d05620c2c1424d759c6a06a43ab875f0e7e10746ba8af71ebb0ca4798c32b13e535d62e487650eae1b746ba4e3583521d5c20e8e299b6e2b826f9c32d13bd379618586389b6f2b5c6c3c32d13a135d6822933d1fd90d8e2b485670aca1d7c6ba8363069a00740cd826d06160efa640c0f7069930ae5728ad507920f3c56b91bf15212b8e0198a9380a64c145a0807890fb1574182430d8ba221c443b8803106242d421541a98b9215ac2b3876d0ebe1dac0d4887d05ae0b5415f8a931f923cac238809d18921694158830b061a0a1c78f8041036e43c40cb803d077a3ad40e68ae29527160c2d1826f04f630ac2388a92985739ac6598dc0952719042c184671526160c6598e25184f12dc70f4a939bde423c7c88cfd0bd62d9243ec1a90b92159c3af875710fa3f247ab847108ce0aec3a185a51ed23cd404e82b1061645a243ec3770b061d7c3ab85a304de09ec39f887d05a62bdc61384711525309e7388fc31b8d2bde5d683d307ae2a9c8df8b86952709ec2d1826f15263f0c71e84b71c692a4e7da84b71f6121f68618cb31c4506a658081a88e2f00e40d6cc81085506a6549887d0b92160c0d48e63035a118c7b480930072446479382870b5e10f47b0805b085620a4419882b10061ecc3c98c691b0e02d20d6ca9310fa06a473185c91ef606b479382871cc6159c2c18565007218e421e83011ec2) (ReplayFast.packedGroup 6 0x27ba731c5670aca1db43b2830b1ada0ebc98982b09a9b3d747c84a2194423a2c15e8fbc945b3a3416b901c94430b5c15f8e74891305dc05b84890bc2331c3ab9103045607d42b485670aca1d7c14685a30092445c2388c4507ea0f0482e82630c7127a679d887f86560c7c4f047c386ba2dac1be8a6a891305dc05b85e1198e15a42b38565051a168c244863883bb42e4731417782ee111c0bb827504f6039c2b38565087a11140ee8f690f8618e402d8d4d0b5a3a942c1830104be1fac401883710e221fc27385d283bb02dc0bb827b01ce1114045808d087a09d42b3856503ba0e5488b8ddd0c721d941888207122f137c54541dd81ce0774328cf5d13d1077605b817704f6039c0468445011610f413a856b0ace1c4c7ff81dd073628b466e8c49151637720eec27b04ea02342d283011eba1c4c2c1875f0d520e3c328867703ba119c28d8a211e463de42d79097122d445e62483dd0c3543fe0ca819f07e93da672d82d71ec11f0e79382d71ca5194613d87570eca1f0c32886da9e6714dc39e4bc394f613cc5e94a1183460f024f1d11700fd194633b83f682ef17840738651016e05dc4f189fa93ab13dc4de4177816e039c32889e302ee1d5c4ea9205072a0a1c508830b218637724eac651016e039c4f18177050e27a413183270ad22f442d2844b085a2f0c1cc867714f227542798ea493c717844f14ddd9eea0afc79749e382ee1d5c187828713c648141ca831f065637744f589ad09ee279a6eec32b0616377487f8ac71d7a052c4dd84f1137d3af675e86411d7d278e187831f06560ca44f18263061643fc2b48a0f0b4a275433b84f114250c3e7b986411ee905de0bb89fb02ee110c2d283270da63da20bbc32b063e110c4f082870b4a1b4c89785690eda1d5c131830b061e43fc0bb9205158e3ccc7bd8c7989723afa0bbc6d3073605dc0b984fb18f245c288cc053205143fe6a686411cc73cd415e8e629e67190415f8f32a14b035485250f58b5e4c143a385d09bbb37a415f8ddca1730b5c15f8e54900f1e0410f8806913b104c44e86bc9e4b2e1c44c8ba48ca33c944fd80e71e4a167485c844b085a168c3b287570db60c9c5e192050ca2430e86190f1974a43be27b8a6aa1872fbc2798a8c8ca31d5c3b286db0ca12f0e193862917862f5c2788bd0a1733c944fd80e71e4a42e41938f6989c619462c180eb86ee1d5c3148b8706ba25345d28b8f240a0e1c2a182250efe03445358b6b250e155c7b483ff02421a3442e885910121e6443592c106be03ac2f78650a1730e547c84fa18d1a32227b4c35d174a2e3c3bf82251ed12f0e1938bd117862f5c11280d10efe3da623f92850aad1c4e100871306213d7e0d1819907e93cee50889fa96970ec41a74a2d945a081c9454a2d8eda1dac3b2821125120dd2510cb4b064e28842938a2c96972f342938bd894230c7459749e99696284418d89e89e4b0ddc07387571e4a3cec902838706560c7c549c9ef135e27e41ae81210d1a4ac43c184f70442155c42e87c1101222540ab92c10d7a00bc5494f3b9eba039a792c32b06520e544f94df189ee169a44bcc711e35210e27b8b168f871b4c2d241538efe088427b855681cf2b840a988430bc21d5c3b287c31b6e440c10981f7045a0a34222843d0dc6137c44b86411ee6039c4c54de7949213ac52248979efe3dd4359898a9087054c4218896960313dc2778b0890871784421498b949a2c642768b0c9087311c421843d088a0c041ca827506ba2c043208f731ebe3c9402d85b513152c0621e84451efe3dd47b08f270b96016c4c5c25f0fd620dc27384309087159c2b28639072a0a1c18588430c823ccc2f68de70b4a262c33e4ac7808e2b1a4e7c7eb106e21fa44bc153112e02da4c5c7091efe242601992e89133089c79d4897939e0c0444b8275050202347e188990c823c9421e84451ebe3dcc2da805b04be1fac41b84e910fd22667bf8f270b5e10f42228f611eea016c63487eb100620dc438887f09de456a44bc5e1139e0c04143830b112e19046f38f330bda160c019842b25d220a438490bb07e20e741494897939e210e143830b1efe37a479a91191ed2119c4c58e62900f4b0497184128f873d243208f468e270ecc052920a8c870ecc159415382a62b822f4c21f1131054e58081530b3a168c3ab87650bd21b746db9103042607dc116835d01cf190c3148765188e28f407387131f41039e4e88ad901a22b7c27b89090b064034073844515a6098c66345e982a62c046db838707260e5413d826f06ee16741ae87c31be228f411985830c8618a44e88ad3043a2b6406885e88f870e4c51e8377072a0e1c1ae85830c8618a448489d115a603740708ad90bd313d4073c54902421a341ff86bd112e226c44887c3108607cc403886b02ae3134073835f0bd2194632885b5074a2012852c09d06213ffe0fc81d30c360c427e1ca41065a26aa642c3df069d2c065808152913313dc79d4153816e054c57088990b3a168c3b287570dba40646db9103240a07dc7d08c8506e53e861ae8a3d06fa2b4a71cd0bb10012266570859d04f638e41288fc306ee18a46db839507260e1c5638f1906ba1df47ff8fa1113141761a5834d07ba2a5a7ffca3d15a6052c880415382a62b827b2d1b321ea209a79dc785244e209a50ad16700f1054e05b81531429)) (q (ReplayFast.packedGroup 6 0x231a949c23d047608fc94952eb847608e414152e38916199a96fc2250aad4b262b885770c71241e1908906a19b048434690cca58f062c3cc525d95220f1c56a519b8ebe1d941a1925d06e9142e2858ae095d3088493f919b15d10eae40b83aa95d313dc3bf8ae8a4db07d4210526ba59229342798b18a387470c2a9525d83fe0f02924c2211911491e2f98626a42b08ec11f836ea3c3466c35d51dda15e0a32285c50b10fd36de3ba866f0d71142e2858ae082ab14bc08385512386055256cc13b15b22ff2586c49d1e0d2bce78786411e192b663328374948709940374a3f84c60e3c5a5491b87321d5c3b2891a923b098c1c7828a9237178c96349138e7e242e23787408f5b10a421284d88a17142c6db46bf847e10a433285808a171d5c31a8637016e1d9435f850b25860e540fa822b083a1eb448985e323ba1b8c33a83f522821114185828a8f5b1d5c9028783147a0e543ab87651216138c3d6490b90a62bac3ab8395083a0f0c961822b0426155c42e885b0f821f1c4e88a91248e4972285cadf0d7e214c3ab92050c52150c3c1890b161a2934583898b15e6048c11083ff0d26155c42e8859109a21ac265848113ba150c3af862901a24a1c3cc844d0a16061c28e8b1292171e0c35f88530eae4814180891b1216247248dc5430ebe18a45218a3f135629141ff81290d1a089406884eb0aae4a1c42e8859089a213443587990996142c0c384810a3a291a485c7830d7e214c3ab92050ff608842ab885d112a242c90a8ad2921708843c1855710ba225442986350c6e0c0405b837715a61a3440586b923922434485866924da1602429c38724d6098c42946bf8d7e0e543ab876509f21eb62f186e28d7f0d743548adf12361d943d683010eae481435f491d89ee247235fc77d2592247452189ab23c21afa48ec77d0442155c42e8859112a20fc48e8ad9242b0df4574c80b256249248804ad986ee2b646268a92923b274c6268ae89237130418091c90eca1eb43ab9205147a1df490a4915923624742c04913922624542c047ad870e1eb296dc37b220149b634981290ebe1d94426880924d947162798221020e47148cc52d18de6064428752cfa48e28f2965c13909bd49b6265926d09020cd433352c989ea13c4524474b8cb219fa35fcf691bba4664110852d1462448c52746bb8d7e1d2c35d525d8a5e49740aa52c789fe1b8a95ec19903c14ade337871ca56b023414652b38436271a952c5370a35121e2438550a2df137c8b784d8a53f02841585023820e2a627cec2210242497a3a3d02320863e7448b874725e90ea637783a8a483490496e45e986fe17a2947c77902b5428656b837f1479077685081dc9a770884644866f0e9a34ea945c9ad063626d20aec10702b947a629d91e89a83350405c489391261ae2866d0cd0d714a261bb828ca4ff13dc93bc77f0aad49ce1ae92b115a5499e8858550a4bf47142a8525381be29b2926c13b06e932769208c9c816f288405b8757240902de05b924d14d5493e09484caa49b49341958a210eae481405b89aea49b1d5c5109205016e28f2925c107154d491e0838a90a1e32c641be8aee816f311c923813f1442102c05b85a10b32167c2c1924b174a2dac8ee81210f860d7487892ab01d601c4146524b8602491c51080b70b4216642cf91dd249627e41958adea4970d743be813f24960cac85c8a92a4972b4c90a920da41a4ac28d2d1a50aa9491e9238c4790fe3cec570487f90fe311a923c0b70b3228842d0838704c60a1279bcf37057a3992913d10b0aa548960838a9aa42b2b7c4058ad2890f442c24340eb81d627ea8fed1fd1cae0ae473a51fd859e0af479451ed974a4ac45b551e1a50a31328eec7570eca0e5436e51d9863e0cac4f54acba3b20cac1928acaa3b3279c18f89daa393273c48b51a98ef214b42a95197937a0c9c53c51878906132a8bec2cd05a639728b7c135093145ae090815aa2d307bc452515982420d7a714c51b0a2a06748b54a2194423e44714514d8f0a456441350a9951228e48f08a86a0bb1dfc4054893911a224a405c22110153da63c185569ebf04840ab4ddd8f06153a405d2c109ee202a2b6c651268d02de2b680b69adb285462f4cf7a4ce055a60bc56d0ad6305a640c1a303361262639c803122d2d2e09d8372950b00fc41c40b7950a02da580c3e50e852a162c1849a94433d747144945a152038a48bc5b518e51fee580898a891303ec5a541ed8ff61f6c12341eb831a1f3494741c187d62a420dfcf5f0a3505760df81eb038105660ae81ed02b105de0ed8476801f062400740e78a62344488581c0816f1d5c05b80e702ee122482e910303ee288448b81dd1ed2159c2b2876500c20c2c6b6894504d9245e5108757220607dc90285670eca010488b85e1087a111437189171bb928863ab910303ee48143b285a30b3a011413886dd06e6320485c843d088a001426f8a2119ee0cac5428beea1733c8c19587c299031d5c88185670aca320282ecd4d01cd3da62f082849cc70ca41958a12944328b484f86ab05ae3a22244c17701ce02dc2b385650eae1d942448d4d220607dc1168cc7144216740ee830b1ada0ac41d7801b06e209b2510ccc70eae1d9414685a30dba398c5108f690f86098c79d4fff96b20c745154f6986560c7c791826313c13c8e1ae89af06fa) (q (ReplayFast.packedGroup 6 0x84c5298b4680df28341bb83871e42286c3ab80eb199a0d74037875f101524861f48b589017089493f885d101221642a1800f165e2dac5538401019e04845dd91590f320bb4171833503160eec5bc400f844a49fc42e88951012216427b877f0a860c944908a9916460ffc09092b11016456488092d501ba01cc03a930501d21e6400787ea9e4303ac506835d135e0e1c1bb8da98eae33343bf89c5169227ba679c28d050a01849904c77911a1c6a5e3c6250e852eee3bf920d10152ece238912496b318948924b5184421544985925e969304848e24945928a1552037cb490f462d243ab806f141a440c10980eb083a0fa41ed83c3240a3334056835d14a71dfc50d84f714a62eb45bc9227154d294e1928a99164a294c5994b498eae01bc506920513f202b43ab80eb199a10741ed83e92206084c1ae83c3168f1dfc4d789c513e227fc27b922694131dfc34584eb141103fe07f8498965b0d744f9837f135d29c61bd8b2294af27cc1ae837b13dd2956435870b0d69294e298937280df110c0374a1b94d6284e1928a50941b1ee4191c32313c11ee63dc8a03865a27961928b26937b27bc4e292b913fd26c61968b6a935b1d7c3ab90e880df03ac06485b700de17cc31c47a3965a0c945d24145828a26c44f2432393f60c8c4f9414594060c941908bc680df0514037876d07261e8c278889c8edb15d43b684f1135a0cb44de4a03968e0cb45a8476d89e21db451249b1941a0c8c50d49ad97a20c845ab45758aea26b45eb832116b126b684591768aeb15d4515406f828a0ddc2e4806f070e0e4c3d1889d0efe26b4112855710ba22548808a71064a294a4d6c77f135226c410d8da8913b2a3452d8325137d1ff63fe8cf3136a0c8c4d6406f8eca01bc1c683770b9210ec93c835d113a279e9978bd1141e26f61928b48913b1dfc44e82250aae217444a86bd22021a2c5dd832d176522763bf889d113621842ab82272565227635e91010d16280a037c8cf0bc2051413e837701d61e8c0378a350efe1ff42ab8865104a4d9c17b83c3082626d41928a548ffb29e44de832114b11e8e52b8a89064a26ea3b6c9e70646283a2bad08b142505160a280eb0182031c3b2843b0aea4b2a0a2c13f05022a2c0a2432f827e31da0a2c145081609f413b83770eda03ac17b83c3027e0adc21d8f210f46044c3fe924b06ba4c3419287fd1f3e00bc197476d8eae1db43b5875f19ae17f431c414584fa178409f80eb119e4d9c17b814507e6178423892c90cfe31120a2c0eb0bc2233c13b813f26ce0e6c117932b018e09f417b83c30b920ddc15b876508760d742ba8f21214e1e8c9b08341021e1ff4629924b028a00bc196889ca6571d7c995819f06ca0f029b3c39b0eae1db43b5875f19ae1d9411e85fd013a4d7c2c0834326ce07fc9b0489d80f20cbc2f4889d0d1628629bac71907b14dce0c58486a6e30efc1a752418a6249022bdc27b04e20dca2bac5750af618e29b7c781082523be1fe88eea6db2e045b8888f17054dae32d834ca6d34cc45c3489d8f022272913c18b244d4d9e3af82e7077a4d7a9b2c58f22314d8e807864120193e7e03c8031005e3ae27b3c58f1ecd1ff678787fd1d713c866f18e310ffb164466a47a380aa014c7cf432f8f46092c3fe87db065e090c79783031e412eee345868d177528d6113821b044228d29b0c2771b154d7e2fe82b4a6bb14a45e5535980460d3a037d3591519007e00f801b002209a4853806ea6b7453c145535994f60c8c52d48b3826e22ca965c7ad25954d4e49f835d06fe238a9a8c5af1f3d4d2e53b8215155d4d2612785a4a68f08f411c82f8a68b454c2de844a81cf086c07353439f422a6a763c3031d8d4cf62c79028a6632a9c1e38b78a6431db43af876b0eae4c82997cba506462cb2996c65b22694cae3b6876b2653026c04c8210a64b004400980d8a64702941084f9189f649e2075c50b01d60c9c19489fa81d7142c3ab80eb240a3cc4285875701d648147c853218b8609b298ec4fb220d4c5e528831f14d54c5607a810ea62709b4142531180460442945d28b063a0c9c52a4b4d8b1240a24f5d31113d60c9c5a65311863a0c6c5094f3b89e614bc92f4acf96662c8c95c8a9891df150c56788ee9d630df4591487f9d620afc75f40eb90fe03ac79d850aa44f14c49138d42a61b2a643be8a7f165921fe075887ea617216c0f787c70371482e00d80d72415161e5e88327144903ae2c380eb17494c0e5b58aa7175a4ae63ba92b8a5770b441678e4ea573085427a81070cde43328d3c32b13f143be10d818b1ed244441d3509b8092186a7ded09b05aa0aec7de509b9f6e0afc7f64e7ba13639ea76bd2bb25712ba616882b91dad29fe8e281ef020e469a075c35d0b0e03ac981850b0ebe1d5c314877f26162ba44de8a7114fe0c9c3468a79220610740fa822b078628e405790ef25be4a1c2d3885d089a2a1c426851d0902122c9278a8295d34c2c2c380eb0a1642e45748b6aa617161c28588531f212a4e1be8ae88b0f161c28590b90b0e2a4c28545878a16214c7ae40eb86ba4c2c1cd930d13f64c349858a6b09ee0894205877f06ee49fc42e889516d61a3488086b90b0e03aa986c50b26160ddc549c32b06022a4a985c8530a163d747c8850aa607142c05b930322ae142c984c95106562322981c94f0656) (ReplayFast.packedGroup 6 0x30842ce923114051dae6848d6f1876331413f8c210066163c2f59115106620b43d390fb0ed6280e6498cc91876331413e807b029234ca3b5c58f1876331413f8c21199216743b5820f0eb207f491882b704e609f430a9029062e440c5014d099876331413f8c210066455423384651a1231746d380910b1e0b2c3ca4d91888636428c4cd3d1b0135b611991889a3f037c6b64c3b8b2e00fc68f8c3aa4a312f42538c931a963602916d251222933262a6805300aa332268fcd1f059e317268fc47305a2369a64ec779193930662c58d1f245a30629e0c531043649d266fc52119be2ebc44753bf8a4e223a9dec1f72205214634c84d89097214442553bb881218dc3b853b18086045a0d0c1a127614ee6098822902f94ede27c867e8f9b1f3438e53b58cae1964652441f8346481c24b841ea767068c20fc70507790e5e1cb822d083d498e299926311394ec60ce80289043208420952078346481a9d7c5430a922e3228ac5370a294eb637e87010b014c4600993108b7316e434e8580a757012406553a983b249829d3c2c518c54e9635985d4a61b14f498653a38f1210729d0c2e525390a46169839f06060a429cfc5eb08b14d360168078a52b16bc0298829269a200c94a539d84fe1674918827d03014e6e27e937c8fef08d43fb514d844e453279bc4070d361dc273ecf37059e0ae473e508da11a09b2948c3b525214e6632f834aa72f15a4353539595ee255232ec6610cba1dc29c9c69d0ee219842704f6d894e3db29c8c4b7097a3aea0f6c1ed0661228e3ba86ef16f6228c38e538f8cae19543b8538d8da244ba9c5c5a30d0134be37685270e3534b66978d2d04214e2634b86950b014e1e131925705ca0a122eec39123dd0d8e34d83628baf175c2ee53858df21bd43ae84f9188219dc8b7843322094b7e3c192de8bbb177488253838e7607829c0c67518814dfe0f080ad08d94df634c84de80ff124428e407d80fe000403e537b8bee11829bcc5c10ee14dde89f81e0a6e704340858409236e08440ca9212a6cf0cb44a84a438102290a9b0c38d21254c6698c931ea697189c23b5345825e05ea99bc59f266e189a997c659092528ae515832716394cae5818e6317ad4c562b2856f0c4d332e56a8ccb15c94c361f686250e894c0e624930305654c2e2fa8626a60b03240f3400b80160bf2981c0a503c933be67782429adb015432085851ad92f663c1877917b12ab6297852115592ade2978521156d4a662c48d54a41b163c6aa48b18a4222c26f2c5fd1bc947fe2cb920ca34707648d14a3f8d3628fa8acc37d22b12b663528ad8a3d318cc8ff51538df247a25a5c6a51695346e09a8d1a9a271c04689480587ca4a6223dc54908f508de11b88049bcf28dc8a9498b946e4d123fdc98b0ff6379a96ac77f0aa5291627284f314894b1e8d784b3093a3c22309c6131051126e2cb849aa0db41b42548f1a8fef17c43fb88009f631e0c7d88554a5732ff42804de58b7e379279dc21b020e3cea717c4b7094638ba8c4c05b231149fe1818ae2a4bf3bac2538ee0a44f162c83f520d8b1e16247bf5009897a12a480451e5a3ca37442538ddaa3cb12f42548e2ea347011c98a44878436121a3d0c0530f4145de75c81491e851e8601887a11071449e095818293c7445401989e281ff199407f4d838066360c67e51119bea0b146ef4a3583ba142a10cc219146943a610d93729f3f0df48664bc3978613d47cf4a35946a4d2a07cc0f90929422e2538f02969b01545a64f9f89e229da5d8c18d03162ec2632c10718c936a610a91a299e71a2c2644a37884a112a10cca35043e086451b4bc781ea199a5ddcd1122222dea5a4c24d010e0a32567c5bd0c710cf63bf84eb216a0cf2529c08d0515286e0ff8207015604aa007c757001e48145064a07849a0bfa4e6c08d05050e9e19a83a6937b19bc278852d24e91ee68868bfc8647016c130400f8eae03ac0078ccd0f720c8a3d1c3ed0ebe1d5c29e8bc68647003c0758757199a0c8a007c0eb056e1d5c3b2800f141a0e1c20e910307b60fa410981f706e20cd44e68a1b0f462a641928aa68f470d743d18bad174a2de44a6863100dd1e8e1928b330f4626f459249cd935e27141ae89f113fe27e44decd17222201ba44ec53323c901be3ba84f7224d003e075800f141a0fa4037835d143622745b583251645227644e837d260522761be8ace80df26bc1ae8f231379003e3ab800f06ee10748a5400f913a1e8c44e8a1b113a0d7403789cd0eae10840fa80eb0ebe281c17283bf044a49fc42c8543001e2dac5538b2f16f20ffc09080cf258d281e075822524fe217444a880910b21d5c21081f509ee1dfc2a1875f001e2dac5538b2f07fe1a3409092b122b2033c35c92d501be0cd43cc8669077a069c4d68a52939b1ee444ec9f9113a03ac79189cd06452276791889c80df281c3d18a0700de0d7450d8cf306ee2eec0078b6a940f27e4075806f19e60ddc50389cd06b9281e037839b19e501be03780eb05fe17cc2db8638939b36a44d7489d913a28ac5138a07139a1e0c5a44435886a1382790c28d06d20a1a5a3c7a313f101be0378b46959f0c94567406f80de1e8a5acd1c91f692d1e03789f89017093c146406f8eae01bc90287b900de1d5c902832280df0d7405680eb0eae2834666806f083a440c1e183db07d2)))) (q (q (ReplayFast.packedGroup 6 0x1904838400d8212003468a8c15114246bc6ce400d801a365c02b8059015a042412b8d491a6a34141cf824284af10140fd820308060bbc1f7938307e1090e0848c8d00b202b420281fb040635240ef8c5c821300346cb80571a6a34140038405081234646078d491986345202cc00d1b2e015c3398c5680af00346cb805700b2315c12b846c80b300346cb80571842341402c8737197e00fc202840305860fcc0d293190485015e0068d971a92015c237810880af096465f80571a2a35240068d9700b2167c01f85970812315c6868d05073e0b042af8d7b04b719643404259997e015c68a8d4900b200fc2cb800d1b2e102438487350212315c2368d0d107234143ef839f0582206c2af83d91af606946ad41099b1e32fc02c803f0b2e1d8c10182d9048e128c25c87e11af632343d892e7058e146c97f8d0480b3367465f80571a2a00346cb8007080a102402c810918ae343468282571986352212bc40508060bcc1c24109801a365c2028403096e363c12b81091a91095e2538d7b01ea015c68a803f001a365c202840905b2319c3ec87e121761ec412b8d050bf20ad4009808f190e045a12bc291000d04260ed92f680b312f46464057914235ec60a84a71b3900362028407001a367402b88871a29015e0068d9d00ae341402c8109197e30946358d488213042485d87d900ae4e9c682410980b2015c682800d1b3a042465f85a3278617b400382c9073e0c0c149410980b202b402b8d050b1e090401f82c508da091c3ef881b021206940eb81d91a92363c1cf93748213015c68282c50b1e00fc12387dd21f60164056824108da00346ce8ca9058a1c2412b8d49073e1c642af913b1b1e35ec6b5851325cd016662b8059197e027e01c858f21da42ca02ccc570072015c682800d1b3a163c303809f034a01646a481af1b62323202cc2cb000e101420183f30e1232a402c887a813f0b2c003931f0f52016685d830318e9015e0068d9d0b1e001c1048405041a07ec10184070ed2102497e8d6b0bd6015c6a4809f00b2069412d8c5703be0b7c0498109017232fc3d490c108b2140c12c92e71a5a13746bd83550edd096e204840525fa35ac0568c230ac232fc23682b719b64d5204fc039007e315c6118cbe80b3015c6a48409080a4bf46b5800d1b3a163c0038209041a07ec1018059013e315c0848cbf04b234b41aa8cea84b3001c13d8c1f028f014c06f90288213024c16f85eb2166479c3ec87e121821ec422c80b90a060f3c973855f1af5027e02b8d490812101497e8d6b1846158465f82b719b611c46c7405980ae3524204840525fa35ac6468059015a308c23640598b1e315c16f8093035e354202bc409080a4bf40068d9d0c0e31f402b82570e7211da02bc00d1b3a102420292fd1ad6001c63e8c57013e32342c78259095235ec32c803907862fec104820d07f207ec1018403034a078439c825b1a5a0d5419d8057056e0fc202bc35501d2024c01c85eb0b1e08cc05c87a90f5e1ecc0c290c110ce1e3c3dd8813110a0ce422c84570de2193c02c8057021234a40c88633028e0e0c8ae425b8e721014201938d1b260fc433e938b056e1aa465f85cf048d0966204840525fa027c64680e918fa315c1e1800d1b3a181c00384770e7216c412d8259067516c6204840525fa35ac04980390b1e001c11991da8677147c20284070812100c59a8b3d166e1bbc59c822724e9095e202840307e5027e0068d9d0ec6080c372851b1b1e4b9c2518d7a801b163c003823317f610141fc8409094e35ec4508d150c9a348c65f803f067635240068d0525fa31f46b58c570bd6024c85982dd23ce1f643f0870b0e1e430443387b108ae16d42d985b1016a0344698400d9a4632fc01f84bd191a12dc6c784a71af603d44508d150c9a163c00382330bda0b1412387d9217606144338257013e0034181829484af001c12b8c7521890cee6918cbf007e129c6bd88a11a2a1934334858f0c0e001c1198763080a1d6c20483c30e2a0b6c3cd873f0fb21f740c290fb1a5235ac97f8d050bda0e7c19d886704ae2d12691c4a71af612f464680f5096e363c69190c5a60e315a691c4bd191a12dc6c784a71af603d46768d490e2a228468a858f05be43146b592ff1a0a32a441e8d22a18b12f464684b71b1e129c6bd80f519da352416f80390e2a43129e1d1391a914c8e1f48420a473153491c53038b420a3209dc13b0d4a098c1ba51c1a17a045408b81632381319e2ca8c66a58b4254848822925524c0a252c59f0949497e1ff81210fa112be92f84bb095e3dda92fcf7d096a3dc28fcc705240e068c8fc525187d24e8a8c4c5650ae21a028aac2cb1f7d418e15680a126450cee326839f067540261c5869b0dc536ae804925e9b4f03fc5fe4d9189064b126c0ceab0d5a3aba6b7c5d90bbe16022c9c58f0b12164c83f4d33893a12c47504d098b12164c83b4cc98d360dc2662cb8903bd324e046818087071dec3ba838298bb06bc54e4c3b806a06bc05c4c2185d20e8a586d0bd0086338c08a81c721ad280e5018f0f0952418a501c4b316191e5610f822313751dae61d8cc50ed6103c92884a9231236aa3b5c76b1b4e34246b78c3b198a19cc62e80930f2a164c6d58d3d1b0212746c84795987633143398c5d04fe3084019911510661e9c50182b70f29280e61d8cc504fe) (ReplayFast.packedGroup 6 0x235628f85310a462352475c3ff0802249a473c4e3258d2276298821b0ef2139467c8baf0aa508d647186ef0eea062c10a8955272a498a094c93f046a04a444e88fb11922544115851f22464b0c4aa835d0d1a43cc3bb89410c5615245d5893b12964b9442c91c6916b0f746bd489d913a24fa456c34f066d077611592c2825324fc11a81dd0252227642989368c5f02b40de41298252239c5d588c912aa18bc49d47c58bc628da317c12107fe085c0c583cf1282152406887990f8a2272094c8c9025203444a0412991ce2eac464851f0252238c2be8027069e24dc19bc22d071204bc659837082530cdc5d58129031624ea19bc5430a922602094cbab042e23ac43288e3187a0cdc09488f51a22252a19bc3ff0f3207cc3e288171276255445683ff06021bbc1e781bd16f6345c19b894106ba1dd43468e63219221bc31788b491d70ffc10b87d1023604a44754b518eca0c4a4b8ced5128523d647c8ed5132523ae4718425085248143aa84e11285239e984890c83d725544a387770c1e0f5c0f541dd834a24fc11a80250032239c065890d0afa009c2b580250af20064429834d215e43b4159846f03b9239e49f878907d210840fb925106ee1e6c5d582351192085c28f8425085214dc475854901a2239c4b888f307fa062c08388f519ee138c27484db131123d621284290242048c478c96317fa2622473c8f116a2239a478c3fd0a92085c2be856b0af215cc212842916a223c447a88490de61e0c31591c711da2164270868510d52d461bb8217020e13cc2a88b5110ba1f0406f815891d71094214896b130225fc4758849020e13cc4be8f9d17fa256a8b3c8cb17fa234a488c77f02a6153c45f84eb1daa234a11ac23511912356460890711a908d649f8911046926968b389a10f0626928b3c77d0efe2672866d091062d316e11583eb22d9247e0eb84769223316c1159123258643349ca857d0ad6448c11592c30cf2241c48f841b03ae244248fc57d0ad6448c11592c30cf2241c013801907260454488c429232a459c48f85271221459e1958950a19b448c2b58579084e4d2a62dc02700320f9c12c8115260908d649f80250032433406588fb175602b44a5893b046a459c292895518b6251a8b3c18b0a86214c10b9167078609648c7855510ca24dc4a088e301a2497a8c7c7730efe10741ca835ca2cf062c8f18950846b062c15b90c5079e34445dd91e3046a18c262dc4270852316a866d0cd12a145563188d10a19b109c866847721e618944aa50f386562432876c78907be49b48b950cd8ad615e421387092696109c23b8607218a2eac3bb88fb042e252c2aa885b111a398c49d50c58a6614b448050b39d52037c71b507185320bea837c13109b5419e34c87aca0bf40b4251903a9dab1094214813109f6136a731c3cf25b9145621384290df214526dac539120d36c60ff81f703c536762148d929b2f419c2548f129b27417c25390729b1f032423b4907833249ba18dc90711860c6c4624907864e241a6bdc8d9237d108e771910d01f604621c5c38b0d360dc40fb84229ad719842494d698cde13d4866480d872248f2037c22100de20348ac4d5b90b220541d44d5184524aa26a4c3d525f1220644092f89a6b08a495e4d33879226f2698c6411f01348e5bc8b87175a0f248a64d1f8b3e323268ac65d0931343e97e84769a0b0f848c74ceba1ae0782670c21b0a4a469266dc3c925b9334e298821b23d50ed630083b50569330e212843326ae1d8a2fac5f30bea1dc2387c70f0841096e2cf825a997f188c30f858099671d548814c8da2ae16042fc8314990f492c5354c7d9c9a11b476a4c6b8ea6199a633c69b18bb1e1c37145138a2614fa62bcf51059e3a4a619d291082e1dc2611c1f90eae0c5241ecc29107a2002610c29d05ed307e5b58a6b06f22e1a60acf6b09523ae2607c02302292fee09a8762968b1b8c3c38680967b1d943ab86e2967319d433b8580966f0f9c8af4b3583f20c52515cf730d5a3dda512cdb520e9275665b81b691431e2c80448439086292a43ec57509ea1ff241ccb99174a13b4535481ba65628ac7318cb29027490c25984b11ded1f9e3c48c3284a70b8412947df8e724e2a3eec7dd1e1e12c478e47dd896612f483c47d986aa09823ddcd331d3e129c75345b1807210ac41587930ba217542d787bb05ae16c23ddc7bb1f5917062e08699086d1ee615f87b88f771acc13d8f8e8f730c0c2f68c6900120a523d8c0b7215d1ebe91986e08f370fa48de478f808635a23b7c2d50fcd1d8e34c84dc8eb70c5c05b92468abf17e42af433b8aee0cea387c1f9062d1c2e01e842a8dcb2754512464fa1e63e2a247c425086604d426e848f0b0117762c485af0359174e7a386ab1e95173e17f809d05ed16ce1718b0a8b6320ac416879321f621f42e8456185a630ea14bc39f1a1e0a5a2afd211055e028418b446d8072024405a87a90f6642ec41982950ab610aa22bc1310d3213f426e43f98bf20bac62443ef844a49da1ecc3c3059a3f221cbc6a524990e166708cfc870740748aa8e8c86770a74453433982a24cfa16cc05319a50b1e8b385d2858b00b468f42c3897a40fa160c4ff19250a4e34d85dc8523139c35e425987264b620dec18b079e06f20f5c52b03d5090e3c5839682131ee487240598ace15dc3404057a0de)) (q (ReplayFast.packedGroup 6 0x2ff4451c94306ba22c44a343378c5a268c3168235120a0cdc1ae88d307fa150c3bf88f91336148445889931146216443589850c56269a47cc62d046a36d448248a3913e088476a88f8866f109c21486e70de6310c4cd42358c5a25540d290c5079e0d7431682350afa15ac31686790dde0d741e7866f114616c49e081a5073a00842b98429122240c41f983f5081604a41c9833704da3b1c4994911834a05a2316c5150c59240e21386251b1d18b61ae85b1084a10a44d2862d133a265c4588521131a2ff44b289110a9e217444a8903025224d4319898292071a342d8837b1eca1ae41e283c70cd2246498689029223109421488b1131a2ff44b2868d0de6150c29088d787fa16c443588590a9d18b64a3862d12952346241924e8c5b269431687bb8de615141fe835d1162148446b868d0f7621ac42c89108f7718ac468462d83221bcc1fe822510920d742a287bb0b624b7c4328859044a1094214862d12d221ac34284e102361f4406888da92d318ac46d462d8b624b7c42c868d10d618ac3168e631259256e31586331269222621284290d161a3444449418f124812497c377274524a61fe84011251234e21284290d16234a19bc57d004e0cdc8ea92d8922b109c21486ef0dda24ec90389468ab71094214868b0d1a156a476c57d0ad615e42b9842508521a2c34688ed17fa239247bc0250af223dc09482b1127e0f0c2be8027121a0f341eb893b11f6065c95383b90ea60d341c48c2c91ef0f4c48648f5884e10a443592e50dda24a4903893091e71d548f748f1884a10a4345868d11e1151e2a38545130d23761e791aa91b71094214895b17fa25f246bc4250852459a469c68d11e9230e2128429124e2ff44974889930e2ff44b0488198ee216a329c789264503b632980ec8fef08a40ef81ff02fd1f1604687c485830e6416047f385fe0be41ed82b48fe318ac7d847bb865a0c94094892e8b6316c44a184e51295192e31689828b63138c2d890670c9623dc27888f28c97138c83384f509e626822d8c425085241ba2adc93717fa250a252c59715090cfe34d836e861f1b841ae40b5812e0adc2b58019215d025e05a8427061e409404b86470afa15ac2bc8573003209fc13d90551ff20cfc17784a520b21b843568914867f109c05a80970c8e09fc82a858904e2156c82b86410b610c3e05a80970c8e15f421383c3061e416413d8ff91186235c49f93a322690c3e44480b58fe20cfc04b8647016a156c0498039004e15ac00c8425215e09fc13d827105de0b943258d55105220cc41587bb21761ecc3c980b9034a1fcc4009149061e193a3f9cfcb1f9e3ee499c8fd08c97109421490392056407c81a8f951f82192c2d683030fed1fc63f88647012e0cfc2ad80930072009c6aa88330f6602e40d2808d22911fc604b80b50ad6006485782e50c8e09c4252833f0ab600e43f8842b0f77024c0568829106642ec3d980b9187639b45888ed2867f025c32380b50afa00642c4827f04f6342480684a5206a235c206893f27464a5a076c0ed073e0cfc3f9913a816b025c32380b50b1e162413f9074816b1eec2ad80930072025c2158829106620b440187b321f602d40e48647084a09fc1388641064a412448b8faa8f77156c0498039012e191c212904b085620a441988030f6602d413f827120ea3eb42d88325122d156e04b8647011a1eec2b58019215e22042ad80c91d25156e2b58019215e44e41f6855a910315ac013842922921fc489c8e9f095239223f8c429205612a477747bb8f76025c323808d04f615f401383c311ae4d4c9d1915f226a452467b47bb812e191c13d8e85012e191c13f827b201a16242128ff10ad60064857867305c6403c9b18fb918be483c614455b8afa15ac21486810f750c3e1e1855a849335244404169804e006408b410f8c8e10a4800816f1e01025e66c890d0fe205a47a884291ed6109c7b180270032025c72e8093061e30ec05c82491d7206947a1810f0ab7103496c893e861f1ea43d990c1106610ac2ad87e511b63dc2124c4271ec6024c3238027003230ec05c8eb9034a092204bc0971e5e1fc40b48f51084e3d8c2be856b05d63dd42c785eb08564ba441687090e2a43ec7bb86150cf60c3c36888d71e8505a67a88647004e006401c803d1cba3ae448680c9021e05bc0b48f430836234a3f8c027003210a48c08c15022e076c7b840978852109c7b1857d004e025c3fa913b073a0d3c79c839f1ea246047b88c15004e00646744097884e3d8c2f8809708523dac01388310fe211642828f7111b610ac01c8c15260e397246dc58f08de3dd246bc3c3081a24fc46ac78b0839234e206893e919716b41c248c58b1e4452461cff9081a4092444c4270852129c82846478c8e25423d6d08f00f5191e212844b0bc626942e488cb119e191c46b83251265191e32383251249191e2a188d111b623143158401063e230c3d686471bba054c46a88bf0f362372323c85d10b2217c44a88890c8e1af452a837724a223723d6c6850d161eb446948cb884a10a4094832d0652236c46b88c3044e3da442e889525b6232c5fe894111a625a445f4e63865a04a26bdc75d0ea61b7a191c5b5064533de21491af19673c442549064975f1b7451bc75d0e7d25a61bf8a08928315f4013838d04c6495c8cf8299069d23d64b48bfd1325) (q (ReplayFast.packedGroup 6 0x212c44744519cb20af4795444f85720b3c73b442986de0db43aa93bc884f08842798556884b1c8c3a487208803086c29892d4873f165c3d0438b877a0ee43008b0a86a329ac3078a6e86371b0c3658770852315745b242358eca1d5c36d40978d2e171a03bd1af11ce32ca013c5290a6614bc5f54021879e2e2a00cc019046a24fa00cc5b12612025c03b84ff004215f4013856b003210a408a890d072a36ac9288680846b254419688c883d71114069418f872a49420b4c2e7252104a68888e12816b1a4c468402180ee008427f87c4804b0f246ad402191c60ddc03b80210ae602d40128169025209b4069c5e30515009605a80770b62009415b809701a60ddc0c781eb0daa247446741eb831e24fc03b85b1056e025c27c80770d3615f40138429069e252c49d89431992178c8d88cdf1e421b7447d894719e24e2a0c7c0770afa009c1a7838a816b16c401282b7088a025a012c0d306ee00942bc82b3016a04a492b816986f224da05ac07702d2178c1bb831b127e111403b878b0b6200842b980b520124c4a0b4c37700ee15ac00c85e323b904463af874081a723249b3837700ee24fc3c580d30839043e34d837281a710a42139207127e0ddc06980770f16043c1ed8110824f1de42a9411191f6085448688c912a202bc0f5410f87ba30b2069c111127d01de08788fb024e034c4028077027e16c42be80270ad6006421284290cfe04541a692b919ed049e11a893a821f0d744a5877f00ee034c11a85b1021e466428a885d12de213409391c506fa36441a8412780ee08d4090812306a1043e06986fb08520d744a5877f00ee04fc2d88425021e0dfc53f91c507a2046c04b8501078613843aa8126821f034c37d893f0f120f7c087812786ba252c3bf8077027e034c2d884250852466442e8895238a29b408d80710c8e140427086850d7219a4489410f81a624fc1ef892e80ef08d449d894b01a601dc29e8903004a15e459882b10252043c09388bf064e237a093c76b004a15e40698b310562065c1f286fb080a16c42be856b04520e7c96281e3025e19fc41a8d9d0e820c240b988f2821f034c28a8521128d01de069851500ee043c290852f11fd043e4808529132901de1ae8077129616c43bf889f233208944604077824e01dc241810e824f25c4471407780ee238a088c3df274501de4b8894b00ee043e0698515128d01de1ae877f0b622174426868b099607bc42c884f004e0064214850d0a1e17bc378818f097a01dc356810f0886045c782410f8b6210a4323844720c101de25e835d0ce216c442e884d0d16132c09384c9112a009c00c8429052216b403b91af021e044203bc0d30e1210a422281691e0637442378471006601dc67e8f071c8e20a49748867015e22e21c0c0330f59063e2d8835d0d16217444a877f109a132435a85ad10b2213c26581ef0a1e1bc428685ef108e12fc01e8589085620a445d886681a7252c0698129084a10a40c78bfd0b620d744aa852d0a8e216c44693950efe08d449d89150f761c7438d83c307aa23dc303844f11f5034e2d8835d12aa14b42a388590efe18b42a480d307f60e0448a89250c6621aa069c5b106ba2554296854710ba2254069855b1b6d034e06983818ab60d72069c4250852063c5fe83530b624e542be856b0cf2034c1c0813f0a0202d424d8f7681a70d743bf85b112aa14b42a3885d112a4e5435a862d0c96063c1a98859107e1fe443085490afa15ac33c84270852203c408880321821144903840111ea21b4069923723d21bb46508323060d100621484011b1224c424188c288a308d41ae88bd125225cc43685cd0b961bac3748868831f08d449d85b106ba2554296854710ba2254430877f0c5a15240c783ff0d1a36dc1bd812912b62454436418f8852109c90385b106ba2554296854710b622349ca877f12c21bb4697871d0c0e0f0c0c7812907aa0f4c47e890f089f0324838418f8afa15ac33c939506ba1dfc4aa85b10a5a151c42d888d1a5e1bb442c883f10ba211c43088650c5a15240108573084a10a4475826d124e18cc069923723d221b4228844f0d0a1a2c343868912be3b5427088e5023608843e88509031e12fc7d3858f007a35b23ddc57d0ad619e42d880270032140408a8cf68c5b0d74316866f130918b611a835d0b62109c214898512d626043ba92070a8614b42a3897f10ba216442d88610dda213444a884f111a34bc31688db0d1618ee24184cb03de474a316c7750b620ffc34686b510da18ec4c1454f8d1a22222a3c77f0a9d11e6346837b0d710e7e2be8027069a20121a8c425085225b45fe8956866f336c8e591b2846b08d447d894b0f76241c1ae83370eea1bbc2be856b0c5a19e41ce85b1004e00942bc866f0a5a22c423c812906a20ad47f08fd7073e1c742a388aa91130df492447bb8a3e14e4451847906ba0cdc3ba83fd0b621094214894b0a8622c409488d30d0a1a3444484e1124e064408d813111da08842a988590f32259406787ba91a7147c46985430eea1bbc46b48d3916204a4325c95b0c9624b2458c6ef044e34ca451c479066e0d742d888a3131223c44ca896311a2212c9df454790c2153a23cc42508522ff42a3835d066e1dd4377857d0ad618b433c83fd084e19bc458898911e226549df8483103a414c823886d08f22602458c4250852) (ReplayFast.packedGroup 6 0xbf224fc49f096a300a24fcd4b093e3072018c00b006210fe21f835c89430634670443f8a9a083e27884e7172d00c601886d1040b12cc2588c9f093a352c6c640318d5200bc3ac876705fa1b6c59d8d3d006232f42508902806300c4917417d89d60d72005c00b095234ac69e84bd1a7d002e0178cab182200c4107820b0a9a07f41028c7b10ee34b447e8501027e243469f800b087e349c99f824b0fb61292005c2fd001605f497d490d9a96129c69548fd98f6352c69586a911fa1b3c2538d3e91fb00c417e8b3b245d21de6a58c1a805f243410581fd005e340c43b8443030521de3ac81fd121a00bc68191030ece082c13983730a9a178c280914b10ed00be47e844303fa082c486817b005e1d642a687670dbe2a2c487cd9f097a323a47ec02f121a1d643b382fd0dba2d3c47e4877805e2434107820b0eb215340fe82050ece1b7c0c18a8b1a5900be43b802f05fa2434107820b0a9a07f4102890f030634b42f18a8a921f00bc47cc44305f921de01782fd088600bc17e890d11f120760a8854d14d2103e2728a64805f24342e4840f1a0634f44888589007a07f4105817b167617242a6881d005e243c28086a922b621dc3d2807b029212a4695490f895235f2486c90d1a7a09f4207826f16a60bf4487891189523072487c589007a2cec6cc490d84fa103c1378b5305fa162401e8b3b1b3212f46184907803a379a482c4bb08e21daa3c8c5710cfd100631884008823076c93242c78cb64e2a0bec791120900be17e84e3103a2cec105854d03fa10440be802f15020b1a482c03100a601ea481cd3d081e104465e8991093a3302480c9bb136e13ac4df48ff8d66359247ecdb306b923ee5c18b850a462e2a295c52b0a62148c55148f984161d640fe876704e6178c13f83730306440c8a548f78bf21cdc174862691eb2b7456f852315c9152e2ed85808977128c25d8d3d0a9612e42568c8b1afa26440898d2b02e2307422188eb85fa002c94a8cfc8ec300dc62a44bb894636bc6a587610976320a3b0c4b9193d152e2a587610a5a23b23b0c76111d623d45d483eb170923d64fc88f3865a2e92475c54b0a4227dc47583270a421d842a58ba307d62e0a478c083005123b62938b9c91d723b43b088eb07da2b7a475c8eb0a4e23b45d448eb91d623b63b0854b0a5a14845d183ed15b923a6368867c8ec31d84474852d0a42152c5d148e98ec223b4474852711d523b63b0851f03fa08140f18d4b03ca03246a388eb08ce11cc58a871916360b6c25b8cbd24663632475c54b173923a62a6854b17c6120c5f548ab8a5a288a3b0c51f03fa08140f287610eb211cc3a148a982464b5a40ec05300aa2d0a31dc8ab103a22a4426863a91cf1a4c92748c189e213cc52d41d385ce074c30d44db918204d426d452b954a14ac5ce48e58df23cca471c6990dbd0e5e1cb839a8407080c0fd937e91c31bf42488ca491bf166c34048db8b32189a46bca45149213a4584406b80d631fa469c1a30e0a4b4c24b83bc91a3218c0f048cf8152180c15848cd8452462c0ef48c986f64dba463c0c3017a04e2461c59b0cb21b4433f48c189b2337434e834c876f0edc1f948bf8df21cfa45ec6ed0a4621ac42c81268d631d943ab86dc846308c4677464587da079a191c9cf064500be0178d1c8bab191435885d481c303840a7807c8b7b16f49bc44bf897e02d200cc019191922ee00c8d1e9173006459c48b3803232fa453c01924e10cee00c833a914700646b7488980324eb22dcc0190b71068600c81a090d30064662486380322e222ebc0190bad212e00c9384908f00649c4481180324dca407c0192405201e00c91268f8b006450d47bb80322e4200fc019003d1eb600c8d5e8f4300646ae47958032484a391c01921cd1c8600c91568e37006492246f18032229a375c01910c51b5600c911a8d13006488741e9803207a2343c019220919e600c90a6825700640954139803204e2014c0190051160600c85808ce347647ff46478c8e4272325c30b05f228d2323c2cf05a23aba19bc77b066d156e10d855a82ab13cc0aa46338ef6336a124c40b049118b61f1921684af19cc12b462981ae290a2a9c57f0aa5183e37c92a48b63089c3ca407f833a01fa2cbc695270115f63c28bd882d302740b4457980320c0406691b68ae7086c8d2456b844a25122adc7792481055610a81548aa71a7c459454785ce445a2a1c379100d145601c931e8a1f253c4638325019914361ca88d48a1308ac5b644df845a45b2066c0cd1291132e3ab8ba0899304c49cd43a586221d5c0fc9102819b03344a7832d118d03364a78783124608e411d92e10eca4a4c28480cd119a256411284cb06ee0e94474808d12360a1c4bd85c90876282493c8974874b248c9708765252625641bb8509047a08ec1888207047204fc1cd85e3050e01c421e916b26fa1322066c8c712464b843ab9205129e0894470823d0476248c18881f925c21d5c88183772586142411f875f04020f043b29293040e03343148783047214341438071087a137c28783a52556048c4ae450f92ce263c8b5450d8f06172421d84df06ba0e94504895c8a1308e411d844508860a1a1d2c15310ba202443288590a860ffc346915924be24e41d2886a899708ec11c82831922023403888e92562178c4bd44c992ee23a42768974897f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19f2156c053006601e43cf87a7100620cc12f8559222908ce15b82330ada0ab4166835104ee178c12c867107b219ac16a8de91e4e00cc221843b1eea3d84372831d06562d5c27b8a588dcb014c03c86e50f3e0c7c639466b87b208cc1a88277055a0b346f08f1f1eae014c21d8f4d118a4cf4414831d18e50f6611982b706a215b42f082cd07b211cc228444f906a1602156c23305020d42119c2cd089e3f241a882330cd60aec16a82ad1e6919ae11982cd089e3f241a88f57057e3cac156c651056e2c2c2bb856f013a0ab4143838704da004400e861b181a22d2119c2cd089e3f241a882b7008219442228275072a19c411982bb05aa3cd47bf8f751616186c35585670aee448c33d8f828467113c33882cd1eaa3d5c32082cd089e3f2415b8f551eae3c7c2c282bf046616bc79585d11616186c43888750bca159c2bb912321f619ec30888670cd63d620d6c5890359114622882bb05a63952227c2cd06a20adc22782bb05a619442398e611caa4a742fc801b00460abc38b8387050e24dc4b9417580a616bc019858902e91c5e23982cd06a2111472e839507b219c42cf86ab1cc9113e239844e896b162438b444f856e0b3472c82bd1e5617e4157929d014a02840118013195e0d44328838707b215a42cf834d1eb222d425a84bd1d690f6615b85f9055e4a74011897a859b0d4432883d9089e0e5412c847305720b441668fc7056e2c2c3008933208a2ecc685444f859e0b4416682b7089e3a6494e85f90b32008c157897b9a4a24de1ca838701d60e2a1ecc65105a20ae41668351056e0e1c1ec8937050e11cc7e38b0b013a15bc2bb82ad04da004400e834d116a186a49bc2d1059a11142398937206d0f6615b83510ca20e540758387059e0b44166844f1d324a742fc801b00460abc1c583d9050e25ce98a826c87b319441a88387056e0e5407582cd089e0b441678e99253a008c2fc82af07163a5c222897b05a20b341678e99089e0adc3388d250d56167c74d438b88061e2432f90ec82eb43d42e8831d1429059e0b3817504210d464bf83d912e60adc24d838b051a37842f0865125b2457c9d18d251f923d5c04e92611d6a05241a8438b893625fc15b808b07161784328915f2746186c6928fc887170214045849b12fe0f644b982b71eaa0a141c58fc90ca210749d1878b1a4a19c42cf86ad1eb126063568e9a87172c2c04e856f07160ab24bfc49b07b23cac15e8e59057e11cc7ab43d985a60aec16683d91caa0b542398f3487b30f642fc8d0d05a60b344b982b70ca210749d1878b0c4e19c42cc859f1cc21ab4732438b8a1e00a4136819b06820e2a1ecc3d912e625f620689f3063a2c9a1ecc2b707b2027416a82cd12e64b648af9261036e3afc6f48149262d25ce4b982cd05760b541698f291e92343472b497ba2fa315a4bbc863042125d6079802892e73cf415c82d1059e3edc7f68d0d1d01227e272889f243233ca4b8c9af020e27124b7c6870e79018e095806292db0d747588a5092d72b4c56b896986f60d724b3c1a10a312596193832b170d258e150860492c317ac796494593fe25145c540a78046229a051c0a701461daa32fc65f0699257e2ff846092bb116c302495b9112146a4acc19f0051145e22e851692af067c4aac19b005125460a489e2929f00b4993494b8d522bdc278852d20e525260fc9208928f101c0978210928b0cb45d64943871e495a1c8c3910d3613fc2f18c5c927f0a940cf921b06290e162998384863315e418c493b80d20194108493985c6368249bc471095a40f249ac5af1a0124ce25e8ef5094e12dc81791a3207924c63b8892f83860842496d3350cb24eda09ac4dd228604d408a49299252128c25b8f089253422c78b492789ea4802492c6ef079e4f02491c22b032e0f740ef491d87320602375c5990dd64c2a48cc69909f21b8a035c06b123205440a58eb29233377c0a68dca80d745dc6f1400b801601aa2dec00b0b790c6e005831a922b002c9cc4913801633aa2fac00b0be924460058d14921f002c6a8490d801630ca482c00b2381240e005906291fb002c9dd48f980162c3207cc00b01f123ae00593929023002c408487780164ca232ec00b0cb920d6005938e903b002c84647cd80163cda3b8c00b19c51dae00590d68ecf002c66b465f8016197a3b0c00b25411d6600592a88e47002c391471b80161c6a02fc00b00bd1b6600590808dab002c41a45c38016170a2a6c00b0da912ee00590ce896b002c863449f801642f221fc00b0ee108460058210870b1dd495b42fd83161bbc3e6420b820e13d47cf42058452328c0bf41fd94ee139453a4037908e1b7a017ce6b04e23702005c02f001607f422382051afa12a425d876b006e11c462c4205805e07f469e8d4b121d07f6222800a805f002c22384bb0ed611c4017403187aa4532017c205093a12cc69e87608017126c0058377005e082c0fe8c070062060c40e8cc0806323e40178c0700162cec2e4838511d61ab4668400b920a00bc17e8c390062002c21f86d90da62d9c01b443f805e0bf4018800b1b4610fc63642fd8062127c22182fc893f127c4828bff0062002c601803702e61b648bf449f897a12a46188d3d183910fe2548cbd1a7a2d9a17ecd8305f900c6018802f09363302018c00b0062127c618843f005e301c35486d1172a) (ReplayFast.packedGroup 6 0x2ec37883130eae1d7c07592470cea242a05dc2b700a2168485780132422341c33981b308de119401786d5060217e402882b70b561bec05d82010a361c34193832b15622f445e680af0a4a3a52386c2ad1b8a272c19489c68dab3b1425c8f9683670b4c15b80510602341c339802f12ca11bc0d982ad1b8a27120d9ce411cde06cc4e2431f85aa0b4c6e38eab1ce205d636a831f02e918467c282bf1f3516a673582d71f3511567c282bd1cd506ae31b81aa88a742940db409b9bee0af46e0402f80a209cc2d48051056e09bc8af856d01360144137802f08fe16a48af827104c6114c46686ea88a70adc028809b005e098c13785a922be09c4919847f08a61bac38b8610805f1c3402885a10b5209bc8af827101360adc0178d07215e0af4169801327420ccc22a88cd25151c36028826f0b52026c133850f00a20adc33881ab062a16ac29e8d0703cd19c610081f91a0e077a2d5c5a11a4916a604d805104de09c4386847f0e221e7c9d192d9083610740fb87550f1619c42d585a905ae388c82080df0d5a3c8c3d290448b53026c028826f08fe09542d445ab8b5618443e187a5a65a0dc23cfc2b70ada1c4604d805104de1c3423f82630e224b6420e878b21711c4604d870d04c60144137847f04e21c44229475185ae037c71145a98b520142229c47f00a20adc375845305ae388c06f8a570e470b0427f87ae88a7114c91985a3058219fc32c8e9088a7114c39146118c220d72388c2b70dd61c4491986110e47206c38bc4ff0dc11c36028826f04aa001c15b85a1215e004400a870d2746106c20e92471a4a189c985931503ea07dc0fc87550aee0efc18a834f229d1c3615b870d0ad900be04d82b700a2341c2d090af00264e84137833312fa0954003802f1c8a052494582c101d627ac229867f06a219f2386c2b700a2341c138826f01361c3438b870d056e143c133805104de06ac1318d070b4209c404d8255000e1bac4a482c1062a006440d8a571a4a0d442298327015e2a7a38bce811c0a3fac76d80df0b1240a425980551fce10e47f1470d84c6099c15b80511a0e09bc04d870d0e231bac160896514ad1c3616982b70a1e06ac1998e43061217e405984bd1d19184616a82d31b0116a674b8e99005e161432088c5006606b441585ad0f263a3c9d284391d2511fe2d482d505a63a2a229c9811d2d11463358626866711fc15d82d31ce9026e02882b704de0ccc04d915f0ad9026e15b80512266159c58585690aca012412a80070196006c011809b0ca2107420d87550ea607dc9b8914e8667114c028827104de012428782b704c609941998cb7019600a48af84711b42114430886eb0f2a4612375cf5d183d18467f484b71fdd114615b80511b42457c15d82d50c221034375918508a11bae12a8007039a127c07a83091f9a129c7ed461185aa095400382b71f7a0c2403486108be717cc19491968c7f05440a48f0e8c23405425c8ee88be726d41958a788bab052477745ab86560c7c4e183d713d916a674082d71fd911fe74082bd1f6d11566fb81491da1114e339805086731e1c39f4333816e44ca119c59313c5053e48b93010fd5050e10081f903c503863ae87530db901460708333029e014424d823306020ce416a8de11e3e00cc2c79115105224d44018f550876050a19ccde91e4e0ce42218454867300cc8ff8f7f126a4452199c47300a10386028849b0466102415b847308e2038415d82d51e6a3dec1848c7900d30274034926081c30144238846708e6053c24d8233060237847ab8f4f1ea6163c01988c5105220cc415882d21821e9c3ff879321f603847aa844308763d447a6833904ee3cf2070c5eb195a32c432085d118be18442d585a91e9a1c44386843910d61d447a8881f108203849d284130666037423f8bdd0a46114a0a7c14f05aa014424d844508e611567ba8471095a3dea228cf31183d06ae3b28757016e03ac2f9924711721b720a7c49b088a3d440288471095a3d4a0a1c9171e9902ee287875b062e1d5c3af80eb0c6e22e44854051893601441698fc9017611bc72f8443095a397205dc50f0466126c7e4845100a20b4c73080bb1b760b4c18081430daa394a0a1c5f906120c2c2c482d3056e33f441587930286396c02a8c5f065640a20a1c4390b8a397405984b11cc902ce20480b28177126c7e4805105a6111472e846f095a397a059c59f11760d4431340518166126c0288f1f046639641808447087637847a6805301be4d345a089168167126c0288f1f046639647aa830101663d3448b805b23921fac40187a510e202ec99d8de0817711147a884e725e902ce21e80bb1bc1014624d845104660c2c7e485f90812143c15b80510b3216ec2c086eb0c4e110c237866b06a23d443a082771eb21e2479e86af1035014624d82331cb23f2438b8de101be3d545a68f4d0602162401680df085a119421c8f4f1ea2024c94c89e3205205440a1814f105220cc415805121821ecc3ff8793016617540498cad196211bc7a981ab03e61f44411884508260ccc31f847f08aa149450b47178936396421e84451eaa3d342d68f51007235943598d671e791b560ba832b15c501a604e86d5039a01a439146e5827a08422a1c543140901e602980788cd7211c2a645598f121c3a1ecc627133e16043c4923886a31cb441a42cd8f12)) (q (ReplayFast.packedGroup 6 0x3534429802f082e0e541c982b701d604f413a840906260c5c06a890d0d8e134e15b80eb062e081c189802f0e2610241808041158e27542bc854707ba448c2b78577122a342c35384450202130426986710f3e430c3d782d11a611ebe5ac904e8f3f3ebc8e4904c827b35341ca80b3027a1e7c3d2d1230c8f19f433886468f3f02cc09e8d4d07261b1a3b0c8890eb7068428d46c788a6044c375413d850e35341c9839506ee214c09e912304aa1b1c36ac6d5135d1b1e01783c30d8e0d7482e8d3b16dd04f615b8d4d072a03ac65b802f07262b1c1438d59016604f40b4c45302d11d1e544832b137505a6574887e827b032c00a8267072610541ca841710a610240b48309121a1694238813c8b4b20d43a3413d8b4a464c09e83f48bff17fc21f45d59e1e0b4475c4587a0ba161c19485d48ea3403c1688f428e8f19f433f83df0e2f159c624413d8602033420482a707661604108923902791bae95d8e3f05ae3afa372c6c50d9a10fa2afc229122513462af831287b317e42c040b387b20c0406682b7011a11cc37284d1050a06ac13382630e2e1bac96181f9062a17e40594717856e0c0406681ab23fa17e418480b381661c4622286e08dcb11cc1ec808d0602033415b80eb0dca0a1413382631a9a42e48fe85f9061202cc167c7110ce2448c22981131d660b3c72147119d1a0b3c7a5470d94020cac5db46e5856e03ac1ec808d01160c040668409005e09d438983170626229c2af820701aa0ebc6a6885307ba24341ef93151a4a15a42cf86a70982044c08084d308a619c477e91c91d991b561958a6a8d8f27e430dc32b174917561958a0e8b533ae425c8f708a8719f485c82b98ce23d2c15c8fbe89a30e546a64327805e0f0c19383290a8511fe080857887b311cc143826504ce0a3418080cd081200bc15b8d4d072a03ac23f844b09a20c2488984d70c4218741ec451781be397226bc2b7266e19c473e44d18896105420483150b5208446f385a90bf211bc20b8301019a10241ec84d709aa243421f85170c420a94895447f856e0a346a6839501d60e4c017841708e60a1c132826304ce11bc23f82070612140421c82b701d60c040668409005e23ac8988e7d0baa19c223fc3950726105420483150bf211fc2d48211027a008c30d82b288ff17e420a841708121b1c026847f014a1b54108872b09a210fa23fc301019a1024159813908fd1b5620a90ff054a07841fa46c7882a499448283dd00264842338caf70ccb2eb419589fe8c370f7c48693971a4918463b081cf038a1b922eac61d0c4216022d4c3b3014a484223fc3b30421115618080cd08121ccc30e86210cba1602229c9710656321a1c5c72b0e6610fa199c0c507e90c7e36386d7087d0c3605b831682a305442ea42d5814203620d9c1b305aa410c357903485ab1ab4359903885a708a40ef42bb982633ec93f8d4e855b421481984b91ddd02ee42386dc8137058c0b6821080a3106c20e81f9245100be01780bb0136457c328402f85aa02ec04d915f005e014415b82bb0b3a09fc2f1923103ce2334156866508fd0aee16a80bb0136457c01780510a1e0adc14582bb008a023473d847f215e159c05b82d30dd50b5605d809b22be1944017809b056e01448998cc7011a02dc2ce85670b06368433980490176457c287830106260b4c375831f05aa3fac7c485af0c820c3218fd019203a111400286e10d56206a15dc50f0ce206ac18b414b9dd2384c0a5900e83673fbc7f586ab1fcd026e05d802f00a20adc13e827b03660c7c2d08d07215e079c00982ad2742026a156c6710a7a1d6a0d9c2b700a209ec13e80bb005e44cc3398567016e0ab46248b0b032e0c5c0fc81b308e2078a0d9c2b700a244cc024827d04f619cc156802f016e159c585831701ae081c28788a7060202ec6248197013a160c6d093a901e61e5407a88b511b20ef43ae837507361aa436d843903661d1c15d8f5d0666417a15dc4a71f2506ce2c182d503663d7415d83338b5e425c0d642bba0d6129c83f41b39f4a129c7da40bb805e014415b80bb04b206cc2ce827d0bc6106c20e80eb03ea07dc0fc87550ea60c5c1b99133215e004c00a82bb21720cca15dccf505620ef42bb834c836702ec12c802f00a20adc15d81b30516106c20e804503ee1d543c590af06e6168485c847e83670adc028802f070e0e5413d80eb063e0e2c04dc1b308aa026c36a82bd02ea3f121c5c5a1215e00542af838b0b550c7e017831f0e2216a436a82d702ea410215dc0bb04b200bc02882b70092186c33982ad04f6106c20e8fbd03ee1d543c5837321710ab601782bb0c220ab40ba8fc5057e410215dc2bb05aa3e1c7ec81751bf502ee0178051056e02ec2ce827f04fa176c2f180eb0ada10243868317062608040fc8207246205ec332845308fd19964b28b2c88a748c4075850f0bf216ac2af858122e60d0c1a88665229636aa156ce23057e37da05dc02f00a2143c15b80bb008a09ec04690af0ace168405b82ad1cf611fc375865105a70c5c4538207014247cc15942ad856e114c32840bb856e15b405d82b700a200bc180870d005e0b4c2d48711055a1d4436a47119c460b5c6e042d385aa0b4c4b28dc7055a39c2386c049224102ee15b80bb0ad91b560ba8e9683670aec1698e671cf205d46de40bb80a2168415b802f0a1e) (q (ReplayFast.packedGroup 6 0x2fdc6a68409062624342f081d322c21a14948828f0e260ddc2e483c308e2146c1ae877f0d7a226c4488861102a054c1f787d083a727a4204802f00d60adc07580a704ee0c4c18b80d5121a09f428782a707ba16e454584530ba9053615c837480d705340358d4d03a648143c4864683a7053403589e903a63b5a035c06b011a01ac15b802f01d627a465b8bf70daa0602035c0a7088e029c221806a8d7700bc1e186bb06562312035c14d13d2353442990b9056e00bc0758cb717ee01ac3a8835d09e21d1a193c25504c60c9a0a6c2b701d627a4053802f0b3a09fc1399231062e252449b814d0dab110c053414d829a1b524a8c22d0806438c89b814a926f0a0c66391388fa326e48fa89b28d7726e44d485a7137505a61ae86bb11362244430881502a605a20a6c14d0fa124d60a58282891f33942478d1a9267011c0c048c5951242a43bf8a8c85af1dfc3ba8bf0829b231416b814c9253408c528417587821bfc0ba467b8b3620d433d491389663c5a485c59d2461052e2dd881c80d701ac168814d02951b7e3b287570dbd24162ce913891471bfc38188a28653430c1948bc29203211c36d48eb8e0a2842455c78b1231227e310861d05711ec63d8865e81770e5405d487f9d461ab475340a7814e27a2420c02301b11ec61b583670515135e5fb84d68e2f0ae421f46c7813a06da26dd0d909b51a8e25c84bd1ef91a2625e907c8c9312e44944635925212f48ca460ba4721a842c044d394d20df45b4438396de0df4537430d93e626bc1bc89ee859b089464e42bf897a3a9a128c4330b8d07f60fe84f309d22f1211bc527179508ce42e880906ba29bc9608b6e82ef14842968bce82d3287c8fa8a0a816f148445540b3844226d2053c2b7016605a40538177016e353442984d303ba08ac891828b04ca08cc128867d056e03ac18a8949046d094615b80eb062a035418080cd24661e5433890b9070508ce15b80eb062a03540178049184a44e40eb8c17217219c47df82bf203905de02282710f620c4a05bc0a702d202cc18080cd005e0adc6a6885309a60a2c1338233258607d40fc8315016e1ac4390817722820fd2119c2b7005e03ac18a820103f2035488193ab0ea61e241fa83c1046625240258c0a84673514351417786020334075863511721ac20bac7030b0103a61a383c10e0a124a053c0b3005e0adc6a680e907ba05d40228271014d05d615b80b31a9a03a40ee802f07ba448c119871722c2214c0b4817502ed08ce2d18d0b1b2a42ba0bbc177046e04fc338823305ae38f42c980df13c508ce5168181027e10e4119835c82ef05dc01741759a9a0adc01780b301d20f7438b81dd224605a413780a700260acc68586710d1205d416b88eb20fd05d675681751b9103a66a6885302d202cc01782b7108203a41458045061a42bc05381f90b460f7c961909b0516023411bd0b90ce228b2074c30b04ca099c05982711a9a210415b885302d21024017909b01d248cc2d190af00264a4411b878b063624646f342378d460b3490240e981663534138884102d203a416b887f046e1aa461e86e108a610e4363423785ae0adc059909b1082353442981690d4648143c48671145a38f478e859301be2542074c2b701663534138909b02d203a43548c3d08a6044c7288e4d1c9e36e42c686411c6903a643f82b701663534138909b0612099c420885302d20c04066802f0d4648141168789263a0fd4338839d075e0a9c09e8eaf1d5a39fc72882510b2619040748581154e2e645d2835d175a12a432484b90436227c30585ad046d1a8e85c84530d4521fe0598d4d061210240258113045a1dc2422d16108ed21066a680b304de0e4c13d8169108a0b5c15b909b0226114c420887f02ea3762475cfb502ea38f2422c0b302d2353413d826f07260adc089909b08a62114420463f954e2e946f88b9e80fb037c03e42338c7e3a746e48ead0b5a00cc11981ac8c7f1ab425e887e829b18fc6ec814d1c61232e84f8a24918b45446dc814d1b8522ee44492e290ff393416b8f1890cf1e1c47240a7860203348578567016e029c15948459b7205d472647178e2e44e2420ce4105ae3b2a186c04504e20c34857470d925247940a48daa8b0f12a425e8ea084670cac11943278be60adc40d83270b0e1c323f5ce51094e391a3e8c7d105ae052a3e8d1511b7d1e9674286ab1d111b1e6ec8f1911963bea351ce4305ae3ba2344cfb505ae39ca1d9c4b9097a405a15ec4b71dc906ae2d092a3076505a66a682b7016648842d08301019a00bc0b490af00260ecc15e873309a606ac59a910289a709bc1ca80eb06250af615b802f0b4242bc00983b310a63464923862706260c542bb826f03f2252496190b90cf619c415e43b38b560f7c90842bd9d1a0af47df42b98d461a7c2c041698ce602ca09ec301019a102415283b302560842059c13d051a3534059808d02d20ae40ee86c6857304f405981691dae0a3404681d39a9a214c85c4169827a0a34046808b050a09946a68853016600bc15c92c303ba074c089816885730adc07589d5224642e426982b8865f0cbc48042b98cfa0ae2269c2b701d632dc18080cd005e2754891822b08120c242a386891a1611145458671202104f60598d4d10a600bc20b839507260adc075813d04ea1024189831701aa243426987a50166) (ReplayFast.packedGroup 6 0x272e4e58a1909ce289a4e7c0c70099272e27884e51439083e107835c8a830d742788540938f08b440349c3a4c2008c84346c1847a1b02338c65d0ce118c60fc91d08b1718c447b45058a0a162a4dfc2b906e526e62d792ee936f073c49d436f85720dba4d9c5890b1e40624d3c033007a373244fc4b109663baa3d2c7a51d191b2644f838a8d831b24360854d106a237a4d2c78b1859268e1dd83bd054a25520d5c0270a5a06aa4d0cb7707922ea21b2c6cd106a0d92499cf0109463c2a261c57712650c8e2618322933f33648b8499d89d22f924bec4f919b91c1e38384e712f91c1e5e484f514e90ec627c937c86cb1c1c37241d586ca0ec410841cb83aa072c10841a183421472324cda70a01110609c84dd0882138231ac6490c69266e56f92731479265e2cf85f50e4a189a276c9f9135e13b44fa43d785f20f5c17f499587d20bfa4c9c49f0229257e39386f912be11da193d36b0cb603ec07b832706952646419920c931f1e1c36e498d8e6e4e8a2ffc62505f20bfc1f192fc8bf717ec2ff498987ce14221a2c34506e9261e4af8c950f9926160ac822123850f5e14c83f287a30f5c1e88b8a93071e2c666479f8f3e0d3a300c6010bfa1b9244bc79f1dc51c5e44b8c71097241ea203c4070e2d26068b78a8a92ff14ec0f3497d94f613b45e9497b9772474c5da49739e1a12f483b49658eba1d4c36d49518946419249fccd91ea11a8e66c93910d463b02499c5690c4d249e66c8f7092270ae43a8458b900242c465041ed8b1607b2454c27912a101a6673806884170854105486989da22a231dc5270c7520863ba88208033143c00c48118a1e21a23c0c2291021114e229925c88f31e0423c48a7a5c2229a19dc5670675212e2eb884a860b00bc18247a18a1e1e82378c50f0de10cc60178330921b0b8c84d42d78efa0b5a47bc21b225116ae17285aa8dfb035449f42579a32095a314c12d0c5101fe37e807e91c30ebc2b482e10ace4d6415948c58116021444dc50f0051170e12a85c29123330c9be483d806648b2410c37d1ad107b601781ec901f163c41e47ef84524dda3ddc23f0f75142e017850a8fa3036410847cb895a12c448947af86e2485433c479f85f20ebc17f4751a42a203a3a3cb8514d20de45b4471387c60ad2386c023033e2b02375cb8518a22dda36ac77b104100860108b708d7b04e426e46718ce2450a35dc2e3227a4e2a35bc0a505691a8634c8c5c8d1342841ae467b99b23d0a305c60b087d1946572865115ad156e1e7855a88d711ac28c46718eba182a32fc835247d19461ea8a908c8f1d7c3a1464395d6055a31fc215124d186e60287ee8be729340838a948bab4b4c24b88ea8b87001c2e1417d95be05f456d45a58a1e07940f3804310c5150e0ff80ab0cf1135e54f83d315550f2e1e58a9e895f125c03b4453878a0f4454e4449877e066c32f83ba87df11a4470937a87471de48e742518d420942199c49102310c9e2028210859f143c45c873e83a712e434441ab8a422ae2075c933100d029e6df8ddf05ba384a017c0a7088e00ba035c21d139100be053806b0b3200bc15b80eb13d235349028c3d07261d5c3c481d31a4a0c5406a84d7129103ae053806b0b3200bc15b85e301d60c9c4f481ab04ee0c4c26883df1a4906ae19389e910a6029c2f181ab056e03ac167831503f2440c3c48542859f0adc053806b0b3200bc69288f707be0fe485c82ce864f0adc05385e301d61944199832706250cce3288409056e029c2f180eb00d61664287802f0bf23494399872b087e0ae41cd80a70bc619440d58327050506ae05382b704e606ac2f180eb062627a20d5c06b005e346405382b704fa16641d18d2511ee06ac399873b0e5619442f987670bc603ac22a870c8653048460492c085a30294321406b814e178c03541d38b3a09fc139923112920c5a0b4c449050501ae03581d3014e110c16880a713d201ac13b827d02d217842ed802f056e03ac189831701aa4a442048ea515160ca420b9239231a358c23b42d1814e110c053806b04fa05a437584b31d4905a6035816903a70e4c6a64169856e00bc4f480eb014e01ac13b831701aa02b418992910e260ddc20485c90bb635344298417121a1a140b484e30b4a074c62491610aee0d7435384cf0a3a0b44891873d0d76147c868845285a3143c4f480a700d609dc15b80eb062e081c0178d4d082e102442981d3122a1c4c06a8bf702d20c4c48685db189215dc35384cf02020ccc45341d3856e00bc4f484091a9a029c03580eb04ee0c4c18b80d5121a05a42f0850f054e16e4280416993d21024017806b056e03ac053827706260c5c06a8d4d121a1a1420b88530bc2176c5fb80ad25220a3c389837703a631248b085770d4e13040b4843b08e2146c16891230e7a19a41f78453144e0cac5f744538e8e00bc1e191a70c7d0fbe1ae80a70b9200bc1e184f70efe1adc44888150fa20cac51c8a730f962a1a168c0a700d609dc13e82b701d627a420483010cf619c43d782d1095e3b020b4c9e91a9a214c05385db081200bc03582b701d609dc189831701aa24345fb85e103a631242bb86a70982105c8b09291051e1c4c1bb83010b920f0c1f78747087611c428d84530e7a19a430d816888a70adc07580a70cf619c43cf43ef856e00bc4f480eb014e01ac13b831701aa)))) (q (q (ReplayFast.packedGroup 6 0xa1c1c7806c8b8b23cc5c242eb941a0bac0cf82e5050e09540038625047a0adc133826308de22cc2e286d30dae197447d45c58f1a19f41cd865d02e618d2175c19f05ca0a1c31285f905d60ba411e82b706ee112c3cb85c50ce20e641c7806d05320a6c311846f086e22cc423848f009a044c84a8a31112225143fe8a87124e26842798d230ec326bc1968a608ce3067c172828708961e5c3128a0d0f1a171412a80070bf208f4131839b0c4619c421b419f88e6067a236c287071a01b2124c8691701067e124819f0da62952124ca0d0492241c177804d050e143c15b830104ce0994312862308de11943b089450ffa11b466c9390920f2834124819f02e649940ed81c505de0a1c28782b704c6099c31184650736256c27c8d3911f7336452c47fd91f614b454247d1a2ea34e42b8895a86d324ec1b487d08ec7012c1378aba8493067c12482f50ec6296c23786348ec705cc6b8424985ea0924312846f03ce1a7e1cb863780420eec31a43978cc20b0a15dc4b91ded09262d08377020605cc025826f157609244f387fd09f2051443486250af909261cb8500846f098c143419f8c6e067c17782370c4a0aec8c48bf90cfa096c34a86570d9a1a7c4bc8249159d1a7e0258115026a241a15dc19f05de189415d8979102601dc1dd8020857718dc0cf82370c4a0ddc081804b04de045407a869f17f60aea34fc11501e603bc287839b0d3e2c2a15dc14513ce1ff42be8868849309240038a2d05751a7e966869f116518de0cf82ef046e189431b876312f311bc0f347638c6e1d8c5fc825b0cb60934137847f86220804103847e8ec70bbc31b85a10ec6259411a831504020efc58a4901840207e40ef476387360934137834596a20d1231bc5a1009609bc189831115761d9431b820701ae096c26e8de6833f067c50646d58f2e09b20cfc6d50c4a08dc0cf89791202462412d828704ca11bc6f38ca30ec5240611a8315040207e423781e08dab08dc4bc86d5050e0e3c58646d5846e25e428786230c3e1b541898311046a18dc10380d71122379a36ac6250a1e08dc17a819f12f20ddc1e183e11ac6073c311861f108e07140818607120226643668657276a1b6408d86d50afa25ec53084f325ad25ee44c914d09e614b44c5490185ea067c0e781c5081224ec312850f046e25e41bb83c307c2188c30f8847020625941c78267250222cc48086670ee612043038de7091625ec36ac6d513f20cb45c2497b966a109c279885925ae226442781ef024205dc4bd4b35931614b48a68a609317270453e832d151d1b565f88bd117822a142d886d492f30e6c14382631419067e312850f046e0bd4089804d07e625e44cc9141068e067c0148797050d25e617a862507e625e411b8113009a143c11a8287071e2c34133826511660d1c3d64979850e08dc17a8113009a1894287862307e60e6c4bc826904d622cc0ba834712b108de11b91f1131609bc1888a0c962b0084409498b846e189417a838d050e2c348f88265062a2c549dc898a962b1d7c3b2913f07e60f0486c9143131508de31282370b42012c13783990cfa283455dc3130de20c443b2875f0af203cc5e34237871a0a1c586828704aa001c312850f07320584180826704ca1e0428786231166187c33e82b71bce11bc546848b046e11b44e4caf7128908de01381ab046e27241968aba88db42cc7eb846d1d512c462bc8314961b01b42254b0b9582045433c80f306e90d163788311040e0d142bc4acf959e112a124c403080a0086124802125f12af655e843e959f17d4567843e82231d5c0884b09a3023dc2575cf6b094e3dda574c1610421103e279840e95c7296c8694ac18026303a55ec5c30c7104e60558138952b13c41ae4a87952a2a1a331d2810d06198c9534ab98cf20dd2544c6f91ad5296652c8ab881db38b47018e1f1bf203b4713495192a22a2255ccf6d1ef92ad666c8f52956343546524951896e12b44a84a978a42333a54ac4ad096e40e2546c13109ba29fe3aa8a7e934326845c243bb993203fc1dd4a899b2612c424e9068950f40cc258903e8cc31984297852d0c4a2aaa330caa50a6618945d443bb87760ee43308c8085870b0c7784a858a4e287c1968be8846f08dc5ea4a81957a149c55a4a7f8eba1d943054a7b83ca06543ca4a5b94b603fa200cba5154e2eb45bc894d080119c633888b294e733647bb4a5b9932443252cc4b709463dba52ac6250cf929465d48aa5079e2dda3b4c75d0eca1da43054821843a2082526caa7175a0f3c5bc46498c9243924f5c79522f118564f58614948b0d7456f8ad3152628f250aca151199290e90c80b4947341b425e84a71e091fae444851c8b0f161c3f5463b8c7634ba51ac6af0d663ab2518cd1319361602516cc1301be312a513c35d170a0dec5b44a259c0a037c7404a238efe42d43bf86b4943b028404d4a1b8d0e1cfa50cc00b042202840144a17857247ba50ac0c3017a284609591789417005454b4a09818a02fc0954a0582c6280643b926093db43747424881a5fa0bea093c7791102049a1d9ca49149a28c42d38a46857f0afc06f8dd3097a38ca15fc2bf1c910af61d982bd1dd527ae87e842a8a87081c2a149e9894e386a4f1c35d170a0dfc53449d58eba171a148c42b052206b24ddc217137526a6112821b13511d4606180bd0ea1) (ReplayFast.packedGroup 6 0x792062c0c50226082c0b482d7a2462882105c0c5041649942d5425195ca2a442988ade841711cc2d58169098603142378439212a082c1cd85090a02460c2708755237d082e1c38a20818b05a428784690b560e1c23780c50c4204443c487410d0e176c280825104aa099c1ae802f1082240457040c588de11a42d5838702d2143c261850106ba0b5c062802f06ba2b9451e8a9115a62bdc10540c583ce03146d8822b086a46fa2d5c469080605a49d1841d08361d543a981f503ee07e42db84c3262a168485792210b5600640088015077e0d3c221935a886b078c3aa81930332218c24c843492030c945614469944205a62348097146228a40b4896d012e0d743118625056e1d8448082e500962aec12a88410b8a41744d88b60920327244804a3188d2025c2878a3112da23ea518c4691453025c506896da2be044a324c96d0f860c947914469812e1894271846f088a10e42328473260a16dc1728a29083a106c3a9875703ea07e428d83bf062a140432484689453025c23793050b6e0b9423984450c4a143c31b8a0d11f63b6c51289708a87150c1b84a138a1626a6189856c933b276c58b832d15fd114e11089a881f70d341a580fb22c90f2e2298b7107962b5a4a5c2631695240666c8f4a91e3022447848fb8f1e452a3b4c7550ed123e611289f291e70894959478f8f1e495c9c392690eba1d942fc85e1080d2316717912c8fd338542538e0a8f5b2ec40c6818b06f62ef23b0c76114d51e3e92b826305360b941418373011619e2366cae321c905a692b938704c60b940b4437f970e0dfc53545b7888a1696221828c8a4f0e3c143830b2641145e5b98be1170112fe5b88b8316c212fc5c044ed9a7206643e843b78aea4c6c4a589e6841b09943d640b7816e149a0fdc7ad04d9025e0cf84470c4a025c3f481fa812f067c1db820d012d0ede04b819f0b6e09d40fd827b01160e54409844500461d5c66687650a1e4b2c237882083f70edc04b81fb0c4a4b245fc43b7833e025c0fd820d888a08d400741fb833e02343118097033e143c39085b70c4a0adc13d82750a2e11bc0fd86590cfa1b4c1018839041307f419684ec8407336458441fb88de025c0cf827b0c46143c39082b70d461d7c3b285a4812f067c22285b7012e1e3c52a86c50d9a067c13d846f0a1e189413a83950b8e22cc32c883503f60834202820904060edc01082ac90430adc330820f124d1e3e04b819f04f610562378a30812f16dc0cf850f04ea10541ca809711661e3c3668835081228323c7c19f0a1e16dc13a8415012e22cc311861f108e25942d2c16f00861e3c97680f30ccd10562d2819f04ea0ba418980430a1e2084201841507ce1dc22d2c19f08de11cc042850f033e05bc410811304561692410c19f02de09d4021861f0c460e6c15c8b0a9027022c46286bf8536287a2dcc49f0f1d16de21e819e876f0fcc20283b68ab723e40ef45178116296468d829b118913d65358a13135d0ede10883b7087d132e3788347143d11a608982b70cc2204a1cfc5b924f10dd627a899c868b0c442658312833f11cc0cf423393f227fc4e2855b13e1067e0cf84430a1e067c2ed8625068a0e1c1ca839304fa22cc33e827704660ba420b83e702260dd4026840308d214fc03f8a1f001e197403b42338cfa0adc1cf8ccd04561d5c2db88b521b2150428b82328b6f16dc4809191062e4d3a2dbcac1269e0c5c23790908a93145c479439f88de0dd6330811314510d160cf84430c4a067c474819f0bc6067c312827704fa0e7c174861f141a143c2cc8313062216dc100820701ae0d148f8878107e605d435f846f12a10d16188820706261d94378839b068a466c1ba804d07e61afc0ed8950873f067c2f186250cfa28341cf819f0a9208a4237843b0c5223ea2a4c19f04ee09f41cf839b0bb6166417a85f90a1e0ae4237909506ea1afc4a8439f873e2832200c4eb17310e7e0cf862504fa0bd414c802108de2a1a119c23308020e7c57544019c66129c71542339f5e129c7d1419f833e0e4c41082ef050e067c1ca838707ce0f6c1f48255056e181c119835d145a0b5c4838841042e0ff40c584f114d22da42a48ba484670d742008a2d05ae241c1fe818b1082085c1198a6916d215265d48b8d0d1a048437785491b4908ce8cc855b0465145e66c85171bc52086239819f04b2067c1ca8820945b2a6c519905d154920860cf882108de28b2409c35d11e610044098325125129663788d1b143d28c615b86a2945b4c1433083870c4a28a633e88f3102612f48594a1f8af20c424c5c22b102125ee29690b2904311bc0cf84031042012c089822b2122264a410c19f072a189433e819f072a0e1c237862506ee20824a2c26500512086143825502060adc0898ccd0a121dcc1ae88f3128a138c4bd8a9714d220840908b6892f742cc57b8b6f14de41745d449458a8229cc25b89268a4f28a42938a1e920f2d7c52f905d16ed23ee2878a7b0fdd20861ae88f311f62da45348821175123ee11292d714de3e8452e48f386ba27fc4f789af0a9e27e235cc77f0d7121064f789af20ba27e23b8d0cb0ee2210408b483d8aea139c0a248139baa037c72547fda3ca037c2c347978226204a35bc1e522c61ada36bc033007a372a338c00910790bae11e8267061619aa0cfc2eb033e0b946f2828680db)) (q (ReplayFast.packedGroup 6 0x16c40598a7684b71cfc4ea8a1a800f001c046807104b50afe58b8b1d14962bc4421877f22d5096e05b8a21072a00bc51083871335095e66e84da835306a44ee417787a2135a003c00702ee095c392872d016e0e54362800c84af05dc00387250e5a167c05b867f0caa00342cf867f0806142c1a8419f8c3a182a006c50b0ada102421f4007800e02dc1ca8a20800f001c1c9819e800f05dc12b825b000e11bc05b800d005e49ac66c85a8801b05dc201800d018a1cac39980b70a1e168415f400d82ee003412bc1132246096a006c00715160034062817708de02dc12b802f0d45095e39587330b4209f4857844b002216f421b4007888605dc0628257050e095400382e91582044c89181c5039e0e6c11b836885d3110c12b828704aa001c28080c502ee11bc05b850b0716133c31a42578a0205dc062872b0e6602dc28785a104ae0afe30e850b0c15096e05b856d0812142c0bb850f0f2e1b241cd41a9805e06a458e4177816e130c5fc8176833f02dc5104177816e288405b819f005e0e4c1ca838724d62b9457b8a7308860a1c12a817683fb09540178176833f0e4c1ca80c5082e100c05b846f08ca168468390af2616491c00a81bf122218d2059c225016505de1ae8a3d15be417456940b78c4a02dc177819f0bc6025c146808b011a021428786230c3e211c17482b702ee11bc21e84650dc2451c59e86e30eb61e2c15f869f0f1e2c442c08d1b04b60bcc60f830d1196249c19681fc85e7426445e42bf833e178c287809702ee119405b82ef051a022c14282f305d21b844cc91890cb61ef436a419f8cfa02dc177819f012e0afc046828d087616640bb8631226e0ba424c8255000e0bcc287861f08ca11bc1cf80ab104226dc3ca42bf816e067c6b182ef05d205dc04b8499057e0adc28783b711f616aa15fc255000e0f9c089808d226e18c4902822d21c60a343ab83150295067e05b82ef14aa10520bbc0b705de11140cf85b6816f189405b41699172211c47e40ed8b8609b205bc169012e02dc04680ed0cfa13fc2f1891b0c620a34172831481db023435d867d09fe178c0699147226e0a3417283bf215a46d458640b791f2178c04b88d50a1e1f443c7840902d2167c15b80ed0d3e0a341428071010a022c30f88b3108e196432b865b134605dc17a829b0616110418d846f12ce240408182bf127e20e40fe8ab5065a02da15fc3ef057e10340fe42bf91960afa1f7c8cb117905de23a80c902262402076c8f90bc6025c28787d102d2167c17282f1049a187c5fc80ed0226045400e80ef01e20fbc28d8177062607ac59e42bf934215f43b089850467103425f4177a312143c2cf825b0fd62fe489e85e311aa181c1388de708de138c0f2821302ee232c15f823282ef26842be855710b2213c498840d02ee4db2498c8cb1d0e08ca076c1690a1e025c3e888f905ca09345fc865b2312096c2f1878f08fe09c413280ed167a21045fd81fa81db025c47c88d505ca05a43e8824d17f244f4178825b0cb611fc13889790042138c232846f01d923e633e81688fa305a433e809711aa28323dec69b0a851aee6bb81808d3f176c13382848cc3127475b40e3843a038a2d2c08b05051266142844705050e5e47c8b8482d318940b4433787721ef44aa42bf8d76387a119c33713f105a61cb80c5012e023411981810b4a0bc4126850f08de05a408b80f512a108ce1cb85a505e211bc06282e5049a096404b808d0a1e10e4221846505160afc24c826711661a7c2718117215603cc1a3802101db0adc3038661046603b435dc0df1d2916962878397018a023404b85a5226e0604146861f0c4611bc21d8465073e1f444a845a5872e031404b808d0b490e5e04b862511da24c4160846f11aa16dc17282f103ce1aec1cb493191da13fc08985e30d6211bc46a85b705ca0bc48488315141905a6114810d212a05a4041818292030adc4cf48ed8bc61b82465ca9711da2ea245eccd91e891aee0898636866f27cc4ff833713e10cce35d8da081d3125c074419d833a0cca448c3dd24691f9e1ef87e68677143c19d47b1847e25d21ecc23d07b11d063aa87b0891f15a424745458a8a22f235dc2ed0d7502ee3c580ba8a93011c498451b89f22242167c787059d0fbe01183ee81fb0ddc46540e981fa03a20d6c0330359126612c8a0c857f2d2412c850f045205a43148a0c835706ac54040c58a92168423780c50f2e1d04017926b093209ec3399231057e274224cc5a12746106c24c84c30c4e4c2c0fa85f70a36124c4a844998b424e8c20d841d0986189c98581f503ee1d542fb84dd0a36126400a90ae8e8303143cb87410a921684237850f0c3e0b9404b841b083a11a40fb8755136219242a0890093631b344df81370af609cc1358de69203198480548419ae60a2a3cbc0c508de15243a08a210c4a0b9408986370f2d1d062a4846f0ce6079c02580c50c434bb44a845b98b32152a2a4c7410c4211cc23780c5005e49ac42083870a92044c3514549880608ac84881e7224616e42a44841a2be4e8c12889268e83188451044ed89da15a48ba4621812e0adc23780c50c422cdc2a08661124d188604b80c50a1e188447d8a0c8c430adc2d5c5410cf514265828df3163d11a620e8c23083510d60178ad113be0c9458f413983fe081c09c420ba62a130c00c416990c6) (q (ReplayFast.packedGroup 6 0xf943318b3d0dc21b048c4881c85ab143c38d880680bb13fc0cb81db05aa0ee42b983bd0fda1b8402e81d903b604340858197080a08a42878579054a156c403405d83b60ee40ec810d032e1014114850f00ba1d642ad812b053e198e9ce84ce80bb18c4050805c8ae710143af91471af61bfc2b943b9832e198c1dc42d5821a042c27f8197080a08a41499093128e24ec2bc82d504f2451c9534327864e0f02366c3ff07f62b9a275c21b0a6213ac64e46b78e72263a30ccba71115136653f84d88bcf11bc17d45a18aba0c1229dc05526990b9e17383148a6b05b450244dd8d36263a217c10b141505a60198168835b163c30a41698c82161401781ad0aba185207fc6ef079e334a01ec03d0072394205cc43f063648ec0f440038192189407f80b91d1600e432289b31a6e189405c80ff034a3a2c26e82b70006037c2228e128173032407f86450c4a26cc26e930d07da0adc38481a50a763a2401c81691ffa16847dd853d03ce35544148833105e20b485f87b310aa43ec05c80030c3200242ae85e721d6191480984e307da1c240d2850319e243e49da853525e61dcc943842f1fe514ee31283ed05f603fc32286251366137415b8709034a14ec30c8883106233f435b8169088a36fa35bc53b0a7a4c3407f83ed03ce1b3497386b721d6128c7fb46cd856e1c2467892ed00564ba229dc5eb01fe189498683ed0a7a079c35b84a30d9a43ac29d8cf08d9b454c9738ff68d6f03fc1f682b703ce3fec8758cf125da012c45e45a9a1d611da26ed30d01fe18941f685a909ba032429e81e7266a1b2226ec0c90c8a1a8400283ed0a7a27f484a874b09b91a9691d867f03d2196435e45a98192189432283ed0a7a27f484a81e718ba2a2c26e853ba5da012c17f4169812634a43e9922281ff316c312864507da03fc8a58787175e189462d80ff229605a41f6853b0df61c9c064888108ed14ee62d80ff0a76452a0b4c6750cee1e1c1f6850f0f42032484882fb0e4e0a740b440ff8a7a16a407f8501169609ac352813721ca18941f6850f0e8a48ec32d85810b461adc59887bb0682030c44b46b787da18943a285a901fe140487290ad260916a632283ed0a1e1e1c34d86dd0cee14ec393868704d61a6c3a89095021d14ee3c3862507da4a6a07fc64518ce316c4f18a95019203fc86988430c4a19141f686a3022a3614099826b0a764ccc6f3453b84e20bfa07fc62507da1adc97680ff0c8a4684442897281ff0d7431292ed01fe1ab442485a881ff093c07f853b0926125401185528a7714ec87b93b50cfd03fe1f686cd21ca0b8c4bf80fe8b5316a47bb88858a7603fc872932e9093162415b8cd490870fb431286b78186281a2efc72126bd176628787870bb2177c50d4645a61a03241f6853d212a424432286250c8e27f417d85e30fc609cc13e831706e61fb4402923b0d6d208e3aa8a36904302dc17f47eb970a2dc41cb8b8310922e02351c3ed0d451f8e31280c9189d1ade35b82b504522b02227c6fb1601105e20b85a3089d1f462b78567247625ba00fc01f07351ef6070873c8d5f024c6b045a1a63e1f4c6544289800e167c2cc86e106ba16642d0828d0b3e16642d08289256a10f466e80710dc200bc4cd42898b421664357808d089646e414446af8b3e16642d0802f0dc21fec0028cd91455174e2e986b30d5e3e023cbc0810f29198625986608f234364969928c8d8348cc144859b0bb21b023c7c79515151d860c691d68827208c209475b8d36496232ac0970ca91cae8788a488dab126c7a146c9a132400c24e900a8c8f1d5c323455987d2156235dc66f23c246a22cec43f06ce24522c1c081226d1456184806888eb08f4095872a85630434085823d0052218c50e424782c604340858229047a0ac2052c5670b0605b40b181710a1e04fc052810b021a091c35d82b18e56006c050878108e9091e2c18171027e091c683849b0da9091e052813f0b060e040b88e3d05621ecc12342b18bda0e044198885085600e436481d703b2389471b82c90e321862123c13f0b060e040b88e3d014a06942b4816d02e6091c71282c90a2a1b240ec931d22ea2312123c1a502e204fc0eb802f0a2a1b22052c13f0b060e040b887610ace05b40b18a010d9200e42158829106620b485d87b30fc61ffc87d802f048e1b542d0859d1c7a029435d8ca9263e30dc384839d079e0fd43ad40a582e238ec0b98e15014a026c94f83090515029616880a51c4a0ac4180840d0c820cc23b0c381185d1d6e1c08e248e570acc1588579121d1b561c08dea8d930e046e446bb870237f2351c53d03cd017602e80d88b4f169c9a890488d3f14f43a242e98eaa31aa059c0b305d119561f382fe8ca300bc570419f8e661cac0cf4401955a1002311c74d1b6d187e34c8c408c172a940838a688bff11c43a245b1877a1d744b28d8a8b4f16b42da8faa84b7169c12d45ab838a2ba22d3c7570ebe1cfa2becb450dc115ce46f87270975146e13782e30621136e31285ff08ed135e049939e899f24d4146449f86ba2b7c56e85a7152111d60b1823d093e026c4ac890288831e0c2b944178aca1e4220ac70524b64b4a200d35d155d0fbe1ae837b15350f46200835c871725a45b5417782ee19421b4c09705f10c2e3ae8753132d02ce2d880b285d316c4174821d141d0bce10a89ba85d3) (ReplayFast.packedGroup 6 0x174c5158f428337143c14c86fd077e0bd40cd824d0052156e1328a1e8a97024c6a045498d1a1ae22a2c7270e5e170a2a1ccbb085616247a3407d80fa355c4a745358ed21af2293c5f1227642c43f242958bca0a52291c2e31fa514762388eae852f12f43e584b920e508d60178234830b1c542c685ed195221ec85d81850c9a0a5a28dcdd9097a38f21d1c5770745145614985488a0b0a4c29a448f847a177a0e4c58f0391121e2948760814b15fc05243378bc60cda179c21b05e5073602380cb039a0a4c4974485844e23ca23ac3c30c6d11ae2ad81e488a3149c14642918b0a0a42224c4e3130110263b28740880b48542a142eb88120baa036c06d0519100e11e8a1887a7101422443cd8e4a257a1d1c57f091d0de63bc854486530df419440a58ae2029219bc3990e450cc68428932860714e4064898885df336472b40ff8a62344407f8bbb10b6181c14787c70c5e0be2172c3990dc10b662f0854a84d724ac2c0826b069900ae01580cb21050aae17f871305f109762cf80b70c4d035e8a38b3d0c0900f601780d71bb600f466c8ec081af035c78e825d05ca035c78e858f085620cc3d384471bb6126c76082ab1e220b94139827d1d9a0b6477542e5807e00cc760803d1bb50aae2228ddb01ae3c74221825d82d23c6a123c503273d035e06b849b1d81035e06b8f1b007a376c01784731ca208d606f80bd8b1219c481440918b1e186a01ec03d0a1600bc1388ecd01223b641898303159a111c78d86411e3a111405e4091888e3c6c1388ecd0b5e09ec775803d005e02349108f1d0b0a19047ee8a4b10e221e443a88030ffe43ec0e48eff119e0c0412e8379066100f601784471e3616240488f1d0c8208d401e82e31db2091c6144235888e3c6c0488f1d0c821624017842b0c2a20b42f685eb21f63b6477f861705c23bdc38c84631e2d02462238f1b0b1200bc17282ef05e23b6477b8e51012235840da8234848f21ec85d88030f7209c4766423588de3c5a06bc443017b3c4423787ca814b1a7445d409d8dda148c1d1405f840207e40f0404f83ce2a4200fc0bd2466143c149890b2462159c027890d0b66145402f827b003e091c59f80bd009e24349188567189203cc45a8a20803f07340eb81c3189202741498047003e03cc077842f116a16c200fc57908ea00a445390a3001608d400f405f809e02f49188567121a0764919805f055602f49188567009e16cc28a8445198d017e0e681c3013a0a4c023842f048e0b52027c0d7039a0a4c05e81d7066e0fbc28783cd0726017c0b1887713d6013c918824324660f4c57b80a487a702f406b81d7246619cc0ec874507a50fbe13d915e87a7199457243cd81ae075c19b83cd039a0a4c0238ac113264ccc06c43cd868a09bc8af4337817a2882033c02f0d11017e06b81cd03ae070c03380bd2462242c919850f0526011c19b827b04e2017c8af86e1000a02fc3cb871b0f6204cc8a5433781ae02fc05e81cd0386242c2878293066e1e54005844a866f02f406b923303b20aae023862081af02f44e14067817a011c0338a0b022d019e27180bd121648cc0338541046a1b8413783951351019e05f81cd09c602f4485850f05261e5450487970a92019c22540bd85da02f412c8bf4817b2fd40648293017a05ac06b80470ee1035e05e827b04de09f412782e305e20bb428780470a361d8c3788313214a035c32c8571066e076493284850556379a19bc6470cfa0e645fa40f185e20bb42ff40bd81822834171850f008e0cdc05e820101e2251418843378a1e28345fa82e3049e0bc4176804703f205b418883150f4209cc13287650ebe2cf401487b101ea199c33e818388e2191a05ec50f141a2fd405e804702560b8c92b8301049e0bc417682b7052602b408182110af203cc07a833707a609cc13882670306138c27f83ef079a11c4233840308d611447fe90050a0a3eea235c4a3200d114632093691f6e203c7f244039c1e404c0b4901487df143c444846b0a390f3652b8a27079a2ab41968ab687a72fd404680470a1e04ac0c1844305150f3652b8a27079a0f4c1968b7921d20fba1e9ca27153e43a424387ad177d0f369b4840d0f062a7c1ae87ad114902f614981c3039a02f43ca800b0c510cde19b80d70c310f161cd826f16150c9e3aa875d0eca02e2155c4570d490a4e20484031419072e1ae8b6f06f62e2a061c04b215a168c6c28c0b01861f3a0b2c2290a1e02240418165039623420bfc2290a1e0b4c95788f1227d04f609e8b8b15ca0f145be413d8e12332c1e683d316e1028e3308c1480bb017427f891d088e028a061c0a300ba13fc36884470301028e114805d09fe0e640bf80a30452143c1f08d052322030c09540a3845213fc02e880d07321b848a3817f040e0a4c0c080a312461fdc043813d0ad90a4e0cb83268147143c504405d8732017204cc09705fd0176086810b09fe065c202822900ba0b54331876b014602641558293236a1a6c1a182790afa1b842cf8476855710140cb86630ed6017411484ff0216043416a809921220f84448850f01460aac598857311461014287870d19fe15c42bb85690cb61b7c22884768cc70aac1148405032e13fc085810d05aa424c2f185738dc2451c8a0870c855708a4202819709fe042c08682d500ba027405082a505560a7c95689470abe))))) (q (q (q (ReplayFast.packedGroup 6 0x2e42d185e50b520be205cc65b07c60d3c011873908460d2c39b867f0b86179423b409b8e6e196c04d83e3033a0d3a04dc65b0e6e02e400a8c850026004439c85e508ee03e418c809b0b46299c0b3822f08863b8c32d84890e621ca411f840905a217ec2df80ed051603640ea4167848619fa04dc7370172005460085e50632196c24487310e520d04097809b03f24c940b3860102e605e4026416786d61b6204dc09b02ce01321a0c7370bca02e407c8113088a013218cc7370cb60d340cec0150171046623085268173179432d873908ee02e42b38119069a1e4401184608233179439c847702320f8c1d783df06820674168836b063215b20cec7390bca11dc31281198e721cc432d834f0846067205cc7390bca11dc32d87310e5208fc08c834d0f22008c64a80b88233179439c84770cb619fc32d84890e721cc439487cd09f2125c08c819d1dc618961f1850a8c33178c91f45e581f217941f18a0b0cb60d341ef87310e5218641b5800c8c330f8c1ef83af142518065a883728bcb03e432d834f0e7244348568c251202282a2e1c731130d06760118461130e159c0ce454586d60a12268c1910de6113a00dc0110036007416a933281db0c04066872080c30a14146806101d9123e0b08780889f4ebc8ae43f9a75e497a1f6d3af25c907ce9d781f287cb4ebc3cc43c5a75e21ba175d3af10d90b5e9d7886a85a31cc4394821083c7103c3a340f981f20b5a0cbc5e511ad064e0b981710519050e21f865e8263424400f814281f304c400180f90a1e448c0c980c30fc6012c2d1923b03d20f12061c1310006064c31283ed1582030c137819705ed030e098819301f2000c56086750cee18941f687e30186007c40282fb091e180433182b50e4e43320cbc0f90a1e04c40018601117219dc3c386250a8a170c22782eb243d064e06486a28263189411483ed0a7a032498287a325060bec23b810b021a083497e40f9a61a03e2088c08d198d03e637f80f90e1a08a429e869f07da19145a48111041a064c08581e281f3065c386853d0d3e143c07c8c4502620b4418941318d3e14f40cb80f90e8a1c348b09153123e0f94046813087cb14f40cb80f90e8a458448f8634832f1c34114853d0a1e065c59883e5054a1c540f18d210f2903e607c850b0e1a1a7c28784d105a30c54132820701aa02344f540f98e1a08a429e85f922c20fe437e92ad05a2454c0f08619013603e44a847158df630d2389c7870bc61ef2386d1230d3e000c510469f8d3e0fb416b469f800e1a7a37fd1230ad91bf605092108dcb178c1464131845245e44a4813101f10aee25b82ba852f1f2c14b85df1e151b7601789d08d831e0c8b48f3a8a2b05840b585148d7f00bc4a7461d8b3e1cb430e85bd0b0119c607a8cec8bbb163c338933c85df3b5c21d82ef05a6037c66c8f3f1ece3d22169ccd91bbd0656287857905361afa0bfc2d3032a05fa029c05900a5057e287810d02be177235fc12b03551af6014848d12cd1ae69358f9102f91a961d7859c8b7f101c33585bf1bca1c841a181748a4f3b3c7728ee11c86149c76f432782260002166c52d05990a4e149832685ab0a4c16a41658526059220bc293082d02e614980b889b30a4c26c419f8526067a2cec2930b39075614981d485630a4c15845ab852616aa267c293099d11ae149846a8cd70a4c55e466585262a3232fc2930cbd100e149840286170a4c1854601852618022fdc2930bf51026149840882970a4c0a546118526184204dc2930135059e14981668cc70a4c372431f85260c7a1a8c29306a11986149866a8cbb0a4c49d400b8526002a2dec2930b790c6e149831a8abf0a4c2af45f5852617d2326c293122103e614980f88c6f0a4c43b462f85261972310c2931069186e149881c8c330a4c439454d85261d9a25dc2930a9910fe14984ba84230a4c21f41ab85260842013c02703551856298821b1a22442c0de45df8972177a0cec023247619fc0ce84608c0b312442240fb81f63b221f8c39909fe31721c8c0431815090e1c882430c090e4661e83f100ba0e441fb43f187220fc2302c3630ad9085610a8f5e89df13bc8e445ff8026008c10645d38026174a2f8c3e105320bdc2f3c26f049e093426545e58bc624622eec293045225da2e9c0230d7d083610688a6806314c401845b3802a0d043d745b185261d9c2e1828a8b5f25cc25884b3007912963ac920a86cb08a440843058cb22d5216fc2df216d0a7e0b992ec847b08f4014829f215d05463dd82690b61014e14983650cf900060298dcf000209c40a8407b8b1e437c40040019d8a174c77a858f00f63bcc32080011d6a26e425240018ba63bd403d8ef30c823b142c780011da23f7443890bb10061ee2000c07b1de63b142d785d31dea19042c78fdd096a177443888751c8a000440190fb18d20c1418085e50b6501ee03d81519d6a00fc25287e11062174c88e8ef480f7014c13f8dce80a7174c77a805302d23bca029c49b1d6a09f42e98ef50b1e445441987a70066126c75a82731d8a014c03d81511db5177e25b803c82a3110c0a845d3800e3b6c01780b708e6391401c85d31b9e037c05e8ef3088606040a889aa8ba7126c75a827f087a11147798eed1dde16b447f4081810205ea265c299099516c6150829f1225163681b809f1ea115fe23885e68ae7) (ReplayFast.packedGroup 6 0xc4c137839304ea1e2431083951ab20e1c233850b05a20c4c13386a7062a035407c87390e52143c089923b08c2013435e422f84fa48cc03c422395ce0cb4578421f805e14220d8c77511261c72027c1030a3e06c402741c980960a7a0dac0f50cb208ba0cfc173022603e4653415f8b461f3a0a5c9c513fe27c457b89248283020c0448956825f178c26e40eba59e044c03c40b183de0504283403d8cfa2bdc01e403f89f2112a016c8d500a21922002c005005a383422382711e8600fc0178c630fc220c42a14005893200b4706800514ce04bc0588e8508e2007c80584b900f102c605b900f00720adc88e882d21f603ac0e480b11ff2118c80540eb8c0e00b4706844726c502c601c82b7223a06b441685ed21f63ee430b82e10e323f9a016c6d5005a02c4339900e816300cc2c7842b105a43ec36a802f005a052c80682731f16446421d84671fe23fe44b0814e805b1b54017815f201e02dc0a5900d02be403c742802d00e227b4139800508de11948058ff901d6024c54880b101f21ea469288db21763ee4327829482bf01c44f6814b201a09cc9b28f8a8297052c0b4900e829701c401784731d0a27b405e412f856e19ea075c1b1036a01e468c8fe680d3067c0ff81f7029609e41398069025e03ac13b820702be03240c8415f80f2057c091419f80d204bc2f1827701d601e40fb826309ea28341ae81070836194c59b8aab078634ec552415f82be0642097c27304ee04bc13c86e4825f110c13b8069005e49ac36a40eb81d603bc0348b3e81d7110c2f1802f04f209cc0348277032203ac93589ec81d726ac4ee89db09ee19ea034c21f02c603ac13b827303fe07dc13c812f099e081c285831500d2142c2f1819f05dd087e13c8277043d03ae13b827901d6087e221818081d709e413982770322058c13b81f704f208ec06080ea832302dc177415fa206106c3ab82e6824725c4629832d190d044601f86d6819b2b841bd83d1175900964298b8707f6252c5cc8a6b043e048c0668aa713f600bc570802524ae2e3c147829901a22de4998818b02be07cc3a48412821f492c19340cd8ca2009406640f781f22eb2066c853170e29ac10f826306020334001925706762eb4147829916f20f2442b881f102a0ea419a813306de204c663402593f62e3c0688853170e088c92b829916f2252c5cc828f04c6044407c8bad079200941bf83a706ba064419f810f173e443407b8539156104464fd8b8f01a2214c5c3822324ae0a645bc894b17320a3c131833b0a1e2a9c998818b074e044450b43a7970e0fec535837f02460d740f9833f102e0e9a1e8c399011a13fc2f188ed0c62165c33b87a086f72e941e88aa709fe0dea1e8cc3d14420e64211437b987a0d8c1cc89fb129a00bc1bd91f716f10dee5c383d50a621dec4fd8d11005e216442d8ae1017220fc4468b8f01a20dec38e86690dc21b7c8fd831304f218c21bdc74f0dda11f45cf844d23f100961bb8b37170e27ec5d2822501f22eb422a842306ba0dec5b582631296495c8cf83d1051e0a6419a91a9004a2de2211cb37170e03e45d6805d16f20f243778ba50f0a27ec112842310b62234236871d0cd213fc476446d8a5a2e9222ac377166e2832211cba50ef214b42aa43af958627441928ae086a3328c8bc419f816e143c14485f91a4a067c22585b906a20ebc06284df14410ebe0cf844b0bb611bc22a8950833f02dc28580b7087a10ec2878289075e0a34420819f018a341c64943af86161cb4310861c875b15342de844a86cb1664981415f831607cc40b83ac81b3057c1b2407980f203642378ee881b301e406c84711c85036606c8ee700f200bc2318edf0bd600e41cec641035901e61d7839d1c86108c2368dcd01be12247738273073a390c017842308da37342328edf0126253c3d5824b01be00e403c8ec288473ba42c7839d1c8600e4215882b105a1e4c87d80d91dce19042d085d081b3111c21d8dcd01b23b721d7c49b1d650e7677284731dd200bc21184671dbe17ac1d78dcd134e0e7448487191db50ebe13f83ae891300bc05e446d805e1024211ccd91d65102605b9220875f3b9c21e8edd0b5a3ba41d78e43005e19046a9887521f607242338ede875f3b9c2d68d7924190e761ce8eb318c61f84418911c873b05a44828ee68723044c01e436b820e0dac2978f9d15e10e0e083836b8a5e1b021b3c4f10d750d3636282d10cea19dc390434193e227144fc8bbb13fd0756881841d03f2075219bc0f90cf90cc60919186863302d45c143118e4e1cbc1084243811a178c19b828c847f15c432b86d904d908be025938b01f2045a0eac2e1062101960648064839b214432c916e833b0cec489417985fe0be41f081db1a1d05b61ae890709a628b45dd838282cf09943c0406582c605b431b850f0a0a0734032879482333a9466c8e5d1bc63dd47ad80d981be3d9a05cca0d0532288204dc0b90a16196c06c867f0b4648fc04d87310e520b4408c844b051a0d9c352859d0fda0f7c1cd846d23e20c5208cc2d10cb6036433f85a3247e023408c83670a89046639b85e501f20e4432d80d9047e1ce439887d10172221c1a690d90f2200bc1ce83af07be008c34492cf0736046206cc0b901361ce4398872901f203643e686630fda43640178c93259e0cc206cc50b01730f8c39c84230e6e)) (q (ReplayFast.packedGroup 6 0x83c002406582ce065400b80a9011a03e433e806500a62bdc7fa8e1520360b14746419581f22ea40ca84f101f2005c05480050397058c0e1931a832b005c054808d01f208a45178bdb17e64c745f384e5000a058c0e1832116b9005e0b380f9002e098c98d8167002e02348498065015203e433e81950a1e09a43ca808f00a606943038593005e35820cac053027e19f457b8e9d1d5a372402a85850701005e30381670152023407c867d00a6295c51381cb0896058c0e1801700ca0c744b58229032a071c0ed865d05620bea0cacaf712f502a60468229263a02a20b3c08d00a60a2a054c08d00a646e414540698a1e059a029c08d08864d842f1810b021a08a428780f90cfa014c1c9825922062cdc884913705aa076c1ee875712160d242678b11055202a416c84ed05d1014e506843b021a178c07c867d011a110c9b0810b0452143c0f781c3226e0b5498e8053046e2734034823b03b60654017896a8477254424a845d09d908de48582730ba507be085810d0af208a4287827d091e058413b81690a2a1d64410920a8387143c3148780832b174c0ca827305e906e62c68e9281fb427c07e8004805300a413288a6809f02b402741ab8e06258a097c38f025d04b62748330810304b404041a38022156a048c0390121039634e83a28137026c0724023804616ca0c8c23b04d505f6287825a82f308e420b416d83461052048c2cb012105ae3c387bc82d305ac2d5415795060cb453a414182823c4c2518f04828312e46cb40a5828244da04cc7852332041c297821b14da037c42e885b0f821f1c0ab81ef037101b67f986ab1fe9018e00284b300f1014e06480bf00c608a40e1842f05a9011e1c58b86802f2c9c538835c802b0054029838f002a014c1c6811300da05f400a804b008e014c0218237002e098c19d85db0bc2160404b8013002210ec2218ad90f1e0462036c17d008e012c00a809702f2014c1c68112802b014c0be804b0086011c00b801500260a0c14682630bc6178400780b700da15dc3cf84430876439408c883d11522a2a036c2ff05f20ed43f9840705561e32029c04b00a605b40be8047014a05b40be804b008601b404b802f02e6026466c8f731bc605a47ba409980a602641ae84f113f102660b6805300da010c0258287008e05f41b4809907261db4086816102d60c240d583c306ee040c0c38191052a0cb45598bd30a5e110214acbef157e2f5c0e7c52f2299064627885c480db014c0b6817d0096010c023801704ee025c036833b03220e4c0b985e1087604641cf89cb039e0a542738bef065a2f4a14acbc5065a2f7a0e7c4f109ca2f241968be48323011c0b6817d0096014c052c39b03fa044a036c16d008e05f4025809906d2025c029817900da180c23b843b0822044c0be80970096010c02383930eda0462036c17d02da025c023804b02f21724029837700261fcc155857513ce4c6c242836680a7178c0b6817d0096011c1b48043009605b40be804700260044228805300da112c18f83b50131014e0b68399022600540be82990692010c025828706120a740b68053073205f402580470026004404b80992692076c30887a108ee0294230405381f200440be82990086012c143830908a205b41ca839906ee00bc0238669033e198c02986e7033202641e181cf03b6184422581ab09aa080c0c885c509e60a5453c927b14f90a56196914d0a5a2a3a0c8c9f909e627044da852d229905b60be804300960a3402380b703220acc0b68995144e2a5414a828c82db05f4021804b051a178400882830b7609b402380b705f20c243d0864b10420acc173862f0f1a106459b80110086012c14682830b7609b40be8047016e0be414c828f03220acc12a843b088605b488382be85cf010c025828d056605f405b804700220a0c2dd826d05f2178414e80170876110c26c82bf841e0462159c04300961b920fec655166d05f6510817d03fa0e4c02585b682fb07f461e92050f1219f40178c2b00860e4c023910902fa38cc7d98ea683fb0a44021804b03fa0a0c14fc263188d07f6021804b05220a342f1804300960a440fe4295888610ec08c41fd83fa0a0a148c02b188d06a601781a884f3227c00242758aca15c434b857c84474b3c1c8402b944200ac1ca8393070e00bc5728adf005e2b4c1ae81ed8a9e28f206ac02f0446274a050c02f1f86292a015c02b14410136017899c80570e541c3839303fa1e241c3850b0056001c1c9839501f20ddc017870f06260c5c050804d04fa0a0406a83c3015a2394935849e81ab00bc21d844324d60462026c7e70566159c3c4802f01f21b7402688e524d64b3c08980d500e2111457982be81ab142c14387fd215e0054326404d921a1b1c143402b8f12142c310802b0e6e167c210870f03f2099c00c402b8a160e4c1ca8789070e03e41bb804d08421c3c0fc827704ea09bc18a802b196e282c9b590ed24760aca015c02f01f21b7406a802b01be4b3c08981ec81ab00bc07c86dd0e124c4484192cf01aa037c0f6c2bf1bae19046ec40d59c9a393c32082908057102c07c8301005e4b3c0898e4d1c9e38fc015864103d9013639c83df072a013491d8604809b03e42858739078600bc548839305e60e541c38377062a0c4c1008255009a183c93592cf08ee02b41d9836b15de0ca458c404d8a16) (q (ReplayFast.packedGroup 6 0x9e60058d3484ef00bc96781dd144104b62ca812c836306c42b1426d849a093c131815484d72e0c9688b7084d30a644a1425b87e60084000423b8226182c03c4237a41a44546df422f94d222645304223a026190480a41cd8d32073210cc3d707ed08565bc8aa7175a18545d2420fa3be4a148e3420d8042132c50641a18a7e118c0d0420396f214445cf41c5805e4b3a0d4c01525d90676311838482a30a64475407784b225b403b407f966e4b6408940778a1a0a5c03b827903522cdc96c9251083a106c0ce85130a7e1d543ab81f703f2093c12681510c921e8403f820c82a3143c1b88a5b02a244320d4d2d90a1a4e8c8af81c4833b0a5c2388820829b2b8456581a913a20c9451d8a93158905161d2831282330f9c4d240c78cea03b425d409b88861b44063828111d2026c39c876504fa001c21d84710232208401786b8818f1b4433e809b0da2067204dc59b0da209f404d84431186031c0178202818f143c91d8665041d026e148859b08861b4410a809b04fa208413b85db0876031c00385cf05ee08640a2814c84331b4491d414d8a1e160415a865b21da19f20a2c44304fa026c41084710b361b4410a82770bb610ec063850f000e30842c08657224a19f2063c0070b9e143c1bb866904320e6c66e80c70cf2051461085810cb6053204dc6d10cfa1b44398809b0a16197a04dc27d0da2026c1f4867c81371b442cd809b073609dc11180c1018e143c55c87550eba1d940a142238da209dc140839b0b36026c10a912f0226001c9a386d10b3619f426d89cf0676174c15c8ab8842b1b4419b414593ce15d419e8144833b1cbc32f418183020adc1118dbf0072067423784631c2638242c780930bd648346b092e91052069438490c1273e140c29f419d8302067405b8e12833b088c3038214830306747098237033a384c2218005045e48cc0c082731bda00bc2f1843b1c0e1fec2c7870b0982184a10ac21508ed08de6ef82231b7e0b7416942238446018c00f802f05a5088e0ce8e130b361b3c1118e0f046e01e4254930f1c1508de00f912f1bbe0b4c16d8e048447128c25c8e0b125a01e210ac4631c1e12b42218004840b228c8a34081a19602020f2c02f22a907860898c8700f1075e2f183951155072e55285211545071e1e586fb02ed00f6384803c80d70bcc229806a810f002c1148081119a021c40841bf8f0e17645d740d9822625c403c408980161fba041c083011203620dec529173900de00381bd016e06fc881878b266e00dc2378296806f06fc88181bd016e130c3a9841b0a1e00dc00583f5014a071c1e082891a49071e341808d21c500de0df841b22061e2c0de80b709861d5456380370226076c4488c97016e022c038802f08ca0a246928405133506fe05b803703f206f40df819d0b3e4cdc185820b0f16228461f8060837f02dc116822b037a23b40e24037837a02dc01b846f08e611940df8365030208b4318913721c648c410584ce837f02dc99b84c3018a4cdc1b2930b037e07148ce8755038e48c4146843b089200bc47a8926838f4cdc0e2822b03c208041058c46838b00bc0e1cc2b044506f607c846f131a1e249028113052d00de3c592eb06ca00dc2fa86990bc6210201bc065033a00da032c78b00c900de3c58036836320ec9cf419d816e178c99b8007131a28820cac00b2761014e10b88f72216014a0c9c00b040905fe34a866682e746b488591b282e318ac3c1928682d3302c0058d8482cf002c0bf416383161bbc22741618eaa15ea0aec6410ca1055692b829b033904f609e849b04fe3e0a09ec155088a04f20aac49b04f63e0a09ec0fd061d04b62c89226824f19bc376868d0361045e5458004821b002c08b410b86fa085204bc15501be499c0ae408f9bae037c726407d8a5e14cc5d440698bbe3c52032c8470dc50176243874d0259014e298858b015e06f200dc00b1429005e1c98b368017005c1cc80f90cfa0194085810d02c201740e3930700360e4c0b7838d02e6014c114850f027e112c00584030f2a0ee4017808f027a30ac74d807d1c490196085810d002e058402e81c7260e006c0b7817300a608a404b82fb0806112a02ec017072601942b6805d00cb005c00d8229012e032417d81e5033216a202ec01702c2042c08682290a1e15e424780690949006e00b839901f219f40ed810b021a05a42bc839302e60eda00bc053021604341148017166e006c2bc82592206076c0eb81c507ba1d5c2af8315051a458490e84768037006c02992b48037017400b8b3700a6042c0868229003e48c42b2856700ca07141ee801b05aa0abc0468631220e22dc0554065a5b2005a02ec01704b201740858017166e0f740298193246215a4456405d802e08a459b81c502e2014c0b192310aca049a00bc01700a6017427f82e5021a042c59e820d24664ad202ec22900a6005c0b3827500ba0b9485691b500ca294a0b3c4ff002d058e0298192824f186c14540a9970e0f245bc40658c36160c13640178152059c00b806502c6070c1ae819513ce138c12a81cb13e60e5c5938af70a5a46a40678c9d024e21641e186e70e9e1bb437787f917062dc418381992399072e2718227039607be57b852d19121d3409341cb89c6089c57b852d081a32720cac0f90152072c032c0a9011a014c2254017811a08a400b8065220e) (ReplayFast.packedGroup 6 0x27744ed89d70efa1a2c029862713be19bc05d8d130c76276205dc02f0c0e2a4451084eb07860962029c9411441006605b8a21016e00bc01b84ff04b248143c48c2b016e130c98a83c3005e2b842718607003210d41668aca8033001c04683650032252468c85b6806f02dc01b8a20807f2eb44a68aa700a62de2013c5ff004e10f4222808b007e016634c8156807f02dc2f1844504ea1b84579875b058201e40f1878b0c420162013c5e30bfe034c146826704ca093c1268027087210dc2e080e50af9009e06982670eb6178c146824d04ca07ec12780b7007e112c01382990c5a0d1c07486810c6a045423181aa804f099c3ad828d049a09940fd824f0bfe0c0415b808f0aee0744063831b004e02ec886825b1472479406487fd017a161a063c65701c1009e2bb84e3051a093c03c82b7063602ec0bf825b0922032423084770a3e009c17082330001009e01386410a3608d4727408f84ce0d2c08a87a1052e0804103810109261c044ae4059816e0adc02c8271049e0cec08a405999b23af2013c08f18f9003636186cb09fe044c006802705920afc02c91890a7e096c31c90da804f00343618439088613fc27c80270cee031a013c11308de118c29f8471004e168c091825b0432107a013c6810cb205b4091825a801b13fc08986c30d9610e42218027141a031c02c86811afe4624310865704ba07ac0778de502460034132824d04b608e40ba40c78cea031c07682670b8d009e27f81130d96111421c844309f21aa42b4859f0b4619dc08880ef0592050400083f7056e0b1427f81130cee1b2c2cf85a301de0b2412d85670d86009c382866b03d5050612d83c311a6009c2498ef91e2616b40a042c992e2314c190892881df13fc2228439088613e4354812304b60b241fb80ef00010b2615b82990baa009c162cef91baa3c4c60c8eba83d71b4c0f542bf8d8619dc33a86d308861adc18880ed03d637942bf856c857300bc66c8f7b0c823de215ac6c50136001c2cb82890cee03b417d866306220a6c14e86f9245505068b8922f02810ace67e82e3105238e47ea407b805e190482d8f7900f6148a07bc0a901ee4da2158d1ed14d50abe2e986f101ca09342d242ab8202226a154c23907790a7e1168393011a441a14bc3090f410a5645889f084db143c13640c78a1e031a0d0c50f034101962878064814b143c05242058a1e0812149c50f138d00a628780288513143c1a6424b8a1e0b6211fc50f0a6908e628789568273143c09c42238a1e0dba0bac50f02e907a6287895a8177143c05d41d18a1e19820e4c50f118d071e28788888367143c2eb419f8a1e212a0cac50f108d05de28787c482af143c96541478a1e07a2099c50f0d0d04ae2878678822f143c09541158a1e1602077c177038e1d0a027c501022d010e383832f065a0dd40ab84e706b9006e07a8043032a4bb2001c0030936378400d8e1d009e00040cf81c913d23892027c0030936378425e81471c49000e0018e1d0037126c6f0849d096612c470d8001036a3892001c02f0006006c11c8dc108c63864049846f1c46092c906401b8936378470f8c271c4a12e42518001036a386a001c49b1bc204cc000804b0a1e013c00d80031c4a129c9768e1a8007126c6f081330002012c287804f0006006c2d1867d271606d45609333052604543658e1b0aa6218c07784a31c3e074411f80d2826706940178133021a162411c8dc10206079c23186af1c31013e1118001005e08e46e0804f1c3e00e4099810d0b1206cc711870b10661ecc2318e19012631bc0d2824b8bd620a441690c121f611646948503098d088e111849b1a0e37820d9c4b9036508e624d8de1003e000423884b91c3d088e711813302ba0432099c133093637820d9c46f1c3d04ce221827d1c0a09cc6f78e1d026606cc71281b50876386c70b832306a60d543f68e00836738742f1827d25e23812099c00109663872065d1bb2419000e00d8002817f0bb489985670092032c176850b017e09bc1898c46817f0bb44828673184a02fc0178ae108e2088c25b901d02ba406a065c547144102fe17680bf04e244cc2b380490196151c0a28c46819702fc06582ed0a1600bc1388049142615b44b582890266229a065c905184a1c4205fc2ed0092007c11c8937019602fc5088a21005e077414f8a448197142c0658cb7188d0616164818482ab307c7924147895212cc70d83051c390436154810d1fd6001c82081550b1e09ec1378e21028e3e620aac2971d2d0436086800102aa12cc81a4155821a00040aa824b1d2e06cc4c887b304963a5c231902701261afc2228e2084970434000847102a906ce086904108de00040aac4b9207504360aa8295021a4104710801f1d2e00bc06f85dc821b0a540aa8e210366007c74b80df08ca409c04986bf0f56092c29d810d0872408214ad28902ab0aa40aa8409208105560aa82a904e23e6400f8e97087a023490690211a8a20a402d85b51fbe200c3ec41b388de40ea0aac29506ee05548af88211441055622283ef001609c4021903502aa06d424e902c82ab0ddc28786e10366206c2ba824f02aa452a154c49b1ea90436256903481e7012c079810d1ae10a5e238903b052a12e40004295805e007c66c8f548523290458192b115cd0a2647090ae82f348ec0bc42838dde0e12140c00b06a1)))) (q (q (ReplayFast.packedGroup 6 0x1e0c2338471072e0064044820f0ad632d424d808f0fe200cc2f1844306ba0154180858f029e0e0482e84f716c2098c7d44033806601ea047c2b70b92190415982b8811314bc5c2408393ca27ca02fc08f013a2e141cb816700be147c29e8b8b0ef22aa442d888d0106147c1e1871d0dda14e45c1408380be14f45c5800b05822bda02fc00b0326017c0418088813b2e141cb84e309fe13ec1ae8b810efe1a2c2ab885d112a02741bb8db701f22e2a04ecb8509fe0d743bf84e3072e155c42e884d011e13ec5c084e3011a002c114934505022d8429c8318811f032400a4041808227cc0578ad7015a2e1c50680db16fe026c5b8818b07fa18ac4f980af15ae02b45c28397003214bc8e3820f10b21134047835d09e20f9408d809d0a6e11da04ecb8513e614bc8e38859109e2dc43c18b830fd609ac47784810d0a138204dc3e30df6066a047c019000e00343c380110bc60f8c472861f0fd501064f98b87085a2e143c1839716fe0344315852f196900a65c2801913e6001c1e183e316e2062c8f18525170600344334027820e46aa008c011000e0fa41f584ff09f2138c00c83c3001a1e1c09785e3072a05ac28f91030426004c2a8885d10b61f043e3802f04ee28f44e88643012e2a42009c02f15bd004627180f90022006400383c3001a1e1c28f873d0e261be41bb8401039622640de4011801a04bc07c8007078613fc27c84e302aa178c0898a0d144203a4091878300220ddc3588026802308bc7b28248800f03e40068011000e0ce40cf8395071e208c2ec8c4109c61d1428f86fb0f0e22fc1cc8377016603a409184bf01de22643c281730a2e21a452f4011801a00640df400d8bc600a4006828d072a19dc00881330052003414382671419004604d80190f0e1d0c0068029051a0a24506400d8cee0044857818f01361e1c009800d0032191c3a1914704de283415a89390625003633b80f9002242bc0c7800c802719dc00890af031e00a433a801305a203b450640138d321b0c3628840802300a400880130d2e1a643618de68027004c168824d0a15004e009804901361e1c00c83cd0e8500a622280290082111c59e4041805219d433b80ed072a2832014c0410052198c07c8c6104f61ca400c809b033e2a241568a030146018616d8cd880831e1c0d981428053026c00c86750cee15f44fe869b0d42451c07c8787013a30940208061050a32dc0468029036e044c1f1808e813b03e404681130136006433a867704ea1e1c23b918d013a063c17c82710de2283204ec02f003209dc570819715e5026e04e873901f2026c27f800d022600044b88c870656063c967409b813a1ce407c810f0136111c59e8c61000202341ca812281371c9c39a87390f0e026c1d682ce813719d408787390bfa044404d847101a9026e04d8765013a1ce407c83f10226071400041118c322cf2087c7270f0e0844331843f0d32210407c8677013a1c9c3c38211032a1ce40468113000225c4643810f04e2299c192833b1251043e39a873908e212cc0dc4101864a271207dc18f1419027633b8675013a03b4506818f0a15027639c87270cc602743c3841c81df2a6c5508aa3154a290c2a8409d8e4e1e1c108873901de19dc0ca87cd0cea03ec153809d0ad903be393866306361e1c108869901f2145c3e6851f0dd61394002840d0a6e12fa04ec7cd04220f4c15081948107027404140e98b8a27e2072c3cf0505035600382fa81a7001c84440c789f60a7a062c09b0301028600a80a0803b00740d140bd803226b205dc13d1c7901ae09f806a813313cc04c40b7827e043a058c3cf05f902760b7816480bb001c2f84015802a0e4c51040158486005401b8a20802b00bc51089d115ca0d7496c8adf0786089400a83dd15aa1bbc4de401586ba00bc6238a2110a62b4c3468ae113a22b7c11292d907862b9454882511a22216c446801509c630ac511864108490056623850b011a324c318801500160c541fb83f5054a0a4a029c2bb058501363d28a3510fd00de3c4917a803300dc27180b7005e142c57080190176013407c8a9105e62b7c96f852f00ba216c3e3809d01424b3c029409d89c600bc57092df10b61f1c02e80f9152214bc285810700a6288204bc52f0162025a029c00727461114029405d805e2b74271802f15c24b7c42d87c710b2213c42e884d01f22a44297832d000e063404e93a30ada028402e8da915f6037c27c894b052102760178ae10f062a441e192cf0941013605b802f15c202ec1928019006e138c0038607017a0d9406388f5009a140499b80c50786034c5658ac915a2089404e40d3816e130c98a83d9005e001c303894b0de209540698b1b16322c3c395812715dd034e017822501a6035482e8aed013a2bd206acb13013a2c82069ca4f013a291a026c0b7000e0d940178ae1065a138c27c80d301ca082c13181f925860134059821f15f62be406a8afd0d9a18ac349837881cb02dc0178ae1064a001c303856d15962b2456888d5044a0f0c04e40c7816e4c542618007017a0d9408a85f7006e071c06384f908de38a2063c0b7262a130c00380bd06ca0454689802f00324cdc0e140bd888a00da05dc0b70db9014e37c800706ca0f0c399873b037616c40c381e90a3217dc3178114803302dc0178ae1006e138c003860709fe13ec04683650032) (ReplayFast.packedGroup 6 0x15602a82e1088a09ec03b405580861114046827b11da2834136803b2296227a021c08d00860004222801905f6358c0d48950808709c40798045088a0b8413d81a91582093c476807f001e00ec43e833b047e010a028c02f04e2106c028841d03ee05840a6403f807e2e92029c01d1759012e3e181e08093012c0da8134803f000417b401d865a27fa007c12b06d9000606480530b460b8c02482ed003e030402a800100ba001c33f86590cb60074137847f001d00769d18a0d0246007408b805880bb014c16382ed003e015400080c105c601249c5867d0cb214345068123003a045c1cc8059811a462c155405580a60bb402a867d06661434010405585da014c0038055001f003c506878902f1015617882ed00a6001c2d1867f0cb619641718049003e11fc137827103060c544a4805880a70b8c02482ed003e0324029824f01e201542868123141a000412d801d041a179c11c827301c20efa02ac0f1003e0bc417682e30192014c024805d003a015402c81230ebe096c11c87c880bb283402e841d083601dc3a981f5077e140400f847108720af4084864880bb007c056827d08e218d438b83bb00ba190410a405d83a601a202cc0550626048c1378263229601e202ac34504de11a2029c2ed04b211c417882ed003e014c176874505c6007c982847480832ccc4ff8325175900ee1cd914b00090026002808d0a8200bc046843d01160024002803b1072010408c82088083044c031403ba6fa01640eb813905362832004c00501d649ac46b8539039a1b82001c0030032384a001c00900063852004c041096e383a001c00900aa012c001807b04a600ea02ac05d0007002400f8ddf00aa018400140558012007c3038bed02520b4a020c05508e2010202ac00901ea11c402a8ced007700ec001405588e20172020c7e91b7e118c70480930012163c11b803b1052000c86081db048e36b201dc05d0b1e08dc41690fb0012010402a876f1c2a06d401d40418b1e08dc41690fb1b7e020c70a82df0bd6382425b80408013017c004807881070314145405f80f211c425c8e0e8013040c6df80390b1e12f425484b900c638547058e0f018a1964708842b105220cc85f90c10f66020c26084cd1c0e16b4218805f0012377c3ef85610005020e24993410a06135c704407b9b7e37d42c7807b18ea1fd4418823680f701ec70a80c51c2236fc6fa80830c820242041cdf51b7e0b2c2f68039064a06b203dcdf5096e383c25e807900ba19a43f480f30ce237fc0c2800280bf090402ec607014e0b4a01dc03b00ab19041398e10807700ec6df404188c6383a01dc02f00721fa40628e11035a157425a4033801a1b82014cb85005227cc02e8a9f042e2e1c5bf862b01a21e0c278852f196a13cc272835d085a29842648b808053017454f803b171601045bf89f3170e017454f8b850a5e083c01485eb00761e0c068856b005e2422014c03b1716017454f8b850a5e27cc5c38b7f042e1e0c2aa885b0f8e18ac0688cb51f6228845068041006600a404d856b06ba2dc402a85cd031636a41c0403b96fe27cc5c3805d153e2e14297820f089a085c3c1855510b218ac0688cb500be2e0444e8b8300f6022401d407b80ba2a7c5c0889d170614bc4f98b8716fe085c3c1855510b22054107844d066a125c68b920716e100ee02e8a9f170a14bc4f98b87042e1e0c2aa885d109a017c5c088e716c222745c1803b005e2b5c42d888d236a0d740728b7102a2283202fc03b170a27cc5c38b7f00ba2a7c0178ad70e1214bc10b87830aaa217444a862b01a232d42168861003224f426484fb24f20d7457b867d1b361a1483c803305d61ad430686091d4e1ba42e580ca80771c245bf89f3170e017454f8b850a5e083c2268a6118a6044c12d803d007612049038b830a7e227463284f9170100ee02e8c53022600f45c385e3003200ec5c084f915e500ee4f98b8700ba2a7c5c2852f042e1e0c2aa802f15ae2174426803a80bb020c5c089f300be29845c38b7f170a1e0c279842702e22164226883f189a10b402e9153171600bc56b807b06ba153c5b08bfd141a122c2468cb9069e04ea03dcb8513e6017c530821d170e2dfc31584f302e2113402e9153171614b40178ad70332140c3c1842710b220fc626842d10b6223443280831702034449e85e309f225f41d8825716c207dc10381c907f2025403d8b710dde0fb43478691011e0f0c235844a811f1e0c38f90c90c1206c203dc3e12765017602f8a61170a2dfc4f98b870f06109c42c883f189a10b4427808317022e0c290805d0bc613e434c81cd04ae214436d8481005e09ac56b83e111b101765c28b7f00be29844f98b870f06109c42c883f189a10b40418b8106ba023c29e8b8b005e153c56b8b6100f62ff4506805d221a04ea047cb8516fe017c53084f313e62e1c0b8844d003200bc6c78ad68107020c5c1805f14c213a44f98b8716fe18ac5c2878302e2109c226885d10b2454c426883f171631340178ad70076022624084c5240e0fb45b8403b970a298401d88e706ba2d842f18a0d071e098c13682848107017c53084e9098227cc5c385030906020c1ae8b850fd61e0c213885d109a239c5b0802f15ae0c941348b268107120c02f8a6100762e1203dc94b141900ce5c38b7f0c5627cc06880c9153e02b40418301170a)) (q (ReplayFast.packedGroup 6 0x28844e4802380260f1c4f8401f8006086c005852f223e2174426801f016a27dc1928b2a803f002c4fa83251651002e0058029005e2b84001801f175a0094286802306b900964a683db07ce2de40f28aa68047000c0178ae1001600a400f89fb0032096453584f702a6217c3da8025007e008c01982b08047000c0058029005e2b8400f8bad0046096453584f713f6009401f8aa702a6216c3e3807101be01d40398df101ce350c5cf8149020a06249d98231066a01bc5b583871e7a000451240258006002c014802f15c2007c5d6802304b229ac59b83771a75008e0058029078614341ae802304b229aa011c019005e2b841e1801b003e002c014800313f6089427b815310ba21943e08809006a01c406e8037154e29340128bab0542106c20e8a9303ea07dc3aa875316d60ef409b837300460d0c0c8824b101500de59b8377070e2dac090835f07f20cd41d088b516f100d6001815310be1ed442c884f10ba1f0427b813f003200bc57083c3003e2eb40058029129a27ec1588033149a069459b822b06ee4a3c0ac81f1023e047408180e3015a00d40f381df0a3e06642a582028067006c4fd8bab165e033c1c380e3083a02b43aa82ff026e008c127824d0479007e0058029000627ec112802f15c249440c7879b01f20ddc1ae8a6b154e1dfc27b815310ba217c43287c10f6a007c012815b02b207c40d780e2804b27ec06e838716d6042c0d383f8803f03e40178ae1001600a43cd8a6b07d202da005c02f15c2102c00f8a6b004a28340058377008e09b413189cc8017102c0058bad01f200640178ae100264da455381cf0005004e1f180128017102c0178ae1003200cc553800b0786004c054403388162834012894d005e000c018915506ee011c5bc802d8172495a005c40b004a007c5358003001608a4296914d06ee011c0469344804b007c535802f08160334506401f8006102c0178ae1003204fc0168839004a007c44c4025827e102c1bb8c1f004a2832016c13f081627ec0168377183e00943db402d800600b41ae802f15c227ec04c8aa70066030c2968bac806700b41ae813f081600bc57080030032283451f8c1f003e4532016c40b005e2b8400180190bd2007e1e180f7002702e400d4005801a2392001c01301d200140018b8c800b27e410b821d154a005c534400393f203445d2862b00060ddc0168b77166e2a949288ba914a21ddc0028b6910a62d1a002c6ef03160ff4002835b06b207cc1d540058dde0ff41e2801f10320d5c68b4003971a000c074839314d20e1c5b4812107fe0e541ae868d174a1df44fc821d005e2b7c31580d100662ddc0028aa5060613445ce403381d200bc56f802d97562d1a002c9f901a2000c074839314d20e1c5b4812107fe0e541ae821d03160f943df863e800703a40028c3d00050016074802f15be2cdc11d400381d200bc56f8b37154a2e941ae877d13f2085c0028003005e00dc96c8adf175201f41ed8af716ee037c058401f842e058a007c1130d5200f44b8860b001e190400f400f8a5a006457b87090176003c06f851c803f044c354803d0c1614b4229897115ee22bc192868d1252214c00f402194be041c54e401fa44a297200dc01f05f5003e33e8af720f900260048445001e15cc187400f888a006400785af0c821f72007c02f088a1b841ae8445003204b400282450fb61e4c2d78c5f0d661ab421e904c800b11140318005093a002400c801b200e1b247a0808d0036044c0ec809f1d050026222803b04f6168c0078009011a018c91d81470092013a004c03b001a00b413d800f0086168c3348045088a09c413f808d010a451c01982e1055200ec0218445008a19a413d85a3001e00b4006827104fe0234042803305c2143400c80010d522cf44d982b7007204345068021062e04c423180088073013401c8e69212e01461808a0c809b35946ba855d073a3e3a019d1470066000400c82fb07862cf41898005141a13d459b806503ae01ac41c805501ad00ce11c83c0805b00ec026800d058d003e02b80330d52010c000803b0b4609ec0228271011a003c016914a801f0db4111800f03fe081c2b7857705460144055405780661aa4026c15f007500ce026835d088a00ec13d827f00660b1a028c45f022901360218271011a09ec0268051085200b6016864905c20512028c57504da452a026c27104f60cfc222803b04f609fc0198b3d008609c404685a30cd2006402683c305c20c4c5068b3700ca4b0c0eb83db01ae084c028805588b601045a3852b0eee447c42d888d0e3a1bbc3768b7480a327ec41c803e809b02342868c1f061a012e1968028808730fc01dc445003200ec13d827f0dc2010c07e808d04e2057421e804b0ada02840338301000a01b42778f8c809709ec13f86e100a203f4017815d04e249ac2d390491f56016c05f804d241a20a4401825f04c20c041a9814c8087010c222803b04f609fc3708019011a00bc5708b1924d62a442f9852f15e6206c02b8d6300a1010e222803b04f609fc37080190b2601c40d2808d005e03e457089dd16422c6493587770a5a2c1c06881710d5e15aa01dc08d00860154222827104f6093c4768a0d04da0abc545803a80870004222801900aa0bec02183e7011a09c413d814511da012c2148b4b095d012e0258b470c92036400283251181) (q (ReplayFast.packedGroup 6 0xc004802903ba448c429835d15ca09640f68ad28013002c0178d87000b00145068009003200341f0800e801b002407c801106ba00140148003001a0a544ff40118012030c00689ff000e27840088003001600140148227223e216c4468859102a0fec3c1801307860f848a689f106ee18cc377863d05ae032400a83a921c20a3c4fb92570a7209e418640158d0a0ddc19a835924aa27ba009c007001a278400480c313fe004400180050052006400d829913e20f248a683770192021c17f826d0619003600580050095002600080050052007c0054005800e00040058003001a271454c822517562a740028c3d0f360d74555866f0dde49ec1e192d906ee0e249a14005801a00040038a9917562a74017801306ba001455586ef0006044c00589c50a1a4b0c1ca83c303f249ec33485e300121ac45ad828c8027000c000800d146613cc008800b138a471c42e8895000e2a644298a9b145a153c1be854904aa2aac33480bd0ab1003607c80130006260c006835c8027000c11280c9002607f400c800b0022005c4c185411bba216441f8b37199a1d5c6ac83e700360a743aa83770cfa0d7442980d3049e093413e898b25da05a417481150b8e10b46268b931f422d8a009c3e7000e000c4f08b33044a143459b835d06ee0e1c7d08b2280230004001851f0a5a148400a801d00260044555401d800614b4000800b0052007400fc32d13890076005802901f2007200ac0030a5a00040178a9101f22b92009c9210df203e455140118606232a003c301141a0c04623800b00020404005800706ba000c192800d8456005c4d78b370ca608841bb838713fe3e844f74007800200bc00689d113062712002c007031e0702000c00106ba001418080510022063c6234011800a002c1928011000614bc000835d000a014410d800b223e216c3e381a513fe27c446e8c3d12e10046000835d000a0144017801113a20f6c2864011800a0036192800a800b000c10d800b0a5e447c43288250032001400680290062209c1968a210046014a006c00500020d740068c3d005e00041ae81a5072a03aa006c00106ba0e540d2800106ba003461e81131756063c3c580050006086c005852f223e216c44687c710b2205446a910300f20f0c0fc802100261bbc5bd80ff228a0a3c0ea8669062a09cc358400d80020d740178ac3031e0052002c377034a00bc00c801f000a0034008802513a2009c1f98341051e006a013c00106ba0d8c4f7802f13a20a64013845709fa436410280a50781009e4ff80030436002c297911f10b2213c42e884d13ea139467c88e713ee12040b6402580520cb400540118052002c19681a502260ddc4b8830d005a096a006c377000a00041ae80030436002c297911f10b61f1c0d2800d175630f446a83c3002600444f8897111b9004e5be802714dd0046429800106ba0ddc00688d5078630f45d581d70006086c005852f223e216c3e38859107e21744268783081e025c52e8a5f14c629941ff818b0dde05c4626847b11cd0036000835d187a0ddc00683c3005e2744001821b001614bc88f885b0f8e28f42798096801b000446a835c800b00041ae80030436002c297911f10b2213c0178019000e1e1c008800d000a238c009818f07be2b7456d888f15a9004e001821b001614bc88f8859109e0064014832d1442004c4fb89f5111e27c200fc00106ba00bc56180fb002b2ccc0058003043614bc88f89e100020d7442d87c7005e2b0c1968029034a143461e83db12522374592400f8532006a000c01f002a0ddc000800309e21aa40d2800b004a27bc0078029141a2cb4206826324ae467c14780b9066a43bc4f8400f800613c4354800b24a219f44ff814b0056003a012c01f002a0ddc00086a90006086c005852f223e216c44681a5065a0c9401492510cfa009402080e5001e2c94015c3db04b100964298bab16de03945af401f800200bc5698a2110a6311a00ac001001600bc00a89d115a60cb40148853075d005600a800309e21aa410d800b003e00944ff83670c8207ba012c001000613c410d800b0a5e447c42d888d10ba22540d2802500560e4c12c9205078606745b79269008100ae354867d0056002a00fc0150002002c00192510f36007c01284f510a62972012c78324a60e0a00fc001070e27ba00ac0030436002c297911f10ca209400c8029002a4dbc1968022802b000c018805280031a3400184f10436002c297911f10b61f1c42e8895109a06943c18025002a00048808a2306ee19bc01a925125b20f0c1ed8b7d031606ec25588e70065000600a8025000613c4354852f034a172400f867d006e0ddc356803525b20f6c0a5808d240a1d4c116808116924b64146800105c242cc23181a102ee42ac0bd4037803e002c2e685cb0006086c297911f10ba2254278868d07fe216441f88090f063e842a489ff12a619b45c9862b02e2313416b85ef0fae1f54192879d106e245c95f8361024a10c200fc00b0b920054012800309e2086c297911f10ba225400c83e90f1249441bb85490cd21d1405e873f11ca11c437a86f701a64d24387817d022a10cc00f40358d52002c0019251152619f4015c00f14dd005662383530d5200bc00a802b148900ce0638b9a804b000c27886a90436002c297911f10ca209442e8895003200a423c88c9065a) (ReplayFast.packedGroup 1 0x5e00144e880011522002c001800707860cb401483eb03ba0f745728c2b24fa2b52003c02f000e001456180011522)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35579 : (runProg 6 (evenMask 217) (s35579,get4 s35579 0) p35579).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4689 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 53] [30] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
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
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h34 h42 h84 h88 h90 h100 h102 h104 h106
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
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
  have u20 := (R u84 Z970 84)
  have u98 := (R u34 Z1712 34)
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
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s35579 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3553,Z7673,(R u1 Z3 1)⟩,⟨(R u79 Z748 79),(R Z4827 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5958,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2744 113),Z6807,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3814,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1016 84),(R Z5043 u112 112),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2083,Z6134,Z2083,Z2083⟩,⟨(R (R Z3016 u90 90) u106 106),Z6971,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z455,(R Z4176 u112 112),Z455,Z455⟩,⟨Z1129,(R Z5370 u120 120),Z1129,Z1129⟩,⟨(R (R Z2291 u106 106) u112 112),Z6326,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u127 Z3164 127),Z7158,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z615,(R (R Z4636 u103 103) u112 112),Z615,Z615⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R Z5536 u26 26) u90 90),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u113 Z2540 113),Z6660,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3271 63),Z7291,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3615,Z7702,(R u65 Z27 65)⟩,⟨(R u15 Z765 15),(R (R Z4895 u72 72) u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1656 u88 88),Z6016,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u102 Z2796 102),Z6836,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u65 Z232 65),Z3868,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1058,(R (R Z5109 u26 26) u90 90),Z1058,Z1058⟩,⟨(R u42 Z2140 42),Z6170,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u127 Z3061 127),Z7026,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4313 u26 26) u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u24 Z1190 24),Z5417,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u42 Z2349 42),Z6444,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3202,Z7183,Z3202,Z3202⟩⟩,⟨⟨(R u79 Z659 79),(R Z4716 u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1453,(R (R Z5579 u26 26) u90 90),Z1453,Z1453⟩,⟨(R u113 Z2574 113),Z6690,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3352,Z7375,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3684,Z7730,(R u65 Z62 65)⟩,⟨Z864,Z4941,Z864,Z864⟩,⟨(R u100 Z1853 100),Z6044,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u24 Z2872 24),Z6885,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u102 Z283 102),(R Z3980 u72 72),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1081,(R Z5191 u120 120),Z1081,Z1081⟩,⟨Z2189,Z6216,Z2189,Z2189⟩,⟨Z3099,Z7052,Z3099,Z3099⟩⟩,⟨⟨Z568,(R (R (R Z4392 u26 26) u90 90) u103 103),Z568,Z568⟩,⟨Z1273,(R Z5450 u112 112),Z1273,Z1273⟩,⟨Z2401,Z6502,Z2401,Z2401⟩,⟨Z3226,Z7232,Z3226,Z3226⟩⟩,⟨⟨Z697,(R Z4750 u72 72),Z697,Z697⟩,⟨Z1499,(R Z5699 u120 120),Z1499,Z1499⟩,⟨(R u113 Z2634 113),Z6720,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3434,Z7439,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,Z7834,(R u65 Z117 65)⟩,⟨(R Z941 u20 20),(R (R Z4968 u26 26) u90 90),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1923 u103 103),Z6092,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u113 Z2955 113),Z6914,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u24 Z370 24),(R (R Z4066 u26 26) u90 90),(R u24 Z370 24),(R u24 Z370 24)⟩,⟨Z1107,(R (R (R Z5337 u26 26) u90 90) u120 120),Z1107,Z1107⟩,⟨Z2241,Z6262,Z2241,Z2241⟩,⟨Z3121,Z7112,Z3121,Z3121⟩⟩,⟨⟨Z594,Z4452,Z594,Z594⟩,⟨Z1366,(R (R Z5510 u26 26) u90 90),Z1366,Z1366⟩,⟨(R u49 Z2518 49),Z6590,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3255 127),Z7263,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z719,(R (R (R Z4799 u26 26) u72 72) u90 90),Z719,Z719⟩,⟨Z1534,(R Z5858 u112 112),Z1534,Z1534⟩,⟨(R u100 (R u84 Z2689 84) 100),Z6753,(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩,⟨Z3495,Z7629,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3575,Z7677,(R u1 Z8 1)⟩,⟨(R u79 Z752 79),(R Z4838 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5966,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2755,Z6821,Z2755,Z2755⟩⟩,⟨⟨(R u100 Z182 100),Z3829,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u84 Z1020 84),(R (R Z5051 u112 112) u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u42 Z2090 42),Z6146,(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u63 Z3023 63),Z6979,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4257 u26 26) u90 90),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1167,(R Z5404 u112 112),Z1167,Z1167⟩,⟨Z2313,Z6336,Z2313,Z2313⟩,⟨Z3177,Z7162,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z620 15),(R Z4680 u112 112),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1426,(R (R Z5540 u26 26) u90 90),Z1426,Z1426⟩,⟨(R u49 (R u34 Z2544 34) 49),Z6669,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨(R u127 Z3294 127),Z7332,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,Z7710,(R u65 Z34 65)⟩,⟨(R u79 Z785 79),(R (R Z4900 u72 72) u112 112),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6022,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2806,Z6861,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z239 65),Z3876,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1065,(R (R Z5113 u26 26) u90 90),Z1065,Z1065⟩,⟨(R u42 (R u34 Z2145 34) 42),Z6186,(R u42 (R u34 Z2145 34) 42),(R u42 (R u34 Z2145 34) 42)⟩,⟨Z3071,Z7033,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z531 15),Z4324,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u24 Z1197 24),(R (R Z5425 u26 26) u90 90),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R u42 Z2355 42),Z6464,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3210,Z7190,Z3210,Z3210⟩⟩,⟨⟨Z679,(R Z4733 u72 72),Z679,Z679⟩,⟨Z1469,(R (R (R Z5583 u26 26) u90 90) u112 112),Z1469,Z1469⟩,⟨(R u49 Z2595 49),Z6698,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3372,Z7388,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3716,Z7788,(R u65 Z67 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4948 u112 112),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u100 Z1864 100),Z6056,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2912,Z6896,Z2912,Z2912⟩⟩,⟨⟨(R u102 Z293 102),(R (R (R Z3996 u26 26) u72 72) u90 90),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1085,Z5322,Z1085,Z1085⟩,⟨Z2210,Z6224,Z2210,Z2210⟩,⟨Z3108,Z7063,Z3108,Z3108⟩⟩,⟨⟨Z579,(R (R (R Z4406 u26 26) u90 90) u112 112),Z579,Z579⟩,⟨(R Z1282 u90 90),(R Z5460 u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6514,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3232 63),Z7236,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z705,(R (R Z4764 u72 72) u112 112),Z705,Z705⟩,⟨Z1504,Z5741,Z1504,Z1504⟩,⟨Z2647,Z6730,Z2647,Z2647⟩,⟨Z3454,Z7443,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3767,Z7839,(R u65 Z128 65)⟩,⟨(R u84 Z951 84),(R (R (R Z4975 u26 26) u90 90) u112 112),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u102 Z1958 102),Z6100,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2965,Z6920,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z414 1),Z4078,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1111,(R Z5344 u103 103),Z1111,Z1111⟩,⟨(R u42 Z2246 42),Z6276,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u63 Z3125 63),Z7116,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z602,Z4468,Z602,Z602⟩,⟨Z1375,(R (R (R Z5517 u26 26) u90 90) u112 112),Z1375,Z1375⟩,⟨(R u113 Z2527 113),Z6608,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3259 127),Z7270,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z723,(R (R Z4810 u72 72) u120 120),Z723,Z723⟩,⟨Z1541,(R (R Z5863 u112 112) u120 120),Z1541,Z1541⟩,⟨(R u49 Z2705 49),Z6762,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3501,Z7639,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3582,Z7681,(R u65 Z19 65)⟩,⟨(R u79 Z757 79),(R (R Z4856 u72 72) u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u24 Z1621 24),Z5984,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R Z2774 u38 38),Z6826,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u1 Z200 1),Z3858,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1044,(R (R Z5074 u26 26) u90 90),Z1044,Z1044⟩,⟨Z2128,Z6154,Z2128,Z2128⟩,⟨(R u63 Z3036 63),Z6986,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z507 u106 106),Z4296,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R Z1176 u88 88),(R Z5409 u120 120),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2319,Z6344,Z2319,Z2319⟩,⟨Z3191,Z7166,Z3191,Z3191⟩⟩,⟨⟨(R u15 Z634 15),Z4689,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1430,(R (R (R Z5564 u26 26) u90 90) u103 103),Z1430,Z1430⟩,⟨(R u49 Z2548 49),Z6676,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3318,Z7345,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,Z7722,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4905,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1789 u33 33) u36 36),Z6028,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u63 Z2824 63),Z6876,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z268,Z3881,Z268,Z268⟩,⟨Z1072,(R Z5145 u120 120),Z1072,Z1072⟩,⟨(R u42 (R u34 Z2150 34) 42),Z6191,(R u42 (R u34 Z2150 34) 42),(R u42 (R u34 Z2150 34) 42)⟩,⟨Z3088,Z7038,Z3088,Z3088⟩⟩,⟨⟨(R u79 Z545 79),Z4352,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u24 (R Z1204 u20 20) 24),(R (R Z5429 u26 26) u90 90),(R u24 (R Z1204 u20 20) 24),(R u24 (R Z1204 u20 20) 24)⟩,⟨Z2364,Z6478,Z2364,Z2364⟩,⟨Z3216,Z7198,Z3216,Z3216⟩⟩,⟨⟨Z689,(R Z4738 u72 72),Z689,Z689⟩,⟨Z1479,Z5593,Z1479,Z1479⟩,⟨(R u49 Z2607 49),Z6706,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3378,Z7393,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3735,Z7803,(R u1 Z89 1)⟩,⟨(R u84 Z906 84),(R (R Z4952 u26 26) u90 90),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1886,Z6068,Z1886,Z1886⟩,⟨(R u49 Z2930 49),Z6900,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4020 u72 72) u103 103),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1089 24),Z5326,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2225,Z6232,Z2225,Z2225⟩,⟨Z3112,Z7071,Z3112,Z3112⟩⟩,⟨⟨Z585,(R (R (R Z4412 u26 26) u90 90) u120 120),Z585,Z585⟩,⟨Z1287,(R Z5496 u120 120),Z1287,Z1287⟩,⟨(R Z2476 u40 40),Z6524,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3247 63),Z7243,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z710,(R (R (R Z4785 u26 26) u72 72) u90 90),Z710,Z710⟩,⟨Z1514,(R (R Z5747 u112 112) u120 120),Z1514,Z1514⟩,⟨(R (R Z2670 u20 20) u36 36),Z6742,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3463,Z7482,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z141,Z3793,Z7844,Z141⟩,⟨(R u84 Z999 84),(R Z4988 u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6108,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u42 Z2979 42),Z6930,(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨(R u65 Z437 65),Z4104,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1121,(R Z5349 u120 120),Z1121,Z1121⟩,⟨(R u42 Z2254 42),Z6284,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u63 Z3136 63),Z7124,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z606,(R Z4500 u112 112),Z606,Z606⟩,⟨Z1390,(R (R Z5521 u26 26) u90 90),Z1390,Z1390⟩,⟨(R u113 Z2531 113),Z6618,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3263 127),Z7283,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4814 u26 26) u72 72) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1548 u90 90),(R (R Z5870 u112 112) u120 120),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2719 49),Z6776,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3519,Z7655,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,Z7685,(R u65 Z23 65)⟩,⟨(R u15 Z761 15),(R (R Z4890 u72 72) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1648,Z5998,Z1648,Z1648⟩,⟨(R Z2778 u38 38),Z6831,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z221 65),Z3862,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1051,(R (R Z5088 u26 26) u90 90),Z1051,Z1051⟩,⟨(R Z2134 u106 106),Z6162,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3050 127),Z6990,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4304 u120 120),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1181,(R Z5413 u112 112),Z1181,Z1181⟩,⟨Z2344,Z6434,Z2344,Z2344⟩,⟨Z3197,Z7170,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z648 79),Z4705,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u84 Z1440 84),(R (R (R Z5574 u26 26) u90 90) u120 120),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2568 113),Z6684,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3325,Z7350,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3661,Z7726,(R u34 (R u1 Z42 1) 34)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4918 u120 120),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z6036,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R (R Z2855 u103 103) u120 120),Z6881,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R Z272 u38 38),Z3902,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u24 Z1077 24),Z5186,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u42 (R u34 Z2154 34) 42),Z6204,(R u42 (R u34 Z2154 34) 42),(R u42 (R u34 Z2154 34) 42)⟩,⟨Z3094,Z7048,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4374 u26 26) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1256 u26 26),(R Z5439 u112 112),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u102 Z2383 102),Z6486,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3222,Z7222,Z3222,Z3222⟩⟩,⟨⟨Z693,(R Z4746 u72 72),Z693,Z693⟩,⟨Z1494,Z5607,Z1494,Z1494⟩,⟨(R u113 Z2622 113),Z6713,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3415,Z7429,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3758,Z7811,(R u1 Z102 1)⟩,⟨Z936,(R Z4963 u120 120),Z936,Z936⟩,⟨(R (R Z1896 u33 33) u38 38),Z6084,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u113 Z2946 113),Z6906,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4040 u72 72) u120 120),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1093,(R (R (R Z5332 u26 26) u90 90) u103 103),Z1093,Z1093⟩,⟨Z2236,Z6246,Z2236,Z2236⟩,⟨Z3117,Z7081,Z3117,Z3117⟩⟩,⟨⟨Z589,Z4426,Z589,Z589⟩,⟨Z1345,(R Z5506 u120 120),Z1345,Z1345⟩,⟨(R u49 Z2509 49),Z6532,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3251 127),Z7247,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z715,(R Z4794 u72 72),Z715,Z715⟩,⟨(R Z1525 u26 26),(R Z5751 u120 120),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u84 Z2682 84),Z6746,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3488,Z7486,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3800,Z7848,(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1006 84),(R Z5009 u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1989,Z6122,Z1989,Z1989⟩,⟨(R Z3012 u106 106),Z6943,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z447 65),Z4120,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1125 u88 88),(R Z5365 u103 103),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u100 Z2276 100),Z6292,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u127 Z3153 127),Z7141,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z611,(R Z4544 u120 120),Z611,Z611⟩,⟨Z1400,(R (R (R Z5529 u26 26) u90 90) u120 120),Z1400,Z1400⟩,⟨(R u113 Z2535 113),Z6628,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3267 63),Z7287,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R (R Z4822 u26 26) u72 72) u90 90) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1553,Z5891,Z1553,Z1553⟩,⟨(R u113 Z2733 113),Z6789,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3536,Z7662,Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3557,Z7674,(R u1 Z4 1)⟩,⟨(R u79 Z749 79),(R Z4832 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5960,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2745 113),Z6814,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u100 Z176 100),Z3816,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R (R u84 Z1017 84) u88 88),(R Z5044 u120 120),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R u42 Z2084 42),Z6136,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R (R Z3017 u90 90) u106 106),Z6976,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z459,(R Z4180 u120 120),Z459,Z459⟩,⟨(R u24 Z1130 24),Z5371,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2295,Z6328,Z2295,Z2295⟩,⟨(R u127 Z3165 127),Z7159,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z616,(R (R Z4640 u103 103) u120 120),Z616,Z616⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z5537 u26 26) u90 90),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2541,Z6664,Z2541,Z2541⟩,⟨(R u63 Z3272 63),Z7292,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3618,Z7704,(R u65 Z28 65)⟩,⟨(R u15 Z766 15),(R Z4897 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1657 u88 88),Z6018,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u102 Z2798 102),Z6837,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3873,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1059,(R (R Z5110 u26 26) u90 90),Z1059,Z1059⟩,⟨(R u42 (R u34 Z2141 34) 42),Z6172,(R u42 (R u34 Z2141 34) 42),(R u42 (R u34 Z2141 34) 42)⟩,⟨(R u127 Z3062 127),Z7028,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4314 u26 26) u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u24 Z1191 24),(R (R Z5418 u26 26) u90 90),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2351,Z6446,Z2351,Z2351⟩,⟨Z3203,Z7184,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z660 79),(R Z4720 u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1464,(R (R Z5580 u26 26) u90 90),Z1464,Z1464⟩,⟨(R u113 Z2576 113),Z6692,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3353,Z7383,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3686,Z7731,(R u65 Z63 65)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z4944 u103 103),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u104 (R u100 Z1861 100) 104),Z6050,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u24 Z2874 24),Z6889,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨Z290,(R Z3988 u72 72),Z290,Z290⟩,⟨Z1082,(R (R Z5313 u26 26) u90 90),Z1082,Z1082⟩,⟨Z2191,Z6218,Z2191,Z2191⟩,⟨Z3100,Z7056,Z3100,Z3100⟩⟩,⟨⟨Z574,(R (R Z4400 u26 26) u90 90),Z574,Z574⟩,⟨Z1274,(R Z5451 u120 120),Z1274,Z1274⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6504,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3227,Z7233,Z3227,Z3227⟩⟩,⟨⟨Z702,(R Z4753 u72 72),Z702,Z702⟩,⟨Z1500,(R (R Z5729 u103 103) u120 120),Z1500,Z1500⟩,⟨(R u113 Z2635 113),Z6726,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3437,Z7440,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,Z7835,(R u65 Z118 65)⟩,⟨(R u84 Z948 84),(R (R (R Z4971 u26 26) u90 90) u103 103),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6094,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u113 Z2956 113),Z6915,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4068 u26 26) u90 90),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1108,(R (R Z5338 u26 26) u90 90),Z1108,Z1108⟩,⟨Z2242,Z6264,Z2242,Z2242⟩,⟨Z3122,Z7113,Z3122,Z3122⟩⟩,⟨⟨Z595,(R Z4456 u112 112),Z595,Z595⟩,⟨Z1369,(R (R (R Z5513 u26 26) u90 90) u103 103),Z1369,Z1369⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6594,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u127 Z3256 127),Z7267,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z720,(R Z4802 u72 72),Z720,Z720⟩,⟨Z1535,(R Z5859 u112 112),Z1535,Z1535⟩,⟨(R u100 (R u84 Z2693 84) 100),Z6759,(R u100 (R u84 Z2693 84) 100),(R u100 (R u84 Z2693 84) 100)⟩,⟨Z3496,Z7634,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3578,Z7678,(R u1 Z10 1)⟩,⟨(R u79 Z753 79),(R (R Z4845 u72 72) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1606,Z5968,Z1606,Z1606⟩,⟨Z2762,Z6823,Z2762,Z2762⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z3830,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R (R u84 Z1021 84) u88 88),(R Z5052 u112 112),(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z2121,Z6148,Z2121,Z2121⟩,⟨(R u63 Z3024 63),Z6980,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z486,(R (R Z4258 u26 26) u90 90),Z486,Z486⟩,⟨Z1168,(R Z5405 u120 120),Z1168,Z1168⟩,⟨Z2315,Z6338,Z2315,Z2315⟩,⟨Z3182,Z7163,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z621 15),(R Z4681 u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1427,(R (R Z5541 u26 26) u90 90),Z1427,Z1427⟩,⟨(R u49 Z2545 49),Z6670,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3297 127),Z7338,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z35,Z3633,Z7718,Z35⟩,⟨(R u79 Z787 79),(R (R Z4901 u72 72) u120 120),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),Z6023,(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨(R u63 Z2814 63),Z6869,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z244,Z3878,Z244,Z244⟩,⟨Z1069,(R (R Z5114 u26 26) u90 90),Z1069,Z1069⟩,⟨(R u42 Z2146 42),Z6188,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3085,Z7034,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z539 79),Z4328,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u24 Z1198 24),(R (R Z5426 u26 26) u90 90),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2358,Z6472,Z2358,Z2358⟩,⟨Z3212,Z7191,Z3212,Z3212⟩⟩,⟨⟨Z680,(R Z4735 u72 72),Z680,Z680⟩,⟨Z1470,(R (R (R Z5584 u26 26) u90 90) u120 120),Z1470,Z1470⟩,⟨(R u49 Z2596 49),Z6700,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3373,Z7389,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3718,Z7789,(R u65 Z69 65)⟩,⟨(R Z889 u26 26),(R Z4949 u120 120),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u100 (R Z1868 u98 98) 100),Z6058,(R u100 (R Z1868 u98 98) 100),(R u100 (R Z1868 u98 98) 100)⟩,⟨(R u49 Z2920 49),Z6897,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4000 u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1086,(R Z5323 u112 112),Z1086,Z1086⟩,⟨Z2212,Z6226,Z2212,Z2212⟩,⟨Z3109,Z7066,Z3109,Z3109⟩⟩,⟨⟨Z580,(R (R (R Z4408 u26 26) u90 90) u112 112),Z580,Z580⟩,⟨(R Z1283 u90 90),(R Z5461 u120 120),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6518,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3233 63),Z7237,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z707,(R (R Z4765 u72 72) u120 120),Z707,Z707⟩,⟨Z1508,(R Z5743 u112 112),Z1508,Z1508⟩,⟨Z2652,Z6731,Z2652,Z2652⟩,⟨Z3456,Z7456,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3769,Z7840,(R u65 Z129 65)⟩,⟨(R u84 Z952 84),(R (R (R Z4976 u26 26) u90 90) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u102 Z1959 102),Z6102,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2966,Z6921,Z2966,Z2966⟩⟩,⟨⟨(R u1 Z423 1),(R Z4092 u103 103),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1112,Z5346,Z1112,Z1112⟩,⟨Z2248,Z6278,Z2248,Z2248⟩,⟨(R u63 Z3126 63),Z7117,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z603,(R Z4484 u103 103),Z603,Z603⟩,⟨Z1382,(R (R (R Z5518 u26 26) u90 90) u120 120),Z1382,Z1382⟩,⟨(R u113 Z2528 113),Z6610,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3260 127),Z7278,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4811 u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1542,(R Z5865 u112 112),Z1542,Z1542⟩,⟨(R u49 Z2706 49),Z6763,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3505,Z7640,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3585,Z7682,(R u65 Z20 65)⟩,⟨Z758,(R Z4857 u72 72),Z758,Z758⟩,⟨Z1629,Z5986,Z1629,Z1629⟩,⟨Z2775,Z6827,Z2775,Z2775⟩⟩,⟨⟨(R u1 Z201 1),Z3859,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1045,(R Z5085 u120 120),Z1045,Z1045⟩,⟨(R Z2130 u106 106),Z6156,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3037 63),Z6987,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4298 u112 112),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R Z1177 u88 88),Z5410,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2326,Z6346,Z2326,Z2326⟩,⟨Z3194,Z7167,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z645 79),Z4692,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u84 Z1437 84),(R (R (R Z5565 u26 26) u90 90) u103 103),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6678,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3320,Z7347,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3641,Z7723,(R u34 (R u1 Z39 1) 34)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4907 u26 26) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1799 100),Z6030,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u63 Z2826 63),Z6877,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z269 u38 38),Z3884,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1074,Z5146,Z1074,Z1074⟩,⟨(R u42 (R u34 Z2151 34) 42),Z6198,(R u42 (R u34 Z2151 34) 42),(R u42 (R u34 Z2151 34) 42)⟩,⟨Z3091,Z7041,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z550 79),(R Z4356 u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u24 (R Z1207 u20 20) 24),(R (R Z5430 u26 26) u90 90),(R u24 (R Z1207 u20 20) 24),(R u24 (R Z1207 u20 20) 24)⟩,⟨(R u42 Z2367 42),Z6480,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3218,Z7199,Z3218,Z3218⟩⟩,⟨⟨Z690,(R Z4739 u72 72),Z690,Z690⟩,⟨Z1481,Z5602,Z1481,Z1481⟩,⟨(R u49 Z2609 49),Z6708,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3380,Z7394,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3739,Z7807,(R u1 Z91 1)⟩,⟨(R Z915 u90 90),Z4953,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1892 u33 33) u38 38),Z6072,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R u49 Z2932 49),Z6901,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4028 u72 72),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1090 24),(R (R Z5327 u26 26) u90 90),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2229,Z6234,Z2229,Z2229⟩,⟨Z3113,Z7077,Z3113,Z3113⟩⟩,⟨⟨Z586,(R (R Z4417 u26 26) u90 90),Z586,Z586⟩,⟨Z1341,(R Z5500 u120 120),Z1341,Z1341⟩,⟨Z2477,Z6526,Z2477,Z2477⟩,⟨(R u127 Z3248 127),Z7244,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z711,(R Z4786 u72 72),Z711,Z711⟩,⟨Z1515,(R Z5748 u112 112),Z1515,Z1515⟩,⟨(R (R Z2671 u20 20) u36 36),Z6743,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3464,Z7483,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z146,Z3794,Z7845,Z146⟩,⟨(R u84 Z1000 84),(R Z4999 u120 120),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6110,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R Z2987 u26 26),Z6931,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4108 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1122,Z5350,Z1122,Z1122⟩,⟨(R u42 Z2255 42),Z6286,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u63 Z3140 63),Z7125,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z607,(R Z4504 u120 120),Z607,Z607⟩,⟨Z1392,(R (R Z5526 u26 26) u90 90),Z1392,Z1392⟩,⟨(R u113 Z2532 113),Z6620,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3264,Z7284,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4815 u26 26) u72 72) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1549 u90 90),(R Z5871 u112 112),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2727 113),Z6777,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3521,Z7657,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3602,Z7686,(R u65 Z24 65)⟩,⟨(R u15 Z762 15),(R (R Z4891 u72 72) u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1653 u88 88),Z6000,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2779 u38 38),Z6833,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u65 Z225 65),Z3863,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1052,(R (R Z5102 u26 26) u90 90),Z1052,Z1052⟩,⟨Z2135,Z6164,Z2135,Z2135⟩,⟨(R u127 Z3051 127),Z6991,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z512,Z4306,Z512,Z512⟩,⟨(R u24 Z1184 24),(R Z5414 u112 112),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2345,Z6436,Z2345,Z2345⟩,⟨Z3198,Z7171,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z656 79),Z4708,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1443 u90 90),(R (R Z5576 u26 26) u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u113 Z2569 113),Z6685,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3326,Z7351,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3665,Z7727,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4937,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z6038,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2860,Z6882,Z2860,Z2860⟩⟩,⟨⟨(R Z273 u38 38),(R (R Z3918 u26 26) u90 90),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u24 Z1078 24),(R (R Z5187 u112 112) u120 120),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u42 Z2155 42),Z6210,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z3095,Z7049,Z3095,Z3095⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4376 u26 26) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1257 u26 26),(R Z5440 u120 120),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2384,Z6488,Z2384,Z2384⟩,⟨Z3223,Z7224,Z3223,Z3223⟩⟩,⟨⟨Z694,(R (R Z4747 u72 72) u112 112),Z694,Z694⟩,⟨Z1495,(R Z5640 u120 120),Z1495,Z1495⟩,⟨(R u113 Z2624 113),Z6714,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3417,Z7431,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3759,Z7812,(R u1 Z104 1)⟩,⟨Z937,Z4964,Z937,Z937⟩,⟨(R u102 Z1905 102),Z6086,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2947 113),Z6908,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4044 u72 72),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1094,(R (R Z5334 u26 26) u90 90),Z1094,Z1094⟩,⟨Z2237,Z6250,Z2237,Z2237⟩,⟨Z3118,Z7107,Z3118,Z3118⟩⟩,⟨⟨Z590,(R Z4440 u103 103),Z590,Z590⟩,⟨Z1351,(R Z5507 u120 120),Z1351,Z1351⟩,⟨(R u49 Z2510 49),Z6570,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3252 127),Z7260,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z716,(R (R Z4795 u72 72) u112 112),Z716,Z716⟩,⟨Z1528,Z5752,Z1528,Z1528⟩,⟨(R u100 (R u84 Z2683 84) 100),Z6747,(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩,⟨Z3489,Z7488,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3810,Z7850,(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z1010 84),Z5010,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1990,Z6124,Z1990,Z1990⟩,⟨(R Z3013 u90 90),Z6944,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4136 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1126 u88 88),Z5367,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u100 Z2277 100),Z6306,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u127 Z3154 127),Z7143,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z612,Z4546,Z612,Z612⟩,⟨Z1401,(R (R Z5530 u26 26) u90 90),Z1401,Z1401⟩,⟨(R u113 Z2536 113),Z6654,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3268 63),Z7288,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R (R Z4823 u26 26) u72 72) u90 90) u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5935,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2738 113),Z6791,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3546,Z7663,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3561,Z7675,(R u1 Z5 1)⟩,⟨(R u79 Z750 79),(R (R Z4835 u72 72) u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5962,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2750,Z6818,Z2750,Z2750⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z3817,(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,⟨(R (R u84 Z1018 84) u88 88),Z5045,(R (R u84 Z1018 84) u88 88),(R (R u84 Z1018 84) u88 88)⟩,⟨(R u42 Z2086 42),Z6138,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨Z3018,Z6977,Z3018,Z3018⟩⟩,⟨⟨Z460,Z4188,Z460,Z460⟩,⟨(R u24 Z1132 24),Z5372,(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2300,Z6330,Z2300,Z2300⟩,⟨(R u127 Z3166 127),Z7160,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z617,(R Z4648 u103 103),Z617,Z617⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R (R Z5538 u26 26) u90 90) u112 112),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u49 Z2542 49),Z6666,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3274 63),Z7296,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3619,Z7707,(R u65 Z30 65)⟩,⟨(R u15 Z767 15),(R (R (R Z4898 u72 72) u112 112) u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6020,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u102 Z2799 102),Z6838,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3874,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1063,(R (R (R Z5111 u26 26) u90 90) u112 112),Z1063,Z1063⟩,⟨(R u42 Z2142 42),Z6174,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u127 Z3063 127),Z7029,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4316 u26 26) u90 90),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u24 Z1192 24),(R (R Z5419 u26 26) u90 90),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2352,Z6458,Z2352,Z2352⟩,⟨Z3208,Z7185,Z3208,Z3208⟩⟩,⟨⟨Z671,(R Z4724 u120 120),Z671,Z671⟩,⟨Z1466,(R (R (R (R Z5581 u26 26) u90 90) u112 112) u120 120),Z1466,Z1466⟩,⟨(R Z2593 u98 98),Z6694,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3357,Z7386,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3688,Z7732,(R u65 Z64 65)⟩,⟨(R (R Z886 u20 20) u26 26),Z4946,(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z6052,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u24 Z2877 24),Z6890,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u102 Z291 102),(R Z3992 u72 72),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1083,Z5314,Z1083,Z1083⟩,⟨Z2203,Z6220,Z2203,Z2203⟩,⟨Z3101,Z7057,Z3101,Z3101⟩⟩,⟨⟨Z576,(R (R Z4401 u26 26) u90 90),Z576,Z576⟩,⟨Z1277,Z5453,Z1277,Z1277⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6510,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3228,Z7234,Z3228,Z3228⟩⟩,⟨⟨Z703,(R (R (R Z4754 u26 26) u72 72) u90 90),Z703,Z703⟩,⟨Z1502,(R Z5739 u112 112),Z1502,Z1502⟩,⟨(R u113 Z2636 113),Z6727,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3451,Z7441,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,Z7836,(R u65 Z126 65)⟩,⟨(R u84 Z949 84),(R (R Z4973 u26 26) u90 90),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6096,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u113 Z2958 113),Z6916,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z406,Z4072,Z406,Z406⟩,⟨Z1109,(R (R Z5339 u26 26) u90 90),Z1109,Z1109⟩,⟨(R u42 Z2243 42),Z6272,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3123,Z7114,Z3123,Z3123⟩⟩,⟨⟨Z599,(R Z4460 u120 120),Z599,Z599⟩,⟨Z1370,(R (R Z5515 u26 26) u90 90),Z1370,Z1370⟩,⟨(R u113 Z2525 113),Z6596,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3257 127),Z7268,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z721,(R Z4807 u72 72),Z721,Z721⟩,⟨Z1536,(R Z5860 u120 120),Z1536,Z1536⟩,⟨Z2700,Z6760,Z2700,Z2700⟩,⟨Z3498,Z7635,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3579,Z7679,(R u1 Z12 1)⟩,⟨(R u79 Z754 79),(R Z4853 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u24 Z1617 24),Z5970,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2764,Z6824,Z2764,Z2764⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3847,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R (R u84 Z1022 84) u88 88),(R Z5054 u120 120),(R (R u84 Z1022 84) u88 88),(R (R u84 Z1022 84) u88 88)⟩,⟨Z2122,Z6150,Z2122,Z2122⟩,⟨(R u63 Z3025 63),Z6981,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z496,(R (R Z4260 u26 26) u90 90),Z496,Z496⟩,⟨Z1171,Z5406,Z1171,Z1171⟩,⟨Z2317,Z6340,Z2317,Z2317⟩,⟨Z3185,Z7164,Z3185,Z3185⟩⟩,⟨⟨(R u15 Z622 15),(R Z4684 u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u84 Z1428 84),(R (R (R (R Z5562 u26 26) u90 90) u103 103) u112 112),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 Z2546 49),Z6672,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R (R Z3316 u112 112) u120 120),Z7340,(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,Z7720,(R u1 Z36 1)⟩,⟨(R u79 Z790 79),(R (R Z4902 u72 72) u120 120),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1765,Z6024,Z1765,Z1765⟩,⟨(R u63 Z2815 63),Z6870,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z247,Z3879,Z247,Z247⟩,⟨Z1070,Z5143,Z1070,Z1070⟩,⟨(R u42 (R u34 Z2147 34) 42),Z6189,(R u42 (R u34 Z2147 34) 42),(R u42 (R u34 Z2147 34) 42)⟩,⟨Z3086,Z7035,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z543 79),(R Z4340 u103 103),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u24 Z1202 24),(R (R (R Z5427 u26 26) u90 90) u112 112),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u42 Z2360 42),Z6474,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3214,Z7194,Z3214,Z3214⟩⟩,⟨⟨Z685,(R Z4736 u72 72),Z685,Z685⟩,⟨Z1471,(R (R (R Z5585 u26 26) u90 90) u120 120),Z1471,Z1471⟩,⟨(R u49 Z2597 49),Z6702,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3375,Z7390,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3719,Z7790,(R Z87 u98 98)⟩,⟨(R u84 Z902 84),Z4950,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1871,Z6060,Z1871,Z1871⟩,⟨(R u49 Z2921 49),Z6898,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z300,(R Z4006 u72 72),Z300,Z300⟩,⟨(R u24 Z1087 24),(R Z5324 u120 120),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2217,Z6228,Z2217,Z2217⟩,⟨Z3110,Z7067,Z3110,Z3110⟩⟩,⟨⟨Z581,(R (R (R Z4409 u26 26) u90 90) u120 120),Z581,Z581⟩,⟨(R Z1285 u90 90),Z5462,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6520,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3237 63),Z7239,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z708,(R Z4766 u72 72),Z708,Z708⟩,⟨Z1509,(R Z5744 u120 120),Z1509,Z1509⟩,⟨Z2658,Z6736,Z2658,Z2658⟩,⟨Z3458,Z7477,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3773,Z7841,(R u65 Z130 65)⟩,⟨Z969,(R (R Z4977 u26 26) u90 90),Z969,Z969⟩,⟨(R u102 Z1960 102),Z6104,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u42 Z2968 42),Z6927,(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u1 Z426 1),Z4098,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1119,Z5347,Z1119,Z1119⟩,⟨Z2249,Z6280,Z2249,Z2249⟩,⟨(R u63 Z3127 63),Z7119,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z604,Z4492,Z604,Z604⟩,⟨Z1388,(R (R Z5519 u26 26) u90 90),Z1388,Z1388⟩,⟨(R u113 Z2529 113),Z6612,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3261 127),Z7279,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4812 u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1546,(R Z5867 u120 120),Z1546,Z1546⟩,⟨(R u49 Z2707 49),Z6767,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3506,Z7641,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,Z7683,(R u65 Z21 65)⟩,⟨(R u15 Z759 15),(R Z4858 u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1644,Z5994,Z1644,Z1644⟩,⟨(R Z2776 u38 38),Z6828,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u1 Z212 1),Z3860,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1046,Z5086,Z1046,Z1046⟩,⟨(R Z2131 u106 106),Z6158,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3045 127),Z6988,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4300 u112 112),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R Z1179 u88 88),Z5411,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2342,Z6430,Z2342,Z2342⟩,⟨Z3195,Z7168,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z646 79),(R Z4696 u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u84 Z1438 84),(R (R Z5572 u26 26) u90 90),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u49 Z2550 49),Z6680,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3321,Z7348,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3642,Z7724,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4910,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1800 100),Z6032,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u127 Z2847 127),Z6879,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z270 u38 38),Z3885,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1075,(R Z5183 u112 112),Z1075,Z1075⟩,⟨(R u42 Z2152 42),Z6200,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨Z3092,Z7042,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z551 79),(R Z4360 u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1235,Z5431,Z1235,Z1235⟩,⟨(R Z2372 u38 38),Z6482,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3220,Z7200,Z3220,Z3220⟩⟩,⟨⟨Z691,(R Z4740 u72 72),Z691,Z691⟩,⟨Z1482,Z5603,Z1482,Z1482⟩,⟨(R u49 Z2610 49),Z6710,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3395,Z7397,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3746,Z7809,(R u1 Z92 1)⟩,⟨Z917,Z4955,Z917,Z917⟩,⟨(R (R Z1893 u33 33) u38 38),Z6080,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R u113 Z2940 113),Z6902,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4032 u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u24 Z1091 24),(R (R Z5328 u26 26) u90 90),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2230,Z6242,Z2230,Z2230⟩,⟨Z3114,Z7079,Z3114,Z3114⟩⟩,⟨⟨Z587,(R (R Z4420 u26 26) u90 90),Z587,Z587⟩,⟨Z1343,Z5502,Z1343,Z1343⟩,⟨(R Z2478 u40 40),Z6528,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3249 127),Z7245,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z713,(R Z4788 u72 72),Z713,Z713⟩,⟨Z1516,(R Z5749 u112 112),Z1516,Z1516⟩,⟨(R (R Z2673 u20 20) u36 36),Z6744,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3465,Z7484,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z152,Z3795,Z7846,Z152⟩,⟨(R u84 Z1004 84),Z5006,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u102 Z1970 102),Z6112,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2992,Z6934,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z441 65),(R Z4112 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1123 u88 88),Z5351,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u42 Z2258 42),Z6288,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u127 Z3151 127),Z7126,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z609,Z4530,Z609,Z609⟩,⟨Z1393,(R (R Z5527 u26 26) u90 90),Z1393,Z1393⟩,⟨(R u113 Z2533 113),Z6624,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3265 63),Z7285,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4820 u26 26) u72 72) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1551 u90 90),(R Z5872 u120 120),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2731 113),Z6781,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3524,Z7659,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,Z7687,(R u65 Z25 65)⟩,⟨(R u15 Z763 15),(R Z4892 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1654 u88 88),Z6008,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u102 Z2787 102),Z6834,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z226 65),Z3864,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1053,(R (R Z5103 u26 26) u90 90),Z1053,Z1053⟩,⟨(R u42 (R u34 Z2138 34) 42),Z6166,(R u42 (R u34 Z2138 34) 42),(R u42 (R u34 Z2138 34) 42)⟩,⟨(R u127 Z3056 127),Z7008,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4308,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u24 Z1185 24),(R Z5415 u120 120),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2347,Z6438,Z2347,Z2347⟩,⟨Z3200,Z7172,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4712 u112 112) u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1447,(R (R (R Z5577 u26 26) u90 90) u112 112),Z1447,Z1447⟩,⟨(R u113 Z2571 113),Z6686,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3328,Z7352,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3668,Z7728,(R u34 (R u1 Z44 1) 34)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4938 u26 26) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6040,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u24 Z2863 24),Z6883,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨Z281,Z3926,Z281,Z281⟩,⟨(R u24 Z1079 24),(R Z5189 u112 112),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u42 (R u34 Z2156 34) 42),Z6212,(R u42 (R u34 Z2156 34) 42),(R u42 (R u34 Z2156 34) 42)⟩,⟨Z3096,Z7050,Z3096,Z3096⟩⟩,⟨⟨Z562,(R (R Z4377 u26 26) u90 90),Z562,Z562⟩,⟨(R Z1259 u26 26),Z5442,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u102 Z2394 102),Z6490,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3224,Z7227,Z3224,Z3224⟩⟩,⟨⟨Z695,(R (R Z4748 u72 72) u120 120),Z695,Z695⟩,⟨Z1496,Z5658,Z1496,Z1496⟩,⟨(R u113 Z2632 113),Z6716,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3418,Z7432,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3760,Z7817,(R u65 Z115 65)⟩,⟨(R Z939 u20 20),(R (R Z4966 u26 26) u90 90),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u102 Z1906 102),Z6088,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2952 113),Z6912,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4048 u72 72),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1095,(R (R Z5335 u26 26) u90 90),Z1095,Z1095⟩,⟨Z2238,Z6252,Z2238,Z2238⟩,⟨Z3119,Z7109,Z3119,Z3119⟩⟩,⟨⟨Z591,Z4446,Z591,Z591⟩,⟨Z1357,Z5508,Z1357,Z1357⟩,⟨(R u49 Z2514 49),Z6580,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3253 127),Z7261,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z717,(R Z4797 u72 72),Z717,Z717⟩,⟨Z1529,(R (R (R Z5832 u103 103) u112 112) u120 120),Z1529,Z1529⟩,⟨(R u100 Z2687 100),Z6749,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3491,Z7573,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3811,Z7851,(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z1011 84),Z5011,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z2001 u40 40),Z6126,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z3014 u90 90) u106 106),Z6945,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z450 65),Z4140,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1127,Z5368,Z1127,Z1127⟩,⟨Z2278,Z6308,Z2278,Z2278⟩,⟨(R u127 Z3162 127),Z7144,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z613,(R Z4628 u103 103),Z613,Z613⟩,⟨Z1404,(R (R Z5531 u26 26) u90 90),Z1404,Z1404⟩,⟨(R u113 Z2537 113),Z6656,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3269 63),Z7289,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4824 u26 26) u72 72) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5954,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2739 113),Z6792,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3547,Z7664,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3572,Z7676,(R u1 Z6 1)⟩,⟨(R u79 Z751 79),(R Z4836 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5964,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2753,Z6820,Z2753,Z2753⟩⟩,⟨⟨(R u84 Z181 84),Z3823,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R u84 Z1019 84) u88 88),(R Z5048 u120 120),(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨(R u42 Z2089 42),Z6140,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u63 Z3019 63),Z6978,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u42 Z472 42),Z4256,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1155,(R Z5395 u103 103),Z1155,Z1155⟩,⟨Z2312,Z6334,Z2312,Z2312⟩,⟨Z3175,Z7161,Z3175,Z3175⟩⟩,⟨⟨Z618,Z4676,Z618,Z618⟩,⟨(R u84 Z1425 84),(R (R (R Z5539 u26 26) u90 90) u120 120),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u49 Z2543 49),Z6668,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3291 127),Z7305,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,Z7709,(R u65 Z32 65)⟩,⟨(R u15 Z768 15),(R (R Z4899 u72 72) u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6021,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2801 u120 120),Z6859,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u65 Z238 65),Z3875,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1064,(R (R (R Z5112 u26 26) u90 90) u120 120),Z1064,Z1064⟩,⟨(R u42 (R u34 Z2144 34) 42),Z6182,(R u42 (R u34 Z2144 34) 42),(R u42 (R u34 Z2144 34) 42)⟩,⟨Z3068,Z7030,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z530 15),Z4320,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u24 Z1196 24),(R (R Z5420 u26 26) u90 90),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R u42 Z2354 42),Z6460,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3209,Z7186,Z3209,Z3209⟩⟩,⟨⟨Z677,(R Z4728 u120 120),Z677,Z677⟩,⟨Z1468,(R (R (R Z5582 u26 26) u90 90) u112 112),Z1468,Z1468⟩,⟨Z2594,Z6696,Z2594,Z2594⟩,⟨Z3359,Z7387,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3710,Z7786,(R u65 Z66 65)⟩,⟨(R Z887 u20 20),Z4947,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z6054,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R Z2880 u40 40),Z6895,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u102 Z292 102),(R (R (R Z3994 u26 26) u72 72) u90 90),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1084,Z5316,Z1084,Z1084⟩,⟨Z2204,Z6222,Z2204,Z2204⟩,⟨Z3107,Z7062,Z3107,Z3107⟩⟩,⟨⟨Z577,(R (R Z4404 u26 26) u90 90),Z577,Z577⟩,⟨Z1280,Z5458,Z1280,Z1280⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6512,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3229,Z7235,Z3229,Z3229⟩⟩,⟨⟨Z704,(R Z4757 u72 72),Z704,Z704⟩,⟨Z1503,(R Z5740 u120 120),Z1503,Z1503⟩,⟨Z2645,Z6729,Z2645,Z2645⟩,⟨Z3452,Z7442,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,Z7837,(R u65 Z127 65)⟩,⟨(R u84 Z950 84),(R (R Z4974 u26 26) u90 90),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6098,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2961,Z6917,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z411 1),Z4076,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1110,Z5341,Z1110,Z1110⟩,⟨(R u42 Z2245 42),Z6274,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3124,Z7115,Z3124,Z3124⟩⟩,⟨⟨Z600,Z4462,Z600,Z600⟩,⟨Z1371,(R (R Z5516 u26 26) u90 90),Z1371,Z1371⟩,⟨(R u113 Z2526 113),Z6600,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3258 127),Z7269,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z722,(R (R Z4809 u72 72) u112 112),Z722,Z722⟩,⟨Z1540,Z5862,Z1540,Z1540⟩,⟨(R u49 Z2701 49),Z6761,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3500,Z7638,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3581,Z7680,(R (R u1 Z18 1) u33 33)⟩,⟨(R u79 Z755 79),(R (R Z4855 u72 72) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u24 Z1620 24),Z5982,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨Z2768,Z6825,Z2768,Z2768⟩⟩,⟨⟨Z194,Z3854,Z194,Z194⟩,⟨Z1023,(R Z5055 u120 120),Z1023,Z1023⟩,⟨Z2125,Z6152,Z2125,Z2125⟩,⟨(R u63 Z3031 63),Z6983,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z506 u90 90),Z4264,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1174,(R Z5408 u112 112),Z1174,Z1174⟩,⟨Z2318,Z6342,Z2318,Z2318⟩,⟨Z3188,Z7165,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z631 15),Z4686,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u84 Z1429 84),(R (R (R (R Z5563 u26 26) u90 90) u103 103) u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6674,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨Z3317,Z7341,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3637,Z7721,(R u1 Z37 1)⟩,⟨(R (R Z810 u72 72) u112 112),(R Z4903 u72 72),(R (R Z810 u72 72) u112 112),(R (R Z810 u72 72) u112 112)⟩,⟨(R (R Z1788 u33 33) u36 36),Z6026,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u63 Z2823 63),Z6873,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z261,Z3880,Z261,Z261⟩,⟨Z1071,(R Z5144 u112 112),Z1071,Z1071⟩,⟨(R u42 Z2149 42),Z6190,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨Z3087,Z7036,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z544 79),Z4348,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u24 (R Z1203 u20 20) 24),(R (R (R Z5428 u26 26) u90 90) u120 120),(R u24 (R Z1203 u20 20) 24),(R u24 (R Z1203 u20 20) 24)⟩,⟨(R u42 Z2361 42),Z6476,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3215,Z7197,Z3215,Z3215⟩⟩,⟨⟨Z688,(R (R (R Z4737 u26 26) u72 72) u90 90),Z688,Z688⟩,⟨Z1478,(R (R Z5586 u26 26) u90 90),Z1478,Z1478⟩,⟨(R u49 Z2598 49),Z6704,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3376,Z7391,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z88,Z3733,Z7796,Z88⟩,⟨(R u84 Z903 84),Z4951,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1885,Z6066,Z1885,Z1885⟩,⟨(R u49 Z2927 49),Z6899,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4008 u72 72),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 Z1088 24),Z5325,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2218,Z6230,Z2218,Z2218⟩,⟨Z3111,Z7070,Z3111,Z3111⟩⟩,⟨⟨Z583,(R (R (R Z4410 u26 26) u90 90) u120 120),Z583,Z583⟩,⟨(R Z1286 u90 90),(R (R Z5485 u103 103) u120 120),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2475 u40 40),Z6522,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3238 63),Z7240,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z709,(R Z4784 u72 72),Z709,Z709⟩,⟨Z1510,Z5746,Z1510,Z1510⟩,⟨(R Z2669 u20 20),Z6737,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3460,Z7480,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z139,Z3774,Z7843,Z139⟩,⟨(R u84 Z998 84),(R (R Z4978 u26 26) u90 90),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6106,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u42 Z2977 42),Z6928,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u65 Z434 65),Z4100,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1120,(R Z5348 u112 112),Z1120,Z1120⟩,⟨Z2252,Z6282,Z2252,Z2252⟩,⟨(R u63 Z3128 63),Z7123,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z605,Z4496,Z605,Z605⟩,⟨Z1389,(R (R Z5520 u26 26) u90 90),Z1389,Z1389⟩,⟨(R u113 Z2530 113),Z6616,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3262 127),Z7282,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4813 u26 26) u72 72) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1547 u90 90),(R (R Z5869 u112 112) u120 120),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2717 49),Z6768,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3517,Z7642,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,Z7684,(R u65 Z22 65)⟩,⟨(R u15 Z760 15),(R (R (R Z4879 u72 72) u103 103) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1645,Z5996,Z1645,Z1645⟩,⟨(R Z2777 u38 38),Z6830,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u1 Z213 1),Z3861,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1048,Z5087,Z1048,Z1048⟩,⟨(R Z2133 u106 106),Z6160,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3049 127),Z6989,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4301 u120 120),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R Z1180 u88 88),(R (R Z5412 u112 112) u120 120),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2343,Z6432,Z2343,Z2343⟩,⟨Z3196,Z7169,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z647 79),(R Z4700 u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1439,(R (R (R Z5573 u26 26) u90 90) u112 112),Z1439,Z1439⟩,⟨(R u49 (R u34 Z2551 34) 49),Z6682,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3322,Z7349,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3649,Z7725,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4917 u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1817 u103 103),Z6034,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u127 Z2850 127),Z6880,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z271 u38 38),Z3886,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1076,(R Z5184 u120 120),Z1076,Z1076⟩,⟨(R u42 (R u34 Z2153 34) 42),Z6202,(R u42 (R u34 Z2153 34) 42),(R u42 (R u34 Z2153 34) 42)⟩,⟨Z3093,Z7047,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4372 u26 26) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1248,Z5432,Z1248,Z1248⟩,⟨(R u102 Z2382 102),Z6484,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3221,Z7201,Z3221,Z3221⟩⟩,⟨⟨Z692,(R Z4745 u72 72),Z692,Z692⟩,⟨Z1483,(R Z5605 u120 120),Z1483,Z1483⟩,⟨(R u113 Z2621 113),Z6712,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3412,Z7423,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,Z7810,(R u1 Z100 1)⟩,⟨Z935,(R Z4962 u112 112),Z935,Z935⟩,⟨(R (R Z1894 u33 33) u38 38),Z6082,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u113 Z2943 113),Z6905,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4036 u72 72) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u24 Z1092 24),(R (R Z5329 u26 26) u90 90),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2235,Z6244,Z2235,Z2235⟩,⟨Z3116,Z7080,Z3116,Z3116⟩⟩,⟨⟨Z588,Z4424,Z588,Z588⟩,⟨Z1344,(R (R Z5503 u112 112) u120 120),Z1344,Z1344⟩,⟨(R Z2479 u40 40),Z6530,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3250 127),Z7246,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z714,(R Z4793 u72 72),Z714,Z714⟩,⟨Z1520,(R Z5750 u120 120),Z1520,Z1520⟩,⟨(R u100 Z2681 100),Z6745,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3467,Z7485,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3799,Z7847,(R Z163 u36 36)⟩,⟨(R u84 Z1005 84),(R Z5008 u112 112),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u102 (R Z1975 u98 98) 102),Z6118,(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨Z3002,Z6935,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z446 65),Z4116,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1124 u88 88),(R Z5360 u120 120),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2261,Z6290,Z2261,Z2261⟩,⟨(R u127 Z3152 127),Z7127,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z610,(R Z4538 u112 112),Z610,Z610⟩,⟨Z1394,(R (R (R Z5528 u26 26) u90 90) u112 112),Z1394,Z1394⟩,⟨(R u113 Z2534 113),Z6626,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3266 63),Z7286,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4821 u26 26) u72 72) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1552 u90 90),Z5878,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2732 113),Z6782,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3525,Z7661,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,Z7700,(R u65 Z26 65)⟩,⟨(R u15 Z764 15),(R (R Z4894 u72 72) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1655,Z6010,Z1655,Z1655⟩,⟨(R u102 Z2789 102),Z6835,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u65 Z227 65),Z3866,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1057,(R (R Z5104 u26 26) u90 90),Z1057,Z1057⟩,⟨(R u42 Z2139 42),Z6168,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u127 Z3057 127),Z7022,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4312,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u24 Z1186 24),(R Z5416 u120 120),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2348,Z6440,Z2348,Z2348⟩,⟨Z3201,Z7177,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z658 79),(R Z4714 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1452,(R (R (R Z5578 u26 26) u90 90) u120 120),Z1452,Z1452⟩,⟨(R u113 Z2572 113),Z6688,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3351,Z7365,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3680,Z7729,(R u34 (R u1 Z45 1) 34)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4939,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1852 100),Z6042,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u24 Z2866 24),Z6884,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u102 Z282 102),(R Z3976 u72 72),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u24 Z1080 24),(R Z5190 u120 120),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u42 Z2159 42),Z6214,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨Z3097,Z7051,Z3097,Z3097⟩⟩,⟨⟨Z565,(R (R Z4380 u26 26) u90 90),Z565,Z565⟩,⟨(R Z1260 u26 26),Z5449,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6492,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3225,Z7229,Z3225,Z3225⟩⟩,⟨⟨Z696,(R Z4749 u72 72),Z696,Z696⟩,⟨Z1497,Z5661,Z1497,Z1497⟩,⟨(R u113 Z2633 113),Z6719,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3432,Z7433,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3761,Z7833,(R u65 Z116 65)⟩,⟨(R Z940 u20 20),(R (R Z4967 u26 26) u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1907 102),Z6090,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2953 113),Z6913,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u24 Z365 24),Z4060,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1096,(R (R (R Z5336 u26 26) u90 90) u112 112),Z1096,Z1096⟩,⟨Z2240,Z6260,Z2240,Z2240⟩,⟨Z3120,Z7110,Z3120,Z3120⟩⟩,⟨⟨Z593,Z4448,Z593,Z593⟩,⟨Z1364,(R (R Z5509 u26 26) u90 90),Z1364,Z1364⟩,⟨(R u49 Z2515 49),Z6588,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3254 127),Z7262,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z718,(R Z4798 u72 72),Z718,Z718⟩,⟨Z1530,(R (R Z5857 u112 112) u120 120),Z1530,Z1530⟩,⟨(R u84 Z2688 84),Z6752,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3493,Z7585,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3813,Z7852,(R (R Z167 u20 20) u36 36)⟩,⟨(R u84 Z1012 84),(R (R Z5033 u103 103) u120 120),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z2002 u40 40),Z6128,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z3015 u90 90) u106 106),Z6970,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z452 65),Z4172,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1128 u88 88),(R Z5369 u112 112),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u100 Z2288 100),Z6314,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u127 Z3163 127),Z7151,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z614,(R Z4632 u103 103),Z614,Z614⟩,⟨Z1413,(R (R (R Z5534 u26 26) u90 90) u103 103),Z1413,Z1413⟩,⟨(R u113 Z2538 113),Z6658,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3270 63),Z7290,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4825 u26 26) u72 72) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5956,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2743 113),Z6806,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3551,Z7665,Z3551,Z3551⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35579 ok35579)
