import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s15546 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117656066457686) (lf 57349) (lf 57349)) (node (lf 31339638464533) (lf 891802890870915108) (lf 31339638464533) (lf 31339638464533)) (lf 7986896979) (lf 878301993096364056)) (node (node (lf 1206980094170578948) (lf 1004400584444756004) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1564735) (lf 1044938474891575356) (lf 1564735) (lf 1564735)) (lf 14020102025499227553852) (lf 1080977173353726030)) (node (node (lf 87971199107208) (lf 134153237332036) (lf 87971199107208) (lf 87971199107208)) (lf 1728595) (lf 3408159) (lf 819738701508034584)) (node (node (lf 127005875364007) (lf 945859281344233484) (lf 127005875364007) (lf 127005875364007)) (lf 7315693605) (lf 3293529) (lf 131953610063926))) (node (node (node (lf 1409359877) (lf 1004400582565707784) (lf 1409359877) (lf 1409359877)) (node (lf 31339772796951) (lf 945846088949710884) (lf 31339772796951) (lf 31339772796951)) (lf 16712114405) (lf 117660831105052)) (node (node (lf 7600842263877932630150) (lf 122606687027238) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1597507) (lf 9445859000902036996286) (lf 136352529088632)) (node (node (lf 1319063) (lf 74770548883464) (lf 1319063) (lf 1319063)) (lf 1108007568553951430) (lf 3244331) (lf 9150512885654113337368)) (node (node (lf 10994736874783047434250) (lf 1098969576328445972) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 15638257863) (lf 3309929) (lf 1638524))) (node (node (node (lf 4764852231) (lf 105014500835340) (lf 4764852231) (lf 4764852231)) (node (lf 66524279136281) (lf 945853783786061874) (lf 66524279136281) (lf 66524279136281)) (lf 16577880279) (lf 1638563)) (node (node (lf 14161436819) (lf 105015306387506) (lf 14161436819) (lf 14161436819)) (lf 12027736550504854511682) (lf 3219847) (lf 9150449830861283524624)) (node (node (lf 4362346521) (lf 765686708007419912) (lf 4362346521) (lf 4362346521)) (lf 778331) (lf 3506491) (lf 14362001436)) (node (node (lf 1581201) (lf 127550328602644) (lf 1581201) (lf 1581201)) (lf 9150666052579048063176) (lf 3277175) (lf 900825490670485556))) (node (node (node (lf 10268844169) (lf 12818251796) (lf 10268844169) (lf 10268844169)) (node (lf 9224227824150620029098) (lf 108856349327416) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1153058410315284712) (lf 878307492667850806)) (node (node (lf 14429659287) (lf 127558314950712) (lf 14429659287) (lf 14429659287)) (lf 12175328513094792527882) (lf 3375377) (lf 117657945423896)) (node (node (lf 1315079680977813508) (lf 74774039003144) (lf 1315079680977813508) (lf 1315079680977813508)) (lf 1876131) (lf 3211591) (lf 136351119769646)) (node (node (lf 8929061900174174208146) (lf 747687701855387684) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 7449731119) (lf 13087014947) (lf 963872581281824826)))) (node (node (node (node (lf 155659) (lf 122604673818632) (lf 155659) (lf 155659)) (node (lf 64325524299813) (lf 1098968476816965668) (lf 64325524299813) (lf 64325524299813)) (lf 16577896691) (lf 963859940656201752)) (node (node (lf 1140973575) (lf 122606552907812) (lf 1140973575) (lf 1140973575)) (node (lf 516143) (lf 127550597431364) (lf 516143) (lf 516143)) (lf 909375) (lf 117660831187030)) (node (node (lf 10738671752) (lf 122608834936902) (lf 10738671752) (lf 10738671752)) (lf 12470404365078690807826) (lf 3178789) (lf 8855274908481676066840)) (node (node (lf 15637733541) (lf 801730896981164052) (lf 15637733541) (lf 15637733541)) (lf 16443580645) (lf 3318163) (lf 13423296570))) (node (node (node (lf 2483134469) (lf 860290892048072712) (lf 2483134469) (lf 2483134469)) (node (lf 93696104730989123407855638) (lf 9002812839971183280166) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 2023543) (lf 13087244316)) (node (node (lf 1224996691971784716) (lf 122606687174694) (lf 1224996691971784716) (lf 1224996691971784716)) (lf 680003) (lf 8658067521) (lf 7084234350616960499728)) (node (node (lf 1269911) (lf 801715503818244104) (lf 1269911) (lf 1269911)) (lf 9076798001593970114710) (lf 3457327) (lf 963853891463200792)) (node (node (lf 837765199679471754) (lf 945849385739436052) (lf 837765199679471754) (lf 837765199679471754)) (lf 9076870068535266164902) (lf 3285391) (lf 136353804124246))) (node (node (node (lf 13355786375) (lf 12818350092) (lf 13355786375) (lf 13355786375)) (node (lf 66524816023577) (lf 9002857882564526833714) (lf 66524816023577) (lf 66524816023577)) (lf 16577650871) (lf 1335392)) (node (node (lf 83417800140907063963435012) (lf 1044957721042681906) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8486466157489772093634) (lf 3318163) (lf 10200776728)) (node (node (lf 6510092321) (lf 9002812823478508863496) (lf 6510092321) (lf 6510092321)) (lf 1827023) (lf 3408193) (lf 1015836)) (node (node (lf 1466419) (lf 891816085010481172) (lf 1466419) (lf 1466419)) (lf 7181262891) (lf 3187075) (lf 7896134304032744914996))) (node (node (node (lf 1812045835) (lf 14965833748) (lf 1812045835) (lf 1812045835)) (node (lf 68723839311931) (lf 7248314424) (lf 68723839311931) (lf 68723839311931)) (lf 140754200461544) (lf 1116999922186387510)) (node (node (lf 14429905047) (lf 105015977476156) (lf 14429905047) (lf 14429905047)) (lf 43435743043599) (lf 3522833) (lf 136349643374616)) (node (node (lf 10773348927598900822020) (lf 4563566604) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 1892515) (lf 3162443) (lf 13423247412)) (node (node (lf 31339638579237) (lf 747687705345048612) (lf 31339638579237) (lf 31339638579237)) (lf 16040911023) (lf 878301992559493136) (lf 1080969471202164800)))) (node (node (node (node (lf 1204357) (lf 105012487356424) (lf 1204357) (lf 1204357)) (node (lf 134702859460787) (lf 846766897147379748) (lf 134702859460787) (lf 134702859460787)) (lf 16577880243) (lf 1080947480969109528)) (node (node (lf 3154239495) (lf 1044940127917113380) (lf 3154239495) (lf 3154239495)) (lf 1564847) (lf 2105583) (lf 131954482479194)) (node (node (lf 3959644179) (lf 1044957723190165586) (lf 3959644179) (lf 3959644179)) (lf 1089988771729391762) (lf 3309861) (lf 9150449835259330035736)) (node (node (lf 1351817) (lf 891802890870751252) (lf 1351817) (lf 1351817)) (lf 7986815079) (lf 3490145) (lf 12885688384))) (node (node (node (lf 4630814725) (lf 1004418174752014344) (lf 4630814725) (lf 4630814725)) (node (lf 1107989974220161190) (lf 891803990382641190) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 7986896951) (lf 12080144436)) (node (node (lf 1543675923) (lf 1044957720237375526) (lf 1543675923) (lf 1543675923)) (lf 178125514752004) (lf 8657969249) (lf 13422952464)) (node (node (lf 1826967) (lf 1098953083653881864) (lf 1826967) (lf 1826967)) (lf 8120967193) (lf 3309875) (lf 83571205996568)) (node (node (lf 61026049810471) (lf 945853783786012692) (lf 61026049810471) (lf 61026049810471)) (lf 13282196226605860044900) (lf 3482023) (lf 16643981408))) (node (node (node (lf 13356032135) (lf 127558314950668) (lf 13356032135) (lf 13356032135)) (node (lf 32439015923739) (lf 9003056040948131495986) (lf 32439015923739) (lf 32439015923739)) (lf 66528306077753) (lf 16643981379)) (node (node (lf 1237015) (lf 4563918904) (lf 1237015) (lf 1237015)) (lf 8486466157489704943750) (lf 3227913) (lf 1080947480969052184)) (node (node (lf 319523) (lf 74771757203464) (lf 319523) (lf 319523)) (lf 876647) (lf 3547567) (lf 98967723868206)) (node (node (lf 92487031301390908245950482) (lf 115454224400404) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 68727060930667) (lf 3416479) (lf 8855301946572114755638))) (node (node (node (lf 2885902347) (lf 127556167467028) (lf 2885902347) (lf 2885902347)) (node (lf 68723839311925) (lf 127550597431352) (lf 68723839311925) (lf 68723839311925)) (lf 8255332443) (lf 13423370330)) (node (node (lf 1677910037) (lf 122608834625604) (lf 1677910037) (lf 1677910037)) (lf 1071978770998018190) (lf 3293461) (lf 7084360455804573614104)) (node (node (lf 1368103) (lf 891802890870751244) (lf 1368103) (lf 1368103)) (lf 1990819) (lf 3457359) (lf 131953475846196)) (node (node (lf 33538661834773) (lf 801730897383931940) (lf 33538661834773) (lf 33538661834773)) (lf 62129856946281) (lf 1080971122617221136) (lf 117661166731350)))) (node (node (node (node (lf 1335435) (lf 1004392885984198664) (lf 1335435) (lf 1335435)) (node (lf 134152566751396) (lf 1044925280483311652) (lf 134152566751396) (lf 134152566751396)) (lf 68727597867061) (lf 1335324)) (node (node (lf 13892706443) (lf 1099000915631702052) (lf 13892706443) (lf 13892706443)) (lf 11806492703664705568800) (lf 2056431) (lf 136352529055840)) (node (node (lf 10478020867438799962132) (lf 1099005865245966440) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 5839151175) (lf 3309863) (lf 1117002668952191000)) (node (node (lf 127554490237064) (lf 1098968476816801812) (lf 127554490237064) (lf 127554490237064)) (lf 7986798631) (lf 3228003) (lf 14362935382))) (node (node (node (lf 1006706695) (lf 1099000913752653832) (lf 1006706695) (lf 1006706695)) (node (lf 31339772813337) (lf 945849385739550762) (lf 31339772813337) (lf 31339772813337)) (lf 16712130803) (lf 12483584058)) (node (node (lf 3422773267) (lf 122606955462698) (lf 3422773267) (lf 3422773267)) (lf 1630279) (lf 17249018049) (lf 136349106503696)) (node (node (lf 2214830097) (lf 7748371176069194350600) (lf 2214830097) (lf 2214830097)) (lf 12765696389844703002650) (lf 3211577) (lf 12214255644)) (node (node (lf 8781505959233624260750) (lf 4563861524) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 16712016103) (lf 3195253) (lf 16644014200))) (node (node (node (lf 1188963496369373188) (lf 122606686879764) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 103916399648923) (lf 945859281344233528) (lf 103916399648923) (lf 103916399648923)) (lf 113643749955258445950943288) (lf 963877534318641198)) (node (node (lf 5838675991) (lf 14965882936) (lf 5838675991) (lf 5838675991)) (lf 15638012041) (lf 3178765) (lf 102264782405656)) (node (node (lf 1368227) (lf 846751501300236296) (lf 1368227) (lf 1368227)) (lf 1892581) (lf 3260741) (lf 13423198254)) (node (node (lf 133602945179827) (lf 108856617779220) (lf 133602945179827) (lf 133602945179827)) (lf 1957999) (lf 3473791) (lf 9150548930943806783542))) (node (node (node (lf 15944059559947) (lf 134155384815636) (lf 15944059559947) (lf 15944059559947)) (node (lf 105565801365684) (lf 891816085278998588) (lf 105565801365684) (lf 105565801365684)) (lf 138004951548090) (lf 13423370364)) (node (node (lf 1677893641) (lf 122609640030276) (lf 1677893641) (lf 1677893641)) (lf 1974473) (lf 3473693) (lf 9150395792063801491480)) (node (node (lf 10847144912192639614982) (lf 4563861516) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 7047258181) (lf 3195219) (lf 105565330604086)) (node (node (lf 64324987412501) (lf 7748434241857140441124) (lf 64324987412501) (lf 64324987412501)) (lf 1974505) (lf 10200834072) (lf 1117005965339394126))))) (node (node (node (node (node (lf 90117) (lf 1117010363654537302) (lf 90117) (lf 90117)) (node (lf 64325255864357) (lf 945846087204667428) (lf 64325255864357) (lf 64325255864357)) (lf 7986896947) (lf 878307490654584856)) (node (node (lf 1206980094371930116) (lf 105014366765092) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 532543) (lf 9003056046445689634876) (lf 532543) (lf 532543)) (lf 1007727) (lf 1117005970372755534)) (node (node (lf 10738671766) (lf 134155384815684) (lf 10738671766) (lf 10738671766)) (lf 63228026216531) (lf 3473695) (lf 8855256894083166552088)) (node (node (lf 8486322024707295297670) (lf 108856349327372) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 7852564549) (lf 3359067) (lf 136351656640566))) (node (node (node (lf 2483101701) (lf 74771019005960) (lf 2483101701) (lf 2483101701)) (node (lf 65424767508531) (lf 1044925280752042020) (lf 65424767508531) (lf 65424767508531)) (lf 16712114357) (lf 13087014940)) (node (node (lf 1187857) (lf 860290894061338662) (lf 1187857) (lf 1187857)) (lf 565315) (lf 8658067577) (lf 684626310076760080)) (node (node (lf 1319055) (lf 846751500762972168) (lf 1319055) (lf 1319055)) (lf 999917328870719638) (lf 3309867) (lf 963853889181499416)) (node (node (lf 10994736881380117200906) (lf 93462246801428) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 16040911015) (lf 3342697) (lf 136353267253326))) (node (node (node (lf 2617434119) (lf 122606686879756) (lf 2617434119) (lf 2617434119)) (node (lf 35737953542169) (lf 1044932977064607794) (lf 35737953542169) (lf 35737953542169)) (lf 16577880247) (lf 13825761358)) (node (node (lf 15944596496403) (lf 122607492431922) (lf 15944596496403) (lf 15944596496403)) (lf 12027736546106338197510) (lf 3260675) (lf 927820694518611984)) (node (node (lf 6509830169) (lf 801715504221143048) (lf 6509830169) (lf 6509830169)) (lf 778327) (lf 3522875) (lf 786460)) (node (node (lf 1974465) (lf 7248216084) (lf 1974465) (lf 1974465)) (lf 1925227) (lf 3424633) (lf 9150449850652492824628))) (node (node (node (lf 13490069641) (lf 14965735444) (lf 13490069641) (lf 13490069641)) (node (lf 9224227824150619963546) (lf 4966613048) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 140754200477940) (lf 109964250497078)) (node (node (lf 12282159251) (lf 14966161464) (lf 12282159251) (lf 12282159251)) (lf 12175328519691862294538) (lf 3408145) (lf 10201284632)) (node (node (lf 1315106070263537698) (lf 1098953083654275080) (lf 1315106070263537698) (lf 1315106070263537698)) (lf 1925351) (lf 3260743) (lf 100067638165556)) (node (node (lf 8929061901273685835922) (lf 747687702660694052) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 16040943823) (lf 878285499884830736) (lf 9150548933142830039098)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14965792788) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 64325524299797) (lf 846766894463025188) (lf 64325524299797) (lf 64325524299797)) (lf 16846332147) (lf 963877532842246168)) (node (node (lf 3154255887) (lf 891817740586237988) (lf 3154255887) (lf 3154255887)) (node (lf 1581247) (lf 1099005860212703300) (lf 1581247) (lf 1581247)) (lf 115457138689183988937637950) (lf 1117010368419266646)) (node (node (lf 1269787) (lf 1099000917913403462) (lf 1269787) (lf 1269787)) (lf 12470512451469747699730) (lf 3195173) (lf 7600923333064909127704)) (node (node (lf 1368201) (lf 90163711868948) (lf 1368201) (lf 1368201)) (lf 16443547813) (lf 3375457) (lf 131953878499386))) (node (node (node (lf 4630618117) (lf 105012487815176) (lf 4630618117) (lf 4630618117)) (node (lf 100617327796375) (lf 846767993437749286) (lf 100617327796375) (lf 100617327796375)) (lf 8121147507) (lf 11678277678)) (node (node (lf 1224996691971784712) (lf 945860936248999974) (lf 1224996691971784712) (lf 1224996691971784712)) (lf 1630403) (lf 8658034801) (lf 684626314640162832)) (node (node (lf 1269903) (lf 74770548949000) (lf 1269903) (lf 1269903)) (lf 8120967255) (lf 3506479) (lf 83569326899224)) (node (node (lf 1053944579064422562) (lf 97860293378068) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1908841) (lf 3375473) (lf 14362312790))) (node (node (node (lf 11208351879) (lf 122608834625548) (lf 11208351879) (lf 11208351879)) (node (lf 11511308765289750364184) (lf 891810587452407858) (lf 11511308765289750364184) (lf 11511308765289750364184)) (lf 2039929) (lf 1597536)) (node (node (lf 10182728842672787832836) (lf 1099000916571226162) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 7896134315035445444742) (lf 3350935) (lf 864774695634042904)) (node (node (lf 12953329817) (lf 846751500763332616) (lf 12953329817) (lf 12953329817)) (lf 1585337444088922144) (lf 3473729) (lf 105559559241756)) (node (node (lf 32439284441139) (lf 1044938474622779412) (lf 32439284441139) (lf 32439284441139)) (lf 16040943787) (lf 3219847) (lf 963869282746941492))) (node (node (node (lf 2885787659) (lf 122608834625556) (lf 2885787659) (lf 2885787659)) (node (lf 68723570860085) (lf 134148203774008) (lf 68723570860085) (lf 68723570860085)) (lf 2056315) (lf 1116999922857476160)) (node (node (lf 7896026202252887867526) (lf 945860937725395004) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12322920488879339945998) (lf 3178773) (lf 10201563160)) (node (node (lf 12148056197) (lf 108856348934156) (lf 12148056197) (lf 12148056197)) (lf 1990891) (lf 3195211) (lf 117659824472116)) (node (node (lf 31339638579221) (lf 765702100364902436) (lf 31339638579221) (lf 31339638579221)) (lf 16040714415) (lf 109964250185744) (lf 1116998268757999680)))) (node (node (node (node (lf 1597573) (lf 105012487421960) (lf 1597573) (lf 1597573)) (node (lf 134702322573477) (lf 9002857874867945439268) (lf 134702322573477) (lf 134702322573477)) (lf 16846315699) (lf 1080971123154092056)) (node (node (lf 5301723143) (lf 1044957720103157796) (lf 5301723143) (lf 5301723143)) (lf 1581121) (lf 2105567) (lf 136352529055834)) (node (node (lf 33537051025429) (lf 1098993770618060882) (lf 33537051025429) (lf 33537051025429)) (lf 2007251) (lf 3326245) (lf 963880281621315608)) (node (node (lf 1908901) (lf 945846087204503572) (lf 1908901) (lf 1908901)) (lf 7047274567) (lf 3514795) (lf 131954281152576))) (node (node (node (lf 11074084997) (lf 1044940126038065160) (lf 11074084997) (lf 11074084997)) (node (lf 1107989974220161174) (lf 1098969576328691750) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 7986798647) (lf 13087703092)) (node (node (lf 1812111379) (lf 122606687453222) (lf 1812111379) (lf 1812111379)) (lf 1459221259480481796) (lf 8657969217) (lf 117657408552976)) (node (node (lf 8191210140627507527822) (lf 738665109437841416) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 189124053827670) (lf 3359031) (lf 9150666008041444212760)) (node (node (lf 11142328850567594852366) (lf 1044932977064558612) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1621357445551800420) (lf 3506545) (lf 1015904))) (node (node (node (lf 1122313) (lf 12818677772) (lf 1122313) (lf 1122313)) (node (lf 94905178124558541550665754) (lf 1098976173398786098) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8121131065) (lf 1335420)) (node (node (lf 1677910035) (lf 12818350136) (lf 1677910035) (lf 1677910035)) (lf 15638012103) (lf 3260681) (lf 95667712540696)) (node (node (lf 352291) (lf 1044909887320424456) (lf 352291) (lf 352291)) (lf 942183) (lf 3178821) (lf 100067235512366)) (node (node (lf 92487031319405306755432466) (lf 127550328700948) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 68727060930661) (lf 3539325) (lf 9150449851752004452406))) (node (node (node (lf 5033517067) (lf 127558314950676) (lf 5033517067) (lf 5033517067)) (node (lf 68723839311901) (lf 891816085010546748) (lf 68723839311901) (lf 68723839311901)) (lf 8255332411) (lf 13423370336)) (node (node (lf 18143619751945) (lf 12818399300) (lf 18143619751945) (lf 18143619751945)) (lf 1695945) (lf 3326229) (lf 900818891721572376)) (node (node (lf 30239724199943) (lf 945846087204503564) (lf 30239724199943) (lf 30239724199943)) (lf 8929278100447367282850) (lf 3490127) (lf 136351522422836)) (node (node (lf 64325524299827) (lf 6936777502612443775012) (lf 64325524299827) (lf 64325524299827)) (lf 70926084186217) (lf 1116999919636250640) (lf 136352864600160)))) (node (node (node (node (lf 1597587) (lf 860278797419986952) (lf 1597587) (lf 1597587)) (node (lf 134153036538020) (lf 90167201792036) (lf 134153036538020) (lf 134153036538020)) (lf 13724918087124272316468) (lf 107214463729692)) (node (node (lf 11745222791) (lf 860285396503117862) (lf 11745222791) (lf 11745222791)) (lf 12953559201) (lf 2023663) (lf 13087244384)) (node (node (lf 10478020867438799962124) (lf 1099005867393450088) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 7986667603) (lf 3326247) (lf 109961364340760)) (node (node (lf 1400875) (lf 91263223513108) (lf 1400875) (lf 1400875)) (lf 6912794663) (lf 3309923) (lf 1638496))) (node (node (node (lf 1543577607) (lf 12817956876) (lf 1543577607) (lf 1543577607)) (node (lf 66524279136309) (lf 846774590507515954) (lf 66524279136309) (lf 66524279136309)) (lf 16712130791) (lf 12482797626)) (node (node (lf 5570453523) (lf 105014769516586) (lf 5570453523) (lf 5570453523)) (lf 56630687948871) (lf 3162371) (lf 7084369458605781860368)) (node (node (lf 4362346525) (lf 738665112927502344) (lf 4362346525) (lf 4362346525)) (lf 12765696389844702937114) (lf 3277113) (lf 12482723868)) (node (node (lf 1581231) (lf 108856349229076) (lf 1581231) (lf 1581231)) (lf 16712016101) (lf 3277173) (lf 7084369478396991160372))) (node (node (node (lf 10268778631) (lf 105015306240020) (lf 10268778631) (lf 10268778631)) (node (lf 138001394393267) (lf 1044938474622779448) (lf 138001394393267) (lf 138001394393267)) (lf 136905775554793) (lf 107214061436974)) (node (node (lf 3691175955) (lf 115461539381304) (lf 3691175955) (lf 3691175955)) (lf 127556839325832) (lf 3244301) (lf 105563317338136)) (node (node (lf 1400995) (lf 8560136001704948105224) (lf 1400995) (lf 1400995)) (lf 1925349) (lf 3293509) (lf 117659421818926)) (node (node (lf 6863008549520194945170) (lf 115454224449556) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 7584211023) (lf 3506559) (lf 1080963973644025910))) (node (node (node (lf 15944059559941) (lf 860278799299035172) (lf 15944059559941) (lf 15944059559941)) (node (lf 12886450362) (lf 945859281344348220) (lf 12886450362) (lf 12886450362)) (lf 68727732084845) (lf 963883583041880142)) (node (node (lf 3825410069) (lf 127556167467076) (lf 3825410069) (lf 3825410069)) (lf 1646737) (lf 3490077) (lf 7084369463003828371480)) (node (node (lf 12282355879) (lf 108856349229068) (lf 12282355879) (lf 12282355879)) (lf 7047258149) (lf 3277139) (lf 13423263798)) (node (node (lf 33538930286629) (lf 9002812838871671652388) (lf 33538930286629) (lf 33538930286629)) (lf 1990771) (lf 10939990040) (lf 117654187360342))))) (node (node (node (node (node (lf 90119) (lf 136347495694426) (lf 90119) (lf 90119)) (node (lf 64325255864341) (lf 1044925280483213348) (lf 64325255864341) (lf 64325255864341)) (lf 8255332435) (lf 109964250251288)) (node (node (lf 1171471) (lf 122606552809508) (lf 1171471) (lf 1171471)) (node (lf 516155) (lf 108856617779268) (lf 516155) (lf 516155)) (lf 1007679) (lf 113262784905294)) (node (node (lf 10268885128) (lf 1004418178912763974) (lf 10268885128) (lf 10268885128)) (lf 50033618214931) (lf 3490079) (lf 9150404799263056248856)) (node (node (lf 1368229) (lf 115454224400396) (lf 1368229) (lf 1368229)) (lf 7852564517) (lf 3391835) (lf 12214829110))) (node (node (node (lf 4630585349) (lf 105012487716872) (lf 4630585349) (lf 4630585349)) (node (lf 65424767508503) (lf 9003056033251550101540) (lf 65424767508503) (lf 65424767508503)) (lf 16443547829) (lf 131954482479132)) (node (node (lf 9346855575561) (lf 122606687125542) (lf 9346855575561) (lf 9346855575561)) (lf 581699) (lf 8658067569) (lf 83572547584016)) (node (node (lf 1564833) (lf 74771354189832) (lf 1564833) (lf 1564833)) (lf 1108007568553951382) (lf 3359023) (lf 963853889584152600)) (node (node (lf 102816082649227) (lf 93463052107796) (lf 102816082649227) (lf 102816082649227)) (lf 16577781927) (lf 3178861) (lf 14362083414))) (node (node (node (lf 4764917767) (lf 14965735436) (lf 4764917767) (lf 4764917767)) (node (lf 66524816023605) (lf 1098976173398360114) (lf 66524816023605) (lf 66524816023605)) (lf 16577781975) (lf 14362894422)) (node (node (lf 15944596496389) (lf 1004411580500721714) (lf 15944596496389) (lf 15944596496389)) (lf 12027736550504384708614) (lf 3285391) (lf 9150548910053085855760)) (node (node (lf 4362346513) (lf 801715505026449416) (lf 4362346513) (lf 4362346513)) (lf 778319) (lf 3350935) (lf 16107044892)) (node (node (lf 1974417) (lf 134148203675668) (lf 1974417) (lf 1974417)) (lf 7315742795) (lf 3449251) (lf 963880283500363828))) (node (node (node (lf 13490135177) (lf 105015977410580) (lf 13490135177) (lf 13490135177)) (node (lf 1548349) (lf 115454224400440) (lf 1548349) (lf 1548349)) (lf 136905708437736) (lf 107214598307894)) (node (node (lf 14429642899) (lf 134153237332024) (lf 14429642899) (lf 14429642899)) (lf 1695823) (lf 3457297) (lf 10201333784)) (node (node (lf 1315106069256880132) (lf 90162369560588) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 1990887) (lf 3293511) (lf 102266661453876)) (node (node (lf 1482805) (lf 7305658340891777351716) (lf 1482805) (lf 1482805)) (lf 16040943791) (lf 107212047613968) (lf 927847082797678656)))) (node (node (node (node (lf 1106053) (lf 122606687084582) (lf 1106053) (lf 1106053)) (node (lf 64324987297813) (lf 7305757420083579682852) (lf 64324987297813) (lf 64324987297813)) (lf 16443662547) (lf 107212584992792)) (node (node (lf 5301739535) (lf 1004411579561197604) (lf 5301739535) (lf 5301739535)) (node (lf 1564859) (lf 134148204101700) (lf 1564859) (lf 1564859)) (lf 2105595) (lf 117660831416406)) (node (node (lf 3959660571) (lf 127558314950730) (lf 3959660571) (lf 3959660571)) (lf 12470512453668770955282) (lf 3227941) (lf 864774697781821464)) (node (node (lf 1908903) (lf 846766893925957652) (lf 1908903) (lf 1908903)) (lf 134155989721252) (lf 3408225) (lf 12483264570))) (node (node (node (lf 2483200005) (lf 122604673859592) (lf 2483200005) (lf 2483200005)) (node (lf 135801968418983) (lf 91264028966950) (lf 135801968418983) (lf 135801968418983)) (lf 8121147479) (lf 12080021539)) (node (node (lf 1187977) (lf 1004418176765280294) (lf 1187977) (lf 1187977)) (lf 1728707) (lf 8658034785) (lf 9150269686876188377104)) (node (node (lf 1237135) (lf 846751500763037704) (lf 1237135) (lf 1237135)) (lf 6510272537) (lf 3162419) (lf 1116976278525394968)) (node (node (lf 1433647) (lf 97861098684436) (lf 1433647) (lf 1433647)) (lf 66528037642343) (lf 3441009) (lf 786522))) (node (node (node (lf 11208417415) (lf 115461539381260) (lf 11208417415) (lf 11208417415)) (node (lf 11511308769138242387992) (lf 945853783786160178) (lf 11511308769138242387992) (lf 11511308769138242387992)) (lf 8121147497) (lf 16107462768)) (node (node (lf 10182836929063844724740) (lf 105015977410616) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 8486430125394151096454) (lf 3178761) (lf 963853888912588824)) (node (node (lf 1335331) (lf 74771354550280) (lf 1335331) (lf 1335331)) (lf 843877) (lf 3506497) (lf 117654187327516)) (node (node (lf 32439284424723) (lf 1098981670956531732) (lf 32439284424723) (lf 32439284424723)) (lf 16846250155) (lf 3375485) (lf 7600923349557583544374))) (node (node (node (lf 5033271307) (lf 14965882900) (lf 5033271307) (lf 5033271307)) (node (lf 68723570860061) (lf 108856617779256) (lf 68723570860061) (lf 68723570860061)) (lf 8389615707) (lf 113263121031246)) (node (node (lf 1253401) (lf 1044940129527726140) (lf 1253401) (lf 1253401)) (lf 12322920488879339913230) (lf 3195157) (lf 7600842268271616311320)) (node (node (lf 15369412773) (lf 115454224007180) (lf 15369412773) (lf 15369412773)) (lf 1925315) (lf 3342667) (lf 12080332852)) (node (node (lf 64325255864371) (lf 7305676355290286866468) (lf 64325255864371) (lf 64325255864371)) (lf 8855513644349823500462) (lf 927848735286345744) (lf 9150666030031676768320)))) (node (node (node (node (lf 1204359) (lf 122604673466376) (lf 1204359) (lf 1204359)) (node (lf 134702859460773) (lf 891802890871013412) (lf 134702859460773) (lf 134702859460773)) (lf 16309182643) (lf 1116999920173121560)) (node (node (lf 5301985295) (lf 105014367191076) (lf 5301985295) (lf 5301985295)) (lf 96718788228421268288241696) (lf 2105535) (lf 131954482479200)) (node (node (lf 18143888187405) (lf 1099000918718709842) (lf 18143888187405) (lf 18143888187405)) (lf 1999058) (lf 3162407) (lf 109961364062232)) (node (node (lf 15637717129) (lf 1044925280483049492) (lf 15637717129) (lf 15637717129)) (lf 7047274535) (lf 3539297) (lf 136352327729216))) (node (node (node (lf 11006967941) (lf 1044957718224109576) (lf 11006967941) (lf 11006967941)) (node (lf 1107989974220062870) (lf 93463052222506) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 7986667575) (lf 12215148598)) (node (node (lf 3422724115) (lf 1098983323579875366) (lf 3422724115) (lf 3422724115)) (lf 1459221259480481796) (lf 8657838145) (lf 9664462864)) (node (node (lf 1318945) (lf 6936714436824497684488) (lf 1318945) (lf 1318945)) (lf 189124053745688) (lf 3424567) (lf 1080947481775046680)) (node (node (lf 11142328850567594819598) (lf 1098976173398310932) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1621361843598311524) (lf 3539313) (lf 136355548954736))) (node (node (node (lf 9739988966106397196292) (lf 122606552645652) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 94905178124558541550600218) (lf 103358656905272) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 8658034793) (lf 109964250431534)) (node (node (lf 1677910023) (lf 14965833784) (lf 1677910023) (lf 1677910023)) (lf 13490512009) (lf 3293449) (lf 98966247473176)) (node (node (lf 417827) (lf 74774038904840) (lf 417827) (lf 417827)) (lf 942187) (lf 3195205) (lf 102266258800686)) (node (node (lf 102816619602099) (lf 7248314388) (lf 102816619602099) (lf 102816619602099)) (lf 1639371844329750628) (lf 3359103) (lf 9150512902146787754038))) (node (node (node (lf 11476787339) (lf 14966161428) (lf 11476787339) (lf 11476787339)) (node (lf 68723570810909) (lf 945859281344299068) (lf 68723570810909) (lf 68723570810909)) (lf 16846315707) (lf 131954818703472)) (node (node (lf 31338296188949) (lf 14965882948) (lf 31338296188949) (lf 31338296188949)) (lf 1974479) (lf 3375389) (lf 7896017195049270280216)) (node (node (lf 56628540137479) (lf 97861098684428) (lf 56628540137479) (lf 56628540137479)) (lf 7315726437) (lf 3539279) (lf 12080611380)) (node (node (lf 29140480991253) (lf 801730898189238308) (lf 29140480991253) (lf 29140480991253)) (lf 1657395039200723052) (lf 107212048400400) (lf 963883576398102606)))) (node (node (node (node (lf 7158066364012550996100) (lf 1004393985495842824) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1499191) (lf 1098968476817063972) (lf 1499191) (lf 1499191)) (lf 13724936101522781798452) (lf 13423370268)) (node (node (lf 13892706439) (lf 1004400584578973734) (lf 13892706439) (lf 13892706439)) (lf 17248559293) (lf 2023647) (lf 1117024662070427760)) (node (node (lf 86441664369572614215221262) (lf 74768132964360) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 5839151127) (lf 3162411) (lf 7896134288639582126104)) (node (node (lf 58827831894059) (lf 846767993437601812) (lf 58827831894059) (lf 58827831894059)) (lf 16040927463) (lf 3342691) (lf 16107765872))) (node (node (node (lf 2617319431) (lf 14965440524) (lf 2617319431) (lf 2617319431)) (node (lf 35737953558553) (lf 97861098733618) (lf 35737953558553) (lf 35737953558553)) (lf 16712130775) (lf 12886237248)) (node (node (lf 12013723795) (lf 122607492333618) (lf 12013723795) (lf 12013723795)) (lf 47834057990151) (lf 3187075) (lf 9150404794865009737744)) (node (node (lf 6509830173) (lf 747672308692598792) (lf 6509830173) (lf 6509830173)) (lf 1826911) (lf 3359035) (lf 12885426204)) (node (node (lf 1433745) (lf 4966514708) (lf 1433745) (lf 1433745)) (lf 136905372803273) (lf 3309941) (lf 900819993112264756))) (node (node (node (lf 13490004103) (lf 122607492284436) (lf 13490004103) (lf 13490004103)) (node (lf 103916399583387) (lf 103361341259832) (lf 103916399583387) (lf 103916399583387)) (lf 141303956283625) (lf 1116999921649516590)) (node (node (lf 5838921751) (lf 122609640030264) (lf 5838921751) (lf 5838921751)) (lf 58829979639883) (lf 3293453) (lf 13423018008)) (node (node (lf 1466531) (lf 846751503984590856) (lf 1466531) (lf 1466531)) (lf 1990885) (lf 3342661) (lf 11677728814)) (node (node (lf 8929061901273753084066) (lf 1099005860212703252) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 7584210991) (lf 3539327) (lf 1116992771199860790))) (node (node (node (lf 1206973497100812292) (lf 1004393987374891044) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12685099188) (lf 8560235109484052758588) (lf 12685099188) (lf 12685099188)) (lf 68727329366077) (lf 113262784626766)) (node (node (lf 3825410057) (lf 127558314950724) (lf 3825410057) (lf 3825410057)) (lf 1974417) (lf 3522845) (lf 7600878297068635340824)) (node (node (lf 15503581351) (lf 115454224302092) (lf 15503581351) (lf 15503581351)) (lf 7852630117) (lf 3211609) (lf 117659958689846)) (node (node (lf 33538930286613) (lf 846766893926121508) (lf 33538930286613) (lf 33538930286613)) (lf 7852679251) (lf 10201096216) (lf 1117010363385856086))))) (node (node (node (node (node (lf 155655) (lf 1117024657037197408) (lf 155655) (lf 155655)) (node (lf 33538661720085) (lf 90167201693732) (lf 33538661720085) (lf 33538661720085)) (lf 7718199347) (lf 927848735823216664)) (node (node (lf 1140973579) (lf 105014366863396) (lf 1140973579) (lf 1140973579)) (node (lf 516151) (lf 1044950569250865220) (lf 516151) (lf 516151)) (lf 974959) (lf 117660831137878)) (node (node (lf 87971199107208) (lf 1044957722384859206) (lf 87971199107208) (lf 87971199107208)) (lf 63227757748243) (lf 3522847) (lf 7896044216647034552344)) (node (node (lf 11208532105) (lf 747687700647411732) (lf 11208532105) (lf 11208532105)) (lf 6778560549) (lf 3490139) (lf 105565599039546))) (node (node (node (lf 1409392645) (lf 122604673761288) (lf 1409392645) (lf 1409392645)) (node (lf 65424633258023) (lf 1098968476817391652) (lf 65424633258023) (lf 65424633258023)) (lf 1117027414004498612) (lf 136352529055772)) (node (node (lf 18143082815497) (lf 1004411579695415334) (lf 18143082815497) (lf 18143082815497)) (lf 614467) (lf 8658067553) (lf 6715299469142098378768)) (node (node (lf 1826977) (lf 738665108095533064) (lf 1826977) (lf 1826977)) (lf 1108007568553853078) (lf 3440943) (lf 9150548914451132366872)) (node (node (lf 129204361715851) (lf 891806189405683732) (lf 129204361715851) (lf 129204361715851)) (lf 15503777959) (lf 3244397) (lf 131955757547606))) (node (node (node (lf 4765048839) (lf 105015977410572) (lf 4765048839) (lf 4765048839)) (node (lf 66524279119897) (lf 8560136024794692288562) (lf 66524279119897) (lf 66524279119897)) (lf 16577781943) (lf 1335386)) (node (node (lf 29139004497941) (lf 1044940128856637490) (lf 29139004497941) (lf 29139004497941)) (lf 118211393167559) (lf 3293443) (lf 1116971880478933008)) (node (node (lf 6509830161) (lf 7748434226463977652232) (lf 6509830161) (lf 6509830161)) (lf 1827031) (lf 3375425) (lf 16643981340)) (node (node (lf 131954281660560) (lf 103358656905236) (lf 131954281660560) (lf 131954281660560)) (lf 7315742763) (lf 3539321) (lf 109963243159604))) (node (node (node (lf 7379382255801213173892) (lf 12818350100) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 35738222026781) (lf 127550328700984) (lf 35738222026781) (lf 35738222026781)) (lf 140754200477928) (lf 1080971125167358006)) (node (node (lf 12282159239) (lf 134155384815672) (lf 12282159239) (lf 12282159239)) (lf 61028197556295) (lf 3490065) (lf 131951596797976)) (node (node (lf 10773348927598900822020) (lf 3758260236) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 1892547) (lf 3342663) (lf 105565196386356)) (node (node (lf 33538930286643) (lf 7748380198661611896868) (lf 33538930286643) (lf 33538930286643)) (lf 16040911055) (lf 10939924496) (lf 9150512907644345892928)))) (node (node (node (node (lf 1138821) (lf 12818571332) (lf 1138821) (lf 1138821)) (node (lf 103915996995749) (lf 8560136017098110894116) (lf 103915996995749) (lf 103915996995749)) (lf 16443662515) (lf 107212585041944)) (node (node (lf 5301723147) (lf 1004418176631062564) (lf 5301723147) (lf 5301723147)) (node (lf 1564855) (lf 1099005860212736104) (lf 1564855) (lf 1564855)) (lf 2105591) (lf 13087015002)) (node (node (lf 6107144219) (lf 1044950575089516626) (lf 6107144219) (lf 6107144219)) (lf 16309215443) (lf 3260709) (lf 8855301930079440338968)) (node (node (lf 15637733513) (lf 90164517175316) (lf 15637733513) (lf 15637733513)) (lf 1892455) (lf 3473761) (lf 13423345728))) (node (node (node (lf 4630683653) (lf 1004411577682149384) (lf 4630683653) (lf 4630683653)) (node (lf 855784546461073558) (lf 8560136018197622521894) (lf 855784546461073558) (lf 855784546461073558)) (lf 8121147447) (lf 12080930868)) (node (node (lf 1204243) (lf 1044940128051331110) (lf 1204243) (lf 1204243)) (lf 178127595151426) (lf 8658034753) (lf 98965710602256)) (node (node (lf 1564823) (lf 74771354255368) (lf 1564823) (lf 1564823)) (lf 8120885273) (lf 3277107) (lf 1116976278525444120)) (node (node (lf 25841409253391) (lf 891810587452260372) (lf 25841409253391) (lf 25841409253391)) (lf 13282196226605860044900) (lf 3457393) (lf 16107044960))) (node (node (node (lf 13355901063) (lf 127556167467020) (lf 13355901063) (lf 13355901063)) (node (lf 1531963) (lf 1098976173398458418) (lf 1531963) (lf 1531963)) (lf 8121131113) (lf 16643981347)) (node (node (lf 10182836931262867980292) (lf 122608163455032) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 8486466154191170060422) (lf 3211529) (lf 83569326391320)) (node (node (lf 303139) (lf 891787497708126216) (lf 303139) (lf 303139)) (lf 942181) (lf 3522881) (lf 1117010363385823260)) (node (node (lf 63225878437907) (lf 108856349327380) (lf 63225878437907) (lf 63225878437907)) (lf 137454927306922) (lf 3391869) (lf 864791190456238134))) (node (node (node (lf 2885804043) (lf 122609640030228) (lf 2885804043) (lf 2885804043)) (node (lf 35738221977629) (lf 115454224449592) (lf 35738221977629) (lf 35738221977629)) (lf 8389615675) (lf 117661167542358)) (node (node (lf 13745439023113) (lf 108864469516356) (lf 13745439023113) (lf 13745439023113)) (lf 13893165199) (lf 3277077) (lf 6715425574329711493144)) (node (node (lf 1026919682161262724) (lf 90164517175308) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 1990851) (lf 3359055) (lf 12080382004)) (node (node (lf 33538661834789) (lf 7748398213060121411620) (lf 33538661834789) (lf 33538661834789)) (lf 1974385) (lf 107212048121872) (lf 963883583377424462)))) (node (node (node (node (lf 1204363) (lf 860277697908342792) (lf 1204363) (lf 1204363)) (node (lf 103366241173668) (lf 945846087204765732) (lf 103366241173668) (lf 103366241173668)) (lf 2007157) (lf 107212585271320)) (node (node (lf 11745222795) (lf 1098983323445657636) (lf 11745222795) (lf 11745222795)) (lf 11806492703664705601568) (lf 2056439) (lf 136347495694371)) (node (node (lf 33537050976269) (lf 127556167499880) (lf 33537050976269) (lf 33537050976269)) (lf 1761367) (lf 3227943) (lf 109961364111384)) (node (node (lf 1908873) (lf 90167201529876) (lf 1908873) (lf 1908873)) (lf 7986798663) (lf 3162467) (lf 12885917760))) (node (node (node (lf 1105927) (lf 1098983321566609416) (lf 1105927) (lf 1105927)) (node (lf 35737953558581) (lf 891806189405798442) (lf 35737953558581) (lf 35737953558581)) (lf 113038991888536552793096246) (lf 12214362166)) (node (node (lf 5570207763) (lf 1099000915765919782) (lf 5570207763) (lf 5570207763)) (lf 1459221259480481796) (lf 17249018097) (lf 131951059927056)) (node (node (lf 2214830105) (lf 738665110243147784) (lf 2214830105) (lf 2214830105)) (lf 50033349713947) (lf 3506487) (lf 12080021532)) (node (node (lf 11745452199) (lf 103358120001556) (lf 11745452199) (lf 11745452199)) (lf 1621361844068098148) (lf 3178869) (lf 16107143280))) (node (node (node (lf 1188959098322862084) (lf 105014500835348) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 103916399648939) (lf 891816085010481208) (lf 103916399648939) (lf 103916399648939)) (lf 8121032761) (lf 927848737299611694)) (node (node (lf 3691192343) (lf 122608834625592) (lf 3691192343) (lf 3691192343)) (lf 128106595147913) (lf 3326217) (lf 100065759117336)) (node (node (lf 1351843) (lf 1098953083654176776) (lf 1351843) (lf 1351843)) (lf 106994141370981130044981282) (lf 3227973) (lf 105564793733166)) (node (node (lf 100617462112403) (lf 134148203773972) (lf 100617462112403) (lf 100617462112403)) (lf 1639378441399517284) (lf 3383707) (lf 963870382258569270))) (node (node (node (lf 11476885643) (lf 134153237331988) (lf 11476885643) (lf 11476885643)) (node (lf 106115557187765) (lf 1044938474622844988) (lf 106115557187765) (lf 106115557187765)) (lf 16846250171) (lf 136352865214584)) (node (node (lf 31337759285257) (lf 115461539381316) (lf 31337759285257) (lf 31337759285257)) (lf 1695889) (lf 3391773) (lf 810731502253277208)) (node (node (lf 10847144907794593103878) (lf 1098976173398310924) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 7852597349) (lf 3162451) (lf 102266795671606)) (node (node (lf 64324987412517) (lf 7305712384087305895972) (lf 64324987412517) (lf 64324987412517)) (lf 1657395039200723048) (lf 107212584484888) (lf 9150548944137946316878)))) (node (node (node (node (lf 872488965) (lf 860285394489851912) (lf 872488965) (lf 872488965)) (node (lf 31339772796967) (lf 891802893421166628) (lf 31339772796967) (lf 31339772796967)) (lf 16712114419) (lf 113262784528412)) (node (node (lf 13892968591) (lf 105014500982822) (lf 13892968591) (lf 13892968591)) (lf 1153027620231151776) (lf 2023615) (lf 131954482577520)) (node (node (lf 1319067) (lf 738665108095467528) (lf 1319067) (lf 1319067)) (lf 5839052823) (lf 3195179) (lf 927825092565123096)) (node (node (lf 10994736881380318601250) (lf 91264028819476) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 16577798375) (lf 3211625) (lf 16644636792))) (node (node (node (lf 4764803079) (lf 105014366601228) (lf 4764803079) (lf 4764803079)) (node (lf 66524816023607) (lf 891810587452309554) (lf 66524816023607) (lf 66524816023607)) (lf 16712130743) (lf 13087801408)) (node (node (lf 12013756563) (lf 860290894866645042) (lf 12013756563) (lf 12013756563)) (lf 56630687883271) (lf 3195139) (lf 864770299735310352)) (node (node (lf 2214797329) (lf 765686707202113544) (lf 2214797329) (lf 2214797329)) (lf 794719) (lf 3391803) (lf 1638428)) (node (node (lf 1974447) (lf 115454224302100) (lf 1974447) (lf 1974447)) (lf 16712016073) (lf 3252619) (lf 9150404814656219037748))) (node (node (node (lf 13490004101) (lf 4228317204) (lf 13490004101) (lf 13490004101)) (node (lf 7010609527555859234970) (lf 1098981670956531768) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1153058410315284712) (lf 107214464319540)) (node (node (lf 12282175639) (lf 127556167467064) (lf 12282175639) (lf 12282175639)) (lf 50033081278475) (lf 3326221) (lf 113259898847256)) (node (node (lf 1351717) (lf 9002857859474782650376) (lf 1351717) (lf 1351717)) (lf 1876163) (lf 3162439) (lf 131953073193006)) (node (node (lf 8929043885775664726162) (lf 134148204101652) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 7449927727) (lf 1335363) (lf 9150666024534118629430))) (node (node (node (lf 1206980094371930122) (lf 860280998322323492) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 12886450356) (lf 945859283089244220) (lf 12886450356) (lf 12886450356)) (lf 14020102025499227619388) (lf 113262784675918)) (node (node (lf 87971199107208) (lf 12818677828) (lf 87971199107208) (lf 87971199107208)) (lf 131955221397648) (lf 3359007) (lf 7896026202248525037592)) (node (node (lf 12282290311) (lf 891816085010481164) (lf 12282290311) (lf 12282290311)) (lf 7315693637) (lf 3277145) (lf 12214599734)) (node (node (lf 64325524332597) (lf 90164517339172) (lf 64325524332597) (lf 64325524332597)) (lf 7852679219) (lf 878297595049787416) (lf 1117010363385905238))))))
set_option maxRecDepth 524288 in
private def p15546 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1f4c27c45dd8af615622edc46d0671176604684c68baf12042eac5a90b1917465708a490155173e14b854d0b220d2a2e5c4f30a09172608e85968b6b02a41fa84e90b6917061c18ada867711b419d45bf811a02aa2d8c5430b29166623f837d0901036e14680da844f0544113459385062b022c4c0250b310a56141829488f3053c23c42b785460ada159c2a305650cee1a0833a8b0f00b45504167829e059a0b0c14f02c10a66141829883670a240d9419f82a6067a0d1c153034506860a981a086970cfc1a542c1854a0b02162c2a5058905e60a8817882ef05440bb41b5851206d2170c2a705c1058e0a7816282d3053c0b441d382aa074a0f9c2ab03e5154601782b086170aa418542c3854a0b0a184c2a906110bae1a282ea89ff154427f454f8aa2153a2a1c5510a8513a62a884e8823b164c08e44fb8b2613ea2b9c5930ae515162c9858689cf164c27345138a8a144a26fc54509bd135e2a284d68017162400545818b12160226ec58909b916be2d885ae8ae316c42b845298b6214a22d4c5d10b9d16162e885848a7f174429f45078bae141a263c5d7098d160e2eb85828adf175c2b7453d8bae14f2299c5d70a6510de2d484368b7716a42dd457f8b5215fa29dc5a90a75136e2df84da8afb172c2be45398b9614e21abc5c906ad12ee2e484ba8aef17242bb448b8bb2122a2cdc5dd0915165e2ed848a8a0f175424544378b8210da1abc59706ad14162cd8356823b141408e45038a06047227fc5070239131e27f811c8017131c00544c38986002a25fc4bf001512ee25d800a89ef04f419f834b0b1a174427b810d0232173c237847f0b16175c29e81f904a70a141294255850a095219cc34106710bb61a282ec85c70a9c171430d85520c32570c147159d2b2620a8ac895470a8c5514ab387022aca55dc2a5157506e614881b885e30d2417841a982b606a20d5c15b035508c61478230846b0a3c11a4261851a098212fc28d04bd060e0ac818283b705740ed41df82ba077a188c2ad06210b3e15582ce86530d1c1944327868e0c9a192c347064908be147822e84670a3c11941e382ba078a0eec15d03b907860ae81e085a30aac16842cd85560b32164c2ab05910b2e15582ca86430d1c1904323868e0c8a14fc28b053d1fce15587f2953f0d1c54f4abd82ba2af2553c28f154d2b7e1c484268a03140408e4add805e2aba2e2c0b7056914d62e2853495b7106c56ccaaf15af13cc2de4ad5816a0ad2569c46b0b791fce02883a705a1026e04d80970039170e147843f01be08ca2d0c10d0231167609e8595023213f62a884fc89ab17142e142b5854600bc066843105690e96156831487470e941d184a083a305540e844cb8b420e662c484d4844f0e64201822706ae05e4265859c82df055c1c5821302dd1f0e1bc83b487d30fa41f283728f7f0c6419a47bb82a601ac0d146f18de21b7237cc1f305b51bc637887a906621fc2378c32f065a1fca2ccc3790569156e37d855b0b321eec12487be8b3308f412087c28ab71bec37c86ef047e1bc2292c497091a119a290c4a508fd145e01582b786fe0ada25ec37f078e0a8c0a9806b005612f2279c5890ab513c608f8129020d13961c5842688f302dc016820d15422a74066446b8b1213c2218c55d04c71514279410b86c60d9423c40db828e12c419f83dd0512022c127858b0b1e175c2d884ff0a4a175427285af15a206d405480ab07ea0fdc0cd8395007a01ac00f83c706ea068c29185210b1216fc26385990a2e002c1ab817901b610c408e848b021611ac1314ad187ba0a2404581b2852b12a414a4acf867e12c41a54acd87020f1c0a9806b1566068454b850895970aac1a4834705a12a3607e80f9137114b62e4852c821304241c283811519042650d837d14390416082812102112b26060831084530a1c1144ac788d21552159c02505652b162eb85249587174427b433b821e0cea560c33f02922b041a5854d0b23164c2c84ac182920a6255fc0df0296041a55ec4150182077a55ac357156a0f5a0b3c37b02cd2aee1cd804705892ae602b84cf8a1611a62e584ce88cb11a42478464956f169c28642af85460aba55ac5a50b92165a559c14f005205a2558c3c507a92abe15182b6955b052c0814aab8aae169e2df85a6954b11f420e451d954a1472264c55b09922aa62888164898b13142dd841c897b068c28e84bd0aa60ada553c44901d208ca552c5c90aa52a8e1c1802f056d2a861c2820d02d12a7e22480e90649138e23f80ab0b9e17442714a9d8a1e13be2d484ee9537116c22e84a0953314b42e485b68a370d241f582f08997132c28d45658b1215922b4c5c90ad1157e25e855e952f172428e459f81c204ca2bdc4c50af51306260859e8a5f131429745618982158254ac5690b92169228ac5c90a292a4e2df85209523055c0b74a498b1e1f4e2d884e48e0b039c071801c852f0a0c14b46fb8e0a1f4c123823b0df51f4e38287d304721c42382c245046e090c38241f3859e0bcc1684165829e0592026c1f3009a2a4450981e9149107ce0f981ff03ce07ec4fd4a9183da080c4f9404d809a07ce54881f3041227c2548ca0903de2912026c9fd147607dc52f404b80960134099491f81be0412158c2a30561247648f891d003e008c4b2491d923e249c014891c923f0084013802d123d) (q (ReplayFast.packedGroup 6 0x20da5c7c0f705692e36146828f081e084c0ee4897909a225c1bb838311f6064c4434897909a2e2c1bc8b8d112e064c48c4b8d851a0a3c20781dd042620fa5c5c1c9110e2d8c1098900909b07244268387070a2d8c0f288d310ce00b44898b3d0a222dfe2358b48909b2124018883b1716212441d8711109a00c45bf4b8b96960a3414781e50402077420788e497132abc55583d4970f103c10881dc922702bc4894b7f841a05a41fe80b70a121444287857708d616ec18580cd065e106a02ac03d01ee01525afc20d16c52a961fe8aa496170fe41e04ab7807a016248bc4510835019e008801500cd22d607f81710331222e55b83d490f70a4414581c681ff245c44588b506f603fc43d8b5f00a6059428485110a16157c1cc84f309822e1c4778b7f07262c2a5afc917111622d41bd8165122e222c45a837b0a2213cc5578b5f01fd2e0622b83b4922f03fc0c5888b004600c441548b581fe062c45a8b81122d2e1e4458023155d2e0645a888b1066008c1c08b810a2213cc55788fa9703222c1c0802302c9222e07f818b11162e0440b801f107d2e165c28025003e21225c2c82b00562042445c0ff030a222a5c1c3930765222e44588869703061407f4b7f905600fc4774b7d8a4613745b0488b916a03fc44581851121222e1bc80ff10f62abc2aa84c1030a222c441845716a12dee05b80cc922702dc146828f0e22078c207891296f301b44794b778abe154c5574b75804a15742aa84d70982016412087c296e714745574b71848209243bc4b6f96de0dec1bc888696df23ec1c3889096db00fc02c4b6b88a21dca5b4c02d01ee2ce25b3c03f01ee01625b1c28d051e24045b188c096cb08444744b5f831620aa585c2c500b20cbc1da4a9d878e0d5a45ac18d01fd227e1bb81f9113d1b1e2bd856282cf0dec58581668d8b1b14356832d0d8d22be1a2809502391a9e353823f0d5122ae02c84690a160592451c0f900b1227e1ff87d09137002c288487b851e0a4442bc3a700a2060a420c02d040203dc54e40ff81fe215a40dc0fd00b11ef6036851109ba020239dc37b16bd01ce03983c905c503fe07f887b005a1cec3de81e51036144423580cd01f6227a40dc0ff10f61ef40f28b3c8fa3113c20d4067815a019a3c3c26d0f0d1cee05b80b51156226c388c28d051e14c6060841503c504be3f682410fa104961fc81c681ff227c3de812f092a049424f828b0e76085442b88b50a62064c457846108a2064440d80ff01ee1c42298c531032622ba298c8410f7a1cec42b8027042a22d4107889b113e07941bb85308e772104146828b1146215c08b873b0e7a09a43a44ad38f2a08f43c1453187fe02d456981d10a6214b423585b7019a092420d4ad3847e08f40668ad308351ef642b8b5d11462d943de887b025e04940c8881b01fe227c07b86d496cb0a34147820b03e222d444d8b63881e07725b0c06b01012d0e1e387ba8f7b2d0c44d87bd03ea215a5afc03101aa059a5aec28d051609e254ec0cd153a059a5adc39316a700fc16247bd96a61ef25acc02d16af03345aaca9d02d12d4e097812502052d461c987c2969f0e1c5a6c031169703540b447c180622cca167c3a1059d02ee20380bb06151ef644f828f0516156c3e083bf0f792d2607d80cc8f830a3c145889f0ab6125424f84668f7b0a3c14587bd0de608f43e04b478b76106a5a1c28d051e0a2c0ee81db081e02bc42b88b5041a00b41c281690a22143c23585bb019a2d0c076844b0ab6227a5a2c169083616ec2874b43851a0a3c0ee83fb081e106c45a4b4187ba0fd259fc28508de141a14bc145052d132601884c9055d10462098410890311bc2404b3d805a0582175c09505d5175623684a7027a2c1c13a85d49677008c1c28203167301642678168966f00f40128059158e0ac259ac10d08de094a599c387155d2cc6217824108b12cbe198832b06421c4a596c3db0a0d0ca607483288baf11b42eb4b2b86560cb438c4b298a7e1522589cb13155d2bae0a48aea949329240544b27962202a2592c03d02f12c8e09e8b06963b2c7408c4b218ae2163a193c0e9064d17562ea847e8baf129c2eb4b1f8b160d2a560cac1015513e605584f902312c7627d8540963704441294b1980fa2c5e26f855c962b002c2914b13876a2bfe26085548a5f1514087846d023a0c7419c40df81be040a261c5850b19035657f8aae81a7035406981d10a5e130a580c10d16012b8e57183f4960309b45804b118fa6140a587c44109410bae1f082ea882310442504b0d87c206ca585c3b51613130428545b581160f742da4afb84e62bea1efc26d07bd2c1e253834a960b09cc2194b03811602a43e9858f15c12c0623782548b3f0d1c2cf4aff8a261572577cad1158a13822ccc09505d910ce09d85ce87bf11bc0868285094e04f419f858b0b1a14f456185a904aa094c08c811b090211fc2cc806b078e0ffc05a83d50b4a2a5c29683570342074421983df0a0d2b9e06f82328ba70f6c5734297852e2bbc05444fd89fa174a57ec0df0469175e2eb834a95f712a414b4af9874e0b3a57bc38115662bd655b83d695e704f41a54af1827612cc14b4aef89ce1532576c1490b9d2bae25a829695d312ec27580cc8b9f12d42e74ae7811a0baa572c5af07ed2b8e1a58adb8b2216ca560c56f09c12a861f081b489f3) (ReplayFast.packedGroup 6 0x15ec2b08559058a000455740418b1222b418c88a506f20eac454880d020e0cf4421807d004e01b455780b70aa615742aa830b0612157c26f84c1080211c419b82c50582011402082e71166020408a811d0b2e11541f983ae8e2b080446a45658aca14422eac02116cd16262c483791125162644982a311fa20742c485590b760eac41e8715118a175444f88728bab175444982a311fa20742c4855d09ae0eac41e88c9004203e415a81e50e360d944174715921a024c38a8213081e1c6e47e881d11260a8c2c4855509822434049810710a2139238ac87311fa20741d5883d0e2a224c1d5883d11922a922eac893075620f446485d510e61c6c552c2b5040a242a38dc8fd103a0eac41e871581ee242a2eac41711260a8c47e881d0b12157413183ab107a23240108131024e040416d80f90e2e1c5415a80cb0baa1c6a049c3470692024a486c3ab121a20f2449c3470692224a464c0b7016a232448284151189243647e881d121621061bd82011082001c5b448e191c2168a47ec8a7121923261a380af016e0c4448248a785aa23f215ec0b71691041e1d5838f072a0e4c083881d0e5620f41ca8393020e207446488a7154a061c15e4aa58402242a38cc3110629041e1ca8393020e231448588c9075607ac41e410780a623240f28393072a0e3c0988493068e049c24e83490756242c083846701fa2a9422b871910e6103c56587f305b52b2e098849d114e08d4565801503bd23161a3834911892a9646483ab040a20f254ec3ab1079246e23484ec922300b406648c9875620f41ca83931216115c24e83ab0926119c0988347024e0d2407d81030c2a232405b80b5120a2b24462c8c50fe62272464c393072a242c07d834d056a2322482c347069222b43f98904921b062c453482f959600dc02c481d868e0d2441787f31039242e1a3834911ae1fcc45042bd868e0d2415e49078abe2a9247ec34706922e3a2b3c4d70acd1f2e01e8b388def0d1c47e87cb0ded23f619583310de923862898912907b01f441e487582a60dd454e486d95fe1f0a405c3fd083513e609c84f88a0b0de4557442b850e10bc283440783222222170c35308350af61ca8393012721f43f9888c80fb21b4049886900560abc1bc8aaf0aa60a9c4708875078a0b8442e873110de00ac1578379155e154c2b4806d10ea0f14171833711c2157426f8877054e202c03e8407057a053c0a88855030a2162203c02b055e0de455785530ad221dc174855d09be157c036833d058a00fc022808102722c4405542e182aa0d5c20383ff10de0c4c43c409390d221b401582af06f22abc2aa84c10aa615a4279886b120e0d241a387f310b2054403682a711c2202c19e88fd0a0a0b8423883b5076612ac1ed85550982154c28a83b50856165c2b982ed012602540bb490790d20abc036837900562abc2a9856905c623f61e2887491c30d1c1a48395072621643f9886a860b113c22b88e6857b0c1415e84ba91930d1c1a483950726224e45287f311e121ce1a38349116e1fcc485485b87160854548485188961f0a41ac38b10690abe157887301f6238241ac03315211fde5b08b17056d0b0e023839b05851cb619887f68e57012456542af97420aba20cc0cd060713bc2ac82b08597216c2ae42af9126124c24e88fd0596246c395845f070610641958615055e15642dd830308360c541a38ac9119207e44394303868e0c0c1ff89111592232220cc8fd0596246c1c1849d0926117c1a3860f083207944398315056a2b245cf42cb91fa224c189887312220c6448385510aa624341a483470fe622c40a880b711fa00bc151885100da12ec01b803d05960b5441a408f811e024c25d472b8e56224c249849d08be1cb2064cb5501911cc61a38b908e5b0cac39644198e621bdc20c872e912723f41a38ba111c2124c24e84670e4e114c48d831310e6244401780b70aa2154c2ae857704c60c2c06683fb03ca08042728892974304c40938102961b02545864b9f816a23225cec13d15b72b6c1a54b9b8afa15525ccc131024e04025cbc4b307b605145cacae505312e4e2588ae115b72b6c1fb4ae595ca152a3e5c32f0f952e461568ac8971f01241654b8986fe2e2257cc05115f112de25b846697172bfc1d94b7f86f22e023e8c3770fa12d2e0238176955313745544ad987420b32552c0070589244e1bd8164921f113c1d748eb96120592472c06d00f9236e12781e2917f0e5401e817690ef01b4432c3c505c121861ca8b2490b7098c066432988920ca241fc029004624920f7c83f0e2221dc430885b169e07bc0fa886490b70e1c018885b117e081c5a548cd870e00c40b44877907e1c4407f88c110ce21dc44bc21f11a521de05a81f5005a21dc4808161016a142429681d1080e0c4c47b4877870a0ffc0b481d10a5a1422430c28d051609ea429c21f0495171e2a785c6909b12bc14c478d84e61e32423cac700b11c464268711107d20ee16983c08e230a34147871103b60774008835d15211c4642988970e22079410788771076234c43088db119a00bc56c8aa4907721dc1078853171a225c38888491076079447288eb016e00bc4238aa516fe16f2475c193121d239624a81e5093e0eac228846111ca0ff4475847d0f71239620d85bd09e62a8a43bc1e5171a225c4268b8b10ee23944898b8f0322))) (q (q (ReplayFast.packedGroup 6 0x18ec0cb828b0ef2146424a849f08c2084447482690f0918ee147828d0a6223dc154800b110e03fc388802916f202dc0a88291051605842848511097611ac0b9875711a608f448845198016221c07f8151051a0a3c148851910ce07bc0168b790eaa18ec0b9877703ca058428484bb016a02dc460853111ed1dde0058867110e0a343b281f516bd1466146828f0eed002e07f819311f60e5457488c111a6087c0c8882b007a05e428c8151051e21245c28b79175618dc0054bab95d223045d4c0b510cd2ba646980ff051a0a3c2988711171a23dc5bc890110ce0aa405b8027040a2ba40c8882a95d3054401e80f715d12e9e01381170101222e1c0888b08911aae11e86e680ff0a4c03f4141828205143554ba5878e0f5a0a9c15300d612ea48dc91b00b12e8e018802f13111086210841f06e52e7e0a5829e915f081445741118afe158a038ca9700e2068c08884ba876f115c1db4b75878a0b8a592c395007a154c5ba851516492d16147843f0941012e025818288170e145a24409881610242504aa1812a2a8221cc43b08720dca1dec3bd096d2e760ac81b8819300b40644b8f8ed21e3c13887a096d32c3417585730a552c8608082ae95e3053c01e889b91360582572c4b11739288e05b80b5149920260108aae80ab008402a47df870e288a12cc21304b11ea625587de83b3110c0ec430f88820c3a2ccc3e10b311e96012880888930e0445440e9889203a2297c3410a5d034e06b80d28df32c8437c46e18f521e943704ae389622b8a56dc78f0b261e6a267c4cf02c1279601e803f13c92a3e1bd8a8e94470dfc1bc8a2295730dec1c083871511251e05a80b7128d1f362588ada8dfb08fc37e478b80462ae40b445c1805e17023a5c38102d11b3e1bf81088d7b1b3c35e474595a61b6a380c4b315ca2bc2030c061020905ae0ab816b00391b2e12087cc80ff2b4c03f86e88d7b1b2c3a5466b8f161d1222ac4550d7a0924380408381061b72301c6030cd515ee087857a853312cc14c44c9870e1322301cb690492180a5c5c0f9136d1e2e133878a96ff1e6c19886dc96430aac16d46cf8d96050409d86ce9603030418a47dd88da043c19c45b1964616c458046bd88aa1f72335c66b0c29168e13185a28d7726dc51d81f513f91ab6590834a8d4f1ab4353824904821aea356c6c10d5a08f435e4b099612058a5b4c603047e1802335c66b047a19a25b3c40f03bd1f7e25684af0fd11c0e381823f0e1d04be3ef812e8d97052409e81430d950fb61ac83ec8e971c3409b874a96af19dc339832b0cdd0fb61ad83ec89cb0dfc02b4259881e1392050c00d001e02820edc0bf04b2076a03bc0770265198603281048c07180c120866096ab08e43bc4b4b8ae615321b5c36506d60fb259fc2430ee52c762a082528b9b2cfc237826d0b9a11fa1f3c84304da043458e43e387ce0f8a5a4c3bf08bd2ce63a282730f6d2cd613a873c83b305ec0ec8230965f1e3c11e877a96570ab4155832095a72dc45694b17877e119a325c6490c960dca589c41506290c3e187832089fb11b4087847f09fa046229fc53f0a0109165898249048a1b52589c6db048e1d9a588c2730e852c0e00b801501412bfe3d882410efd2bee248849b08c116762ce834a8fbf092411e87de897f11a425f438d884a0e3256cc243047a1d8a565c47b0a0d03a6074823495930e6c5a547a58f4a1ea247ec0bf11f90a5609d827305292a962c28548953b08345a744f7894e13da48bc25704f5243601e805691fb09640f048c9885e035c2e446e18dca0cac37047a586620cbc3d247a98dd21ec419687a885af0e6429140838f3e09243c7407f847e1b5a001c083000601fa02bc02500ad012616b804915b1015e02b85ad958e0aca26ac4d50b590b3602482cc918b2e2c55748b7819e002404048b3816a1032458c379162522be1bb891689ef09ac27b48ad828e2c0a454c02902c90c260168308914b00ac557489d86f22b72439c39516fd214e14488ae8b9f051c2e748518046244a41fc031107d210e1368b34905f04ec57d45178546145a2c3c14f0b0d010602088b0903b0de4159480d80d606861e381a090130e0c557432788920c9a1cec39d073e12823f8c1e910a51cbe1a58b2105d905de1ca81768c1710440f046098c12182c1b943e387c60dca2c9c4b50b251c6e04683db05d91c5e21184648e2b0f6c5c94485821e12122bdc13d023115e60a38b06890b04f408d4455847e08f4397440d87fe0742202c57706150ebe18c80ba82030eac080883c85830ce424284c6820301040c5831308aa049c09881010b120ae41d582db081a0de40178aaf0aaa13042a985770abe0d1c07c8831063202dc3f881430572041c19e849d165e03e419683af10622024160830b07b612c420084050a0e2c7a22ac127026204042c482b907560b6c2498347093a1c4c38b8467165510362c482b902620d1c09383ab153a103441682db020203e43898319062623e2206ca9d00820d1c22a88f9081a0c442bc8187111115e6057837b005a1c542bc8b5688ab2a74020818711121c5422a857981f6235222ac02d06f602dc5ab4337881e109a184c20102d101f612b827c80830d1c1d588a506f201041568ac9113a01f455785590b7620f444f8313116d01f6017883c808322941bc8589020e22b418c80410af2) (ReplayFast.packedGroup 6 0x46418c8991139e0e1c5a681fb1375046608b82ad13a2264c5a781fb137d036615582ad065201b406c802b0562154c2b4857705c62dd41aa8a7f06320c3405b89c881b30aac1568a75063229ca022c3bd00360344022811901b1046e15582ad12fe0c644c040d98c7e0364196811b16ae0bcc341411b84d2181c179860481b319ec179866e808b043c1a080d100360dbc1af836d06ce036409e81190ea618fc08d868b0d1a1964134846d094e2c1c14483e1012a18242c585950e5e160c263850703520ce40228397080210dc2b182c482370cb408d82a105f22d5a150c26905f2181208dc32d027a043c16082a1011a0c6c13486170bfe129c1f0811b0e5d0c6e09e810f0cba1a743aa86a105120f84236831b063a0942160c2c105f62d5a160c26905f61812150c5f304d2178a09dc273096a04f41a5858d074a16a420b825682330464576411b85822c7a08cc27304de1a8432f84230435036608782a105561a6434485e10d3611b406c8283027609cc19483c909f61514297811902360ce41748027016e2834539808f0aa6203a1e4c54d105d0c6e1a0811d0a02165c2c2831a81b311b408783410ea618fc32d82690512025430780d9026e140428185850ae20ce418c8598877b0dbc1af836d06ce192a194c2ab055a29e418c8a7a81a3006c15582ad06522cac191863b0e6610a4247849b01a2048409682f10c060c0c11485370a66151c1de86150d261a0c3138137021e214c32e8753052a1a821dec01b05560ab4194863b0e662cac24783230242180c1de83310bee1ccc19882ab055a0c8c0968b2b09360bc4303860d0852034418182290a66151c29b813d021e214c18f85fe877b006c595842905560ab4194863b0e66123c19181210c06034418182290a66151c29b812d09360bc4307868f0cfe188c09b810f063e214c32d431f909a1d4a181c2ab055a1ccc31d83290c0219a4198866480370c0c0f2801b0c760dbc1af84270749095e23684a908fd006e18181e506de006c1af836d06ce0c7c1de81df04ae182406f814b04fd095e1b781e50036078412b824f055610c424f84fd0a3a18cc1e4897b040225aa319c2ab13b20804536451d946e08044d344fd8556298410089ce893f0aac50a89ed12e212f450f4431855a0c64218849f142e25cc4f784bd1441127e156820112da27444ed83c9135110c61568a6f140625f451c8a65079301b41e481a30a3a1f021dec3030c8a0aac156849f077a080451f831914810ef615582ad13f20c644fb431f86060e9420b831f065a0ef4218849f85560ab44d88319135d0ef61de8431818e188a1dec36f03ca006c1d2835f084e077c21f841704ca188c347869b0ce604dc27e83bd094a1a5218fc30304ca1a343438621018e04dc27e84a70d110b062c1834306320c7c160430386060e92184cb2910850c0e3198211055a127c2188319060627d44ba89ad147a00a451182bd09d613bc2bb850f06160d3c1844303893e2e8c1818b4f13110c0e5a789f106060af2218c2ab149627dc4d78a3f17460e1c56e84310579127e1568a4d13f226c424f8a40903710fc118480f870e2292301c29f0c051fc6592881c80270d7c0098a908fbf080c5a7478587ba0f6c341859d0cb916b62d68058891b125c24684628eef187c41786848ec7022c0a380a886370c6c19c4757828e29241a54711828e2b8a1a2c2ab055a0d0c1a286070e2219ea3aac7550d3212c434e4755895612b434a4753837618fa3a2c32d0bed0f7e59184f707bd1cce15582ad0e230384191463b887a2caa240c26d090116761f5859c8c6f02342e8c1470ba11676155809f05e1146e04f851a8a332874535820113ad028617780a0898704f42ce449f84022d3a248c49b0922119a24acab90fbe286c1ba8a18839712e40e5432581ca0c9223cc51700562c62089c379072a2312067ca05089e2822059c1130166033a208c86d103910365be8b4287830e545c043b181fa2db21aec03d10350c1e01f82a90abe12ec1838b5a85cb0e9c5538182859b0d941ae83c0851710fc57e4281821a09b408d426989722e7a128c13d159e130c19c41758a5a05441ff80b506ae12ec0ba840c83af0d1c58741d18822078a0e6c12f0e6506a614380d709fd01de0468ac10e3501d60d4807500ed072e21f84668363062c074416386f6058a0b9c3b907760dca07ac36906c20f0203fc07f0e8903261c3837b14cd02460ad8b9c8087075c117400b8016221c1478519008602445bc802910ce03244608b63041a18ec3b140c981fe0a3c0fa80c90ec605440e681cb02e618c444d40c9851e0a443a881cb0ea5024600581ee8087002c0f781e50016221c014816104d223045d485090a5a002c443802916f20a2c14784790ef218dc148875304d223040f2851901fe0544407828103a22bc425d834f06a611cc201882b008e024402188ef032e234c47d80f51176032443340f58a1215a41468291035623cc47f836310ee0b9416a82cc8193142c260850f0a7609440d880c90fe20ec407a84b30b9103262578b710b36032408a84fe88f309a4460889701fd09a6433828f051a14c447b82a90016221c388802916f2079407f828b016e2bc4415819716de234c1348ad3019211e408b8b65120109a6147828d0a6223dc154800b110e03fc388802903ca2de405b8af11056)) (q (ReplayFast.packedGroup 6 0x80443e401583ca04c424e8171046a0c741898111040207a441e886f10ba103c0ef801510d20bc41c3803110d62ddc1714111893a04c40b88235063a0c4c0f2888f10aa03ec0f58881081e077c00a832907120bc419b888d08960442194c855111200bc1578107063f115c458431d863a22641028854863b0804101887882230b8c08887be82df077c008816e863707e456a42c1804201642ea82c0861b239c186887885972a8c2a9852d016a0b2a186c0f710710b2e1ff88b307062a8c165855904822d1a183c307005e009440a430790d200844164303911e2dec42a42f1868e0d2417842fd81f600bc20c42f581f60ad2178c3a105a102ee18c82e30d8e02ea175c107121d0b8e18c8aba85930d1c1a483a105a60b22165caa3005e0b2a16fc0f901f6209a01dc03b00890b160168166858300f42c4425387320ac20dfc03d007e16220cec3fd07fe23e439888c282bb055c390832b0e39055e196872c81cb0b040728322829b0bd40e340a9841a26aa038c64105e6094c32485e700e201ce0a384b10d5901c612980a90bce190c324814701220f742e9871b00e62b8c048819d05ba0b7c153808b029a2b842e888ad0e2a162c00f803f06ea0e4c2c183d7156a16942388071060e0ce2039c5e704a602a432185d30c92024425883dd02ba14ac2d98ad116820fdc1ba8ba5152a01ca054c5e70c92051c12984b1012202a42da808b07ba0fd42d984e70156007c2d58ac50ae6013413285d701220b8c32140a98c8602a40a384b1164606fc2c740a98c86024404583dd028e0b1429581b515a20f441e984b1067e0bac2ba84e9015602a401e85df02ad0bae048808b07ba0b1429581b515a20f441e984b1067e174c38d82a7008e0bac0ab88ac85d70244172c08b0ba1055e2a0804d04ca0244144814d003e10345b0846f09b2165c038815684a7094c0e1864c84a71924026826504a50b8e1758599161a2a84039856d0ad6135c2b08b6d065a2aea162c5910af1027604e801c852b043c2ed8aa505290b0619083270882077a000c001000e0332158c021114505ce0c681b88027004c0b942ad80261082155c013087105ae009816a8533004c1f1426180260fa212fc0130e090076009801c84af004c1b9425580262a6c1e684208283014417240e382920502021c0e30085026e00981ad0122026a0aac2871191034e0aa80d284a72bb431e419d95a214ac0aec59115c105660fb83ff0815055e129819d04a901360ae8157009a085c317404d82b218f4329825f0c3220bc2a485a902ba055c026841704ae191a12fc63d04e61862113c02b16c1056611381590c69089e14c862f06e205740ab836102b6013421384b904d20a7c08f825f04c21aec11c85fa82b305740ac8231045e04862478121053d06760ce82268123192431581bd01210a660ae8157042d0986317865304d618e20dfc5af0fa6055c0ac83db0b7e0fdc02983ab0331024614c82610c560aac0df82ff0bce18ac04882ab0c8502461ed814909620244575854d0a96139c2b985af0b7e1c6c1fb805305720eac16d4091852602443154299855a18aa130c62b037e1932048c265012218f430c82670c7104ae0a28298812305740ad825f04c204ac24c8090855b06ec31e42ab813e0fac04842a1872a0dec1da425189662e5209dc1970e2d046629c850a81bb0efc38b40d9887e08d2068c0250b59011625f8058803709b42d04013877a0114009832b0c89004e02283bd00262d5c345832d0cc21852009c2a10026006a04acb9b056102161df84648037021417c8095077a0cb40428343062e006c0e48b570c0a170c33186790c3a19c414380dd094e043c09e82f505fa2bcc33682510bd5021615680d1077a025400d81c90556021416d82fb05e6014c08c814715c2163c2ca87d30a9e02ac046808b02761ddc3a9408589620cb41a1831716ae18142e186630cf218743388287086a2c8c09e846d0b1603640428506855b02541a1801b03921a54195832d0d3a184c33a85c30d3e18943488667021e0a1c06e813d05f60bcc59185f10d0209462ec858a81a30ef41d58095003607240688119028e2b842c58b9307ba1c54128813b0b3a187a128cae507ba021409d859d0cf904ee32b82f30ca902161ee83d90912120c1a182ab021e094418e84c7010a0bc4342865702761d4a08cc32d06560d0c2f185eb0be6170c2f485f50bca17bc143843508da036417985ec81b312c41ed80d881a3025419682fb00c2181204ac645008b18ec39980450c4e17dc1988622808b0aac595849b055a0c8c09682f106060a1c21487330c76011406882f90eaa025434c86930d421a743c2833f08da036606c8596812b04dc15582f1050e0cc4120868f0cfe1a5434d8341021e0f6c23688c90a0e02542a3831f0cb5034633983310ced011630786150c1a181c1a286170c0a12b423682f915e6184c596858a803703440228621008a18a4022801b058a0b0431181190656189a162c7450c450b06311832b0c4e09a4576863e8543108c1d2411b8252040a08cc2ad04d218fc138861b08460c52022c04502320cac1de411981a2191206cc59115e5011606880450d0e011400d82ab055a036408d811905420c644b8820712d50a864b9820712d904661568119063225cc5a7898482330aac4c18b4f12e1036606c81170556) (ReplayFast.packedGroup 6 0x4bc38181cc83131f9c11e87d4830f00a4554802911c900fe156803e82df1e7c3cc832b0f35057607081028137026c0dc4157887e11820aac43d08cd04de09b80fd01f2262a09bc93301f6249a00ac01504a901d600a8074826700540e84131802a182a093c0150811012e00a804a822300545a2410f802a0e72083c015074502de00a8a9a812700542504049802a04ca01fc2ab08c50056249849d002a01241898463007e0b640988347024e024a024c03f05b204c41a38127062a0124049c1030de101262118ba102b900561578049016e0c64049883d113a15642aa85bb098200541898b2110e6237200ac093107a0abc1bc8015020e245439888cb016a0bd4473410781260de400a844f0b82227c1fd8315012600541a38731062202bc17a88bc8093024c02482af06f21624083883d005e2abc2aa84c110e6235a083c8a7007d0126049803f0692012442589090a2e00fc1a48049002a15742898ab3032a223205bc111021e02dc157883d020e03ec46c40b7868e05bc5d080b70de1041e0498379020e005444e82b5120e154a088c01509260d1c24e83490f921fbc0ab803f00ca0442087c347067a0ba4173816f030e2e8409b8189094e0674591858b0b2a14f408787270e4611b40aa8131068e127411981c903aa210c383410f827a04c41a3833d093a0cc43fe810f03521f6411981c903aa210c3f1419d8e9e0cc4366418990060cc4394415588561bfa09bc131068e0cf424e87ff0e4a1fec400874d08da128c087813702aa1f5c1198137068e1fec087833d039207543f0828507ce210c078853e830f00541a3876a82df00fc00a8493068e12740b787c505b2119a0b7c493093a055e211846282230d1c1a481570fe9024e2498093093a0d1c0888ba108c61bc20aec0150469044601f80650222024c2498347093a0d240ae87f50e3e0cbc5a487f882bb04440498903033a00fc00a8493093a0b6416a82af08be23c41bb844f0d2e057440282dd11e90576152841b0b6e16f41ab858105760cca088c093007e124c24e811105b2117a088c03f05b204420abc34706920572088c0931206067400a834706920abc1bb844f083616e426082eb174204440ab87208223024c48182af089e00fc1a38111015a1b12088c03f00a618da05dc39b06ad024e5d088d5007e00541a380930de221a405b82af020e115c1628406816f0b6401f409388460c4c47c803f002a124c1a3849d06921bdc3b98467009223c418c86f505b2077a01fc1bf031202dc049801501fa2d3c4818189012600545a783851676061c01f8892816f0c4c0c48093004600545a7801511f202dc43484d309de0af205bc35d0762224a049c0bb10aa02ec40c809306261cc41548898812702ec40c818901fa04441578889004200544478303016e17140b784eb069e024c2024111802a22241bc85c5111e0c4c3988899022222020dfc82d017606fc40c42a99102215444480f9022109660118166846b1bcc0efc015068e1f1419687c68313218c05d888505be06220dfc015169d062646a8015070e171446e83130e62239c08888bc830f008c3e5411187060c6a080c3ff043e22cc54c88ae81772e6405d8493093a064c1578461107a040416f86e882030c1405dc3130176209c40a882d022220c205dc313002a02ec46e88d510c60b7c05b82b506fe238a05dc307062602ec43788f902020d742ea89048203135c2ae8550817702ec1578307020205be00a835d099a134c2af84ef05c60af4164886a8203049c0988103060e04041a3834902de044426684d710b2157c2ae87f3155e21ac1a6831916a505be0938131020604041a38349022221643f983b110d5044600a80b705f9040600a886901ee0af427584ed0aee11a42be835d11261efc1d786f70426230a05dc313002a0eac41e80bb11aa0c1c41688f901f60af40df891a8177040418980bb037e20742ae84d7056102ee0178015104e20c443985a3057901f62b382e2808323ac1da403780462ada00ac0150176239c01b88cf0412082c0204037802a02ec473811103260abc00a883d11c623540838015068e00dc45e8b9111ba02ec47383fd05520794551855310ea01f445c4111910a083443140bb802a02ec44284c911a902ee00a8037117a103c0f2849d026202ec5908171046a05ba05dc015006e22f40f28389066e00541a38037117a2e4446e88630692112c46a802f0326221405d804911ae2ccc2a9855f05c6063c45040bb870e209c16f88090ab215fc3df8b37121501064428193107900de02081f503f200544738885006e0abc05d8189114102ee00a831311ba0b2405d4037802a07e4473831311ba07d44428101006e02ee05d88d6806f0054422802707160eac00a81e509260d1c24e834908ce109c1b288d50e560b441bc8aaf104e0b7c01b88468083218c00ac01503260054157883d040a04445908041120622742ae84d7030e0c3416088388223005441e8205055e044448181910fe220e2088c49d002a20f40f582af0926119c0c8825910421fc44614093911e0c640494015863a00545908389062607940988347024e0d2408181110fe6063c178886f10aa21ac40a81e9063203f40ef885c85e300545908111031e049c098810307120c4c0f28347040207ac447809311020b7c18c81df866e0efc389411190b2)))) (q (q (q (ReplayFast.packedGroup 6 0x1b720b9c203069d05c61458171031e04120b8c17104d20a2c21f8061096e08220b8c17109720a2c21f818d08cd05c621f827a829b08f41338338807f119c1dd803e8247082c23e832e8203271c07fc0ff125a0644264898c81ff040426480ff131904064e584c90326263207fc185136e1fc44ce40f784861e3a056c2f70299028e0fd81e703fa262202bc451069d01560b981230e41002e126805710e2002c02b824d015a0154419819111222a7448c80a3118e07d45a7405780ae03dc1b6888281ef015c0f7800b005603fc1ca831e81470a341478b8680af01540568191104a204c5ae80ff042a083c41b8101103d0156056824d001603fc01e8171069a21ec051805506f2015a02ac87b00c2028c07f88df10e2015407b84d7118e15745c68aa3123103de07f821f051e03dc0f582cb0dde085448c4171849a014c45a40ad86de02b40c8834d10f605c441481ab06ca204a0d5c81102e3028c07f800b06f22432056c1ef015a0db444a40ad80160a3414880ad07860f1c0d584c910fd02b6005802b06de0de4182800b06de0de412680ff02e20f541f780ad10f50dbe12688ed109e0d94438436d8992002a126c00b0992065c005836d014609321b6c0ff0326205c01e84e511290dae0878466865f0dac1aa832e86d70df420e8ad70a2d02ee15280ba85830b0415d40eb87ba06d200cc01901d50d9e1bc8b8283f300941ae40e381c607e2096c2a70259025e1f28096850f0a1c251842f0915032e2928491079d00260138ba7022e0024065434f93ae0d3c2648998869f0d9c4eb89df06fe064449881851342064c4ee834f13890d9e4eb8031004a26640c88930869f0f04265835c868703f41a140e781ce08ba068c37f01a109360cb824d10f50cce1a9834f1701073e23981cf16350a0e0db819884af0ccc51540ad815a06620ebc28705061de20d2c029054103ae12b8261012d004624d8497091e003400880ea8137075c190400f802e003c0d2809a86cb045c11e40d586ca27ec527803114a60e0406a836513f625dc0148161136a080452243658326294452281911292061451487f1149d0d860358a9309b6169c5a1808104da2e921a2c1c506890d7e2578458869b064412641df80521ef445440cf819e115c2298a248223077c4a040eb822203aa1a4c197020908f611e86c90cc21cfa11ec3490e8e08f439f83bf0e86072c042873d084609cc576423d8e8603b41a6873d047a164a1a6c73f06921d1c1df874309720554196874086930cc43a14347878e068a15ac2dd05690c26184882e868b1e4c03081c50d561e0211dc1e504750b3e57f86e484930b3c124405b80b613c21a1c02311550a5637182950dd50cf659c879286731e1c3cb43378f5e0cc43da4333807a252a120c06d16e904261208108865f0df41eb8aab154509ce1378272861b0c343d0425d840a2daa124caf90331069e1f88aca81c7038c0d341f981c607e409f86be83f3038c0d3870c81cb0c9c07241a7828e0972096c2a3054a2a12091c6fd0e15040e091812d020506261bd8b09076905ce1248188812f025c0d3409f813e05ca0bac1f902e90c9619286ea8493092436543258f720cc43d9413d828604f2104c17b038d07fe3b986d506621dba0dfc17b01d106a60df832503fe06a44c641ff83fe07f44cc41bf837e0824504820b13150ca60dc89fc864b08040fd82031399076e0c680e8820f0f6c1ee86ec80bb01740ed810685bf2c0416f431d87b61b0a18dc025005e249a177caf9153e215a04ec2ef05b5026604c809c83af123c24b849b03ad0c6626489ac847708ec11c82470f050936082824c847b1b2411e873886232cbc36e430d8e7e09b43c4423b8dae1ba411d86d4860f00ac5c4430595562aba09ec147027a1a8a181c025006224ca126c3f905f2093425b82c1887a0b02126c2f90575078e0f1853106490466126811902d106e62648a54802b056c00a41a7834e06e2118c1d504610bf61f5809f03710486190812106450bc612a8230812b025419a42eb86f20dfc53842e987960f3405b42af8d720cc435241dd8dca164c36d41bf837e27f205fc9c1140a07d4521404186f6010205ecb67081e02fc05e82af03b9049e1b581268543238415042dd80620b72162c2c50f1d0b9e2b28aba85bf2c4c38c42b580560ad216ec029005a25a216cc7370eea09b43b24101840a0402165c1f9059505ce1f5817280c700ac3fb405d88260b6200ec05f00ba018c038801c8413081c10489c4846b115411a423f8f3e1e3c11f877a848b09143748b3f0f29075e0eb809284e71dd4139876684df09bc59a879685930b243c842d984b60772168c3270581099e133878c84e709cc39b42c996221eca162c7a104e61cfa137c27104de1d22160c6dd0f360cb43cc42bb96fe1e7a13dc27f04f6075457342b5805e2592157c28d00910aae108833681d710f4075424187060e1c3678a26802711d423b801280eb090403a41578972055a083c10700950aa650489f103f2262a072cabd01c9075e0eb844504ad08d63e782350fd509760a186a884ab111c221825684830974024423584821c320e8c0fd03a108ce119845708a62a0a119ca5f089e296a0efc9a501ee28d20e8c0fb125907365c5894a837f297c10689b683530814509419d84fe245c10c4195804e11ac26e88b6825f) (ReplayFast.packedGroup 6 0x860098269002b12e423182c1010a004e01881e500260fe40c6803f01d20094010804d002a0d241d58b4f00aa00c40f2803f062e00840cb801307f209340c68275034e28b4530802305ce05a2018c01307f2063401f80e90042057c05b8015049a0d24072855b062602f40bf820700422d3c0af8197031a09d451681a30561009617d804c8043064c0cb802504ea029c01080f900260fe4126818d13fe281c4f2837f0b59009605b819700260fe4126818d032600940188937131e28544f1807d0626285a018c1370062249c49d81fd06fe17141898938806300c404d855d155e0dfc4cb89e9143e01f41898a20813700c413184d706ba07440fe82bd0626279a012ca0b141a284449a802506fe027c557404d80260e2408780b7009a0d241fc824d013502de00983f9049a0e241a480b701ea043c04dc09b0de102de17d801307f2063401f80e9002a0d2420b83ab01c6015405b82f3020e1fa43ed82a9100d041e071810702160c74128410b820e09445cb848705321fe2083c7e50e1a1fac3e787a904f6135459840b787560d2400983f9002a09945768113016e0bcc38a870b06621f9a02ac235025e1a9c179871500a902de38787ed06621fa204dc3130135005601f801307f209340e08015061e2b7c0f280b70376064c1a48197075604b408581070dc9042e0d1813701f62d3c546892e802b0bcc1a480130de2004c1c48b0b073e0fe411882cd016e00540c981e302160a7410b40b7802602dc1a483f9049a0c4c09086e0816f06ec1fc801307120a7413b8231084e0bcc093409f958e0ec200ac013031a03a400a403f802600561a486e080270fe421180b7007e0efc038838908ba027c17f82530026065c00a812504fa0a7a092c29b061a038204fc3bf024a027c17f403f8772116c22e815b03de00fa05bc423038202dc13c83b9077e116c22e813d0c8200fa09ec477056902de0cb8015009a070407081c5029a004c05b4015869204f400a81c1075606f403081490db50ad60e280b68293052415a401586921b9c1a486a5027a051c1df82ff002a0d241d582b5856a1b4a00ac3b908b6117404f83eb00290b260a382b587ba1f3209ec3490dc9041e09e81070c221b4439a83df0e11041e08387cc8563008c2678036855310bc14c40bd94b228ec52a8a57017a27f214cc35f0b8e213213dc3db09560fda031c063127d09d64a682038326082a0d3c387034d07ae1ca88b0818f09d406341d1814e249c0fc898681730e0407c80b90e95058e0b188cd167a274a0e6c10d08de0bda0c1c381151d03860e881cc80c303843d380610dce0cb43d7406183060184082805303d6163c3e986b70f5e051c055808b03761d7a0f5c0610d6e1ebc0a38b070f6d060e3d780e10f4e060c0f587af0f2605c43c082370b2507ae3d7877101c21e9c19587b5027604120c1c32b0f6903863d780e10f260cf457640e183061b9c0708aac83070cdc3ce83bf02aa1ebc25c87930b26090c38b877081ab10f425c8b16815302a406a820303d5016e025805b030507b607486e0801710ec00540bb82a202ea0c0c369030107ae0f68205131103561a780d503d602a2130c0f9014d03fe10081fb01fd096e06d8ae083030d641b1818105e1024e15a82dd12de009c4c740158126149400a846284a7107c14c80b684630b3456f422982021aec10081eb13e5089e13481e18206052c08d81e702dd00ce019810482bb05740b741df8ae609ea06fc2a90a5206ca05ec3af0bba1f0200bc14b01be040c05e400f802e003c0f041a7870229a20d1c0a7026e03e4264894c806300c418d417f8ab6029a087c36306b62c2a085c10b021d01f6023807d056104c6049825b0261044e35f86a906621b0206bc38103bd02e65ac8511000e094a053c9b91386259c053892b032208c2053c261138200ac1bf82a310be207426485530aba262c28a84d702fe061405380a5133605441ca8113007a218445f841100b2035c21781a303362b444de85270a5601b429a811d097602e411441a384c22704264898b030a266c1ca8411103a154c28a8861085e00ac08983f107e605441bf817f014e155c2d3855d09be2a5c151885f13460f1c03581a3044e2e940d382e884c3145c2ae85130892064c4c542318992262a0bfc185121a266a08fc2370dad039e0bf80e68237047c08d40df8296037a0b3c44f005a08342c381670a1e0d4c2dd87d0838b07041ec849b075601840e2818d04c21e4c37387af0b262bb412183450cd608c43b84261847a1af43e6879105921c0207bc0f70db9087e2878355098905ce1008172831f063c3b440ad85fa02b2048c1ad012209820d3c21f034d0a1e10f828685ef087c2e442e9843e1732165c21f164d0aa610f8502823b087c08e4291843e131a147c21f09fd0a3610f848a8517087c2cd427b843e165a133c21f0a0d09361c483a11075087e1a0833f0f59082e2648932834f0fcc1f3801b07fe13d41ab8391034d04ae0958b4b0e3507de1c08af502c902a615480a9069e07d406a40a983ee02a2063c0c70201002e005836a8137002c04d405d8016017200ac00b002907be00582e8824f002c0934075801601d2099c00b026504c600581308097002c02541e78016167a087c00b021d02de00580b68127002c0494049801601220d5c1e9040226ca0c7c79f048e)) (q (ReplayFast.packedGroup 6 0x9a067c1470286042a065c0fd04c102c61df82d1009f0efc0c9818d032e076c06c804f0491029636c826d0dd500ee052829101de02c401d401b821a129427b801a816f2d5436d4071808602dc04b807081930804080409f842e027c01340c5819604a2061c2190152009a016c4b915f600b205ec2d5075102ee0d4821b004d006e00d80c3098500fe29280130919006e570858d1586051c01f80c50035009e06781ff0ede044c02680bb0ece051c31686310962009c13282d901b602f2013c775019208f422580cf0daa1dbc089804d0c5a18c43b683d107a62b842c685a91586162c2c1856f0af6121423687dd0676009c06180790a42202c1fe85b70ad215dc1ab84bb10ca0c2c15f871a819f19843b440c98ede044c0268ae10b1e16bc05d876709622d0405ec1bb0ea102ee08982930ede09cc2e7409b88de0434142809b044a088c08e8b1c813711bc142828b0136150c1108842816b00bc001409b82720732016c15702650096012819105aa079405480e505bd009616a8191005a033c2328773043200bc18a82df064e0094330807e805b00bc016817308a6115c5a78a8a805b00b4017817301362d3c4e9409b8e76062c4cf8395031100b6017819101f600b40b984650ee6086404d8169169e14442358581057a0cd418b80b517222a1a05ac02d0542059c0c58a32808f065c023402f805e02be02980ab899200aa017c0530056029c0178191140e0dfc55785530aaa157c260818b032e278450283950f86033c16a8a0105c60c4c501402980520bac56e80a680c306b40434045808a03aa026c04d00c1023e026812e811b01341f64087809a049203bc04d024101b6093822e80d7000402c404d87de0be405e404794ce1324502402b8052065c001402992f2000c0158a6914c60f1402689ff0192299c0c588a901ae222c0c38a2d0a1204e41ca85150ad221dc03b85bf00522bbc5644029854a00a40c588a9145a142402380bb152e14540a9817907f61eec057821d11b501a60fa80a6809b25e40158a6914c60f141538a3d13fe0324533814f11a200a4036804d0a121444286856909ba169c43b82410102239455883d7011a11b409c80ab07e60fc403b84e104ce0e4c2018356809b11244ff402b8322000a004c20d014d000e4aa8003129a0614105400384ea25344a9893d124201340cd839502a20dfc41185170aa615542af85150ad21304001894f15760b0c1b38b51159210b41ed83f3161a2da4294806d078a2dd4146847101e9000e4a689210a2e157426f82630aa614544a9893d00560664026819b072a054403583f107e622c4226844b089e255c053808f001a045c5d38009000600140438069027e03c406f8176811f029c1c582b9129a208c1558943016a25442b4802b06fe0a8c03683c510ee2dd407a808f08e2077c176406b927a254c1ca8555098225341bf83b2809b048c4a68921127e0f1c069827512a601ac1bf8517060e12f402684790aa6155c1f98117022a2a5c2d3880d174a022c23784e281a7034c091c93f129a2484035802b06fe145c25e804d08f2154c2ab810d152e0d84406808b09f1034e4a68a9d1266061449e8921127e01ac1e3894d00560dfc15182030332034c4068347035e093c0a48123154600342a9817504fa083c4a14149927e2534490806b00560dfc28b804d0aae04341b084f908f1034e1bf8b7281130ee421d8466808b00f41e3806b003e016402284cd09a22a5c1ab8361039e0d1a01fcae10b1a16a4561858b0a7a165425382850902210c086828108de16c403c847f07fe034c0a48291011200fa06dc0db069505361c08ab3043e2bda098c29d0261015e02b80a682930a24045828e80ab0154157413d80aa2c0a097c055041101c603882f0813301c404c412d80e20952050c055014104a603882ac824f01c412f412580aa071a090c05505fd044e02a86ae821f015435a410b80aa1a92083c0550d7103fe02a86b081cf0154359407180aa01c2006c9590202252c073893501fe02541bc800d03ca041c1898213128e0bd2083c00d03ca248c4a5802b01fe02541bc895f08a2257428b85590b76106c1a9831e801b2574083800d1246252c01580ff012a145c2ac857f020a038422b831f0dba0cd41c783170df1041e080894b01ce24d407f809515220e2c4af846504b9039e07f809501ce144427989230056141207fc01312be064c49a894b0fbe256205ec0bd00c103d615185cb0a2d039e1bd88511152248a05ec79b01ce02f414980830b2502f61fc846501ce070c2118b8f0179039e0e1878e819b004c0cc409594b629dc5408101005e0adc2ae84d7019a256c0fc8a2f012a03fc0c28a0e819b040404a8205150629dc07f8a0f03ca20d204ac0e7020229dc0178a81056e157413182bd14fa03ec06680b5148e105405782330e320c5c04a40e782022a0453b802f056e157413182bd062629f2071c7a306621b7a06fc28901bd02de0b5820f01cd020e0b780b7010502f6576879a816f02dc48f823e816f06c411f40a387260e54518409f8452028c053820703e227c204dc385030501f63cb82430dd5018e19386e080ab070402a823d05f60b14219878e80ab0bec3cd404d92aa2534031892080970bbc1908a9f06461114094804a807f01ac58a880c80630dec1708258804b086c10c82770a61) (ReplayFast.packedGroup 6 0xaa020c0f7003100c605b804b023d007605a8041005a00c43d285530a2a2b240214019803a006400b81dc80870b4c024401d803a018403f80670dc10076036801980320074021807f0007020c0014043808e007656d806101a60c44027806b00ed00660378071005e01fc03881970322062c030805700860074032805100d2006409680bc80e30aec037c19701a5011e03080670de100ae0c580530056011c0f58030804f297412b80d114a9009607d84570049008e0118026801b06b4006406d81ba009a00fc1ad003d00ee0d6803a80b706b402d406b8a36035a007c1e5001e035a034c09101ad006600c80d680cf06fc06b4065812e035a031c1e5048901760d680748003000409b4059835a0282021c043004d015e06b81d9004d01461c680268097079456c404980022802020c00113fd00e60be80d6806f000449940358002281a018c00113c100b60008a08804b00044ca400984fe0374004818b00ca021c02f802f004a084403f81d9030201b42128018801300240f2827e8053000437d8a05140e27ac1ba83c7033e148c27989ff06062aba004c009004e021c0c2820f02da01c410a80850cc200a418a830100fe08f414a86da805301fc00bc0db014d002600082650cc204dc003c10b0db6173c3724001802e001c41f80010006002400984c9128a258c2298158800f057c00b8199006207940b18509152e00a41d38051000200245a78007028207ca014c0170062079401640238e2e0aea003c1ad036e015a002c28301ad000601881e502be0024061800500022d3c0098a888003008c01881e502c214441cc800501960164279846b103a00044ea40058062079400280cb00460584288846b073201aa002c00502be005c00480c3019a063426489d2800b057c00b83ab014e0e0408280230062079400481610a161304287853b0a2213cc26e85090a5a027c132881d005226b4031810b06660edc1a180410232092c1f983f1000a001c01c8351028a0a5c04081d3013607da018c0310376009c00b8037020a032c01a4031804e00c4004815f0152004c033403182be005c1d5819906f6009c004891d0062244c28884f3006e023c08280cb0db61b5c1598237147900de0188009002e000c1008928806307a4034400d81da0124043400980960034004801302be086a006c009006e00c40af8017033205ec14181bb035a002405d800d020a005c026805d0dba1b6c085871705b601fc17982b902561b7a02ec15f092a07945a781630a2211ac2848a97002e24740eb805d0222000c0538a69159a068407780f30166001403782cb0f1501762118ad28097002401b40498076089a018c00902be02ec00980370062079400b80cd10ae00b608282db005a1b7201bc02700f2029c10381b8806307540f28009002e021c55f803101c200d600f86dc806308f400b80a5005b2d3c014400d82be005c0068101012a21041944009805a0a7414d801702be00d40048013020a084420788fd019a06ec02e81cb045608b41558049006e030409e809d006100de0988099011900c602586f0805b0024108827e80532a3400180fb125d0026264800902be005c48e81c9021205a4288846b073200b4546803700b200c40c68028806300044cf4029802e2a340af8109123a00240b485110732016428785bb08d600c400080288013057c0b980090a31020e06586dc80af24944b0880d128100c60af8017123a2a2405c89d2805b057c00b891d021205a42848a970a22000c4928961125e258c07d8453029a065408c8293061206745a1894080530d3c02b8030802f005c032801700a602d40168027010606ec00f8247031605cc00980288107005c02980b5005a09140c58017077e112c016802700a602d4014c2010051018e22b89d2805313244b489d3034a267a00bc0630052040c08d814b03ce005c0b7402982be005c0cb84950126014c0b2851109e6020c0144063802e02bc016818e802f00b40138053002e01e40554017817e022c031802d004e005c05781e904020c6205fc197011602b625c80a38582119a045c02d04fd01ee1e7812880c700b4013805300c501e60fd80c880cf057c0d580be80c713240b9802a805b00b4032802d03ca2d3c0cb8053016a062c16a80630376007c03c845700cd018e01682d50276014c05a806300fd01e607d89d280cf028c0c4402d805a04ec0f0813b032e057c24a81e5012605a428884f300a61f04041802a805b0aec211819700ce062c0af821b018601dc03c8277005901e60ce80ac808b2c8c2c785af0fa6162c56284a507ba0b243b1808b15a22d040da8375072a2d0c28f84c106620ed201ec1bb01ad00ee043801f81ae1984085804d003e1b942fc85fd0dd20f7438880451159007e06b8661007a0994026810b0dca1bac2fc85fd019e08f4258808b05122c8c00f82e500761d5a01ec4b9009a035c085808b05120a7c09a823d0dca1bac2fc85fd0962096c567801f05ca1d5c052803b8b16043403d80790076130a00fc3dd01161c4417288ad15c20f4400f858b158a03ac0d9803d0f760b5c02c404581160f745708b9305ca162c1ba83ad158a14f40228ad081b703e405a40d7810e036c36980d70eba1d6406a832d0eb5035e06b875c81b719843ac40d7810e035c33081e0803709b400d40d78ec20cc436940d38e2e))) (q (q (ReplayFast.packedGroup 4 0xc0038193053a028a003c003000e0efc14e81550396000c01e801f0002001401782390efe0cb43be400780060a7401f800b000e0a6c0b8804d007a016c00480cd00a60b943cd400986921192003c003053a001c0514005800a065c004800f020a042a007c10f01da0cc400381068013000c002803d009a0f741d58b93000600f43d98009003e1e6a004c003009a129401e83dd0026064c1d580ed000e1ec437081db07ee0b3c3bf85af006a00b423d8286800f000c0098014800b000c01e8005003e03b4003810f01a60152003c003007a001400f80d3000e0cc432786510f72000c026801f047a006c02240078006034c01e8005003e03b43708007030a03a41678016800f1ec40128016800b000c06981e10045000e0018661047a1e3c3cd8b050f41000e00c80030326063400283bf00260184031801c800b0aec0018197032600140418036800b006405880308007006400281850322000c0048019000e02d400b86db004e09c43754007803201f411e826f018e001a001c0f7000500160078019057600240308063005e0664002808f00c60ca4031802f064a09ac014400f80321194248802b0012003c018826f0651003e030808f10360364066840f001e017c093402b808200fc248846500c200ac0cc8005007201ea015c44b0126) (ReplayFast.packedGroup 3 0xae43d980730b321b8416380e28003000c003803d003e0004004c003000e00f400f800501aa1ecc19687aa800f1e84002c003000e0024002803d003e03b400581850021002e00180090016001e0018009000e00f400682ba8013000c0038009047a001401e80c7003d00260018007004209a40564007800600140078009000e00f400f818501da004637080e90476005a007c0030012001c005c03d003e000600080ed000a062c01781ed047500260018009000e0a6c0ae40098576001e00486610006001c0c9829d0012064414d846508ce0b6c044885b002200f402c805d01890026003819300121194019885a8013)) (q (ReplayFast.packedGroup 1 0xf40028107066200ec07f4005800600f4000810f000a000c00f80d5065a039a002c0ff0003000c0038005009a00f400f80ed001200040c8819305b6) (ReplayFast.packedGroup 0 0x18001021e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15546 : (runProg 6 (evenMask 217) (s15546,get4 s15546 0) p15546).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h74 h84 h86 h88 h92 h102 h104 h106 h110
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u101 := (R u110 (R u104 (R u102 Z1952 102) 104) 110)
  have u98 := (R u110 (R u104 (R u102 Z1961 102) 104) 110)
  have u118 := (R u110 (R u104 (R u102 Z1964 102) 104) 110)
  have u70 := (R u110 (R u104 (R u102 Z1965 102) 104) 110)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u102 Z2379 102) 106) 110)
  have u112 := (R u110 (R u106 (R u102 Z2385 102) 106) 110)
  have u126 := (R u110 (R u106 (R u102 Z2391 102) 106) 110)
  have u78 := (R u110 (R u106 (R u102 Z2392 102) 106) 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s15546 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5859 u112 112) u126 126),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1302,(R Z7229 u92 92),Z1302,Z1302⟩,(R u49 Z2926 49),Z4072⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z6184,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1553,(R Z7730 u118 118),Z1553,Z1553⟩,(R Z3201 u46 46),Z4640⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z6566 u98 98),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,Z2083,Z3462,(R Z4987 u112 112)⟩,⟨⟨Z961,(R Z6986 u70 70),Z961,Z961⟩,(R u49 Z2548 49),Z3730,(R (R Z5349 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5980,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1344,(R Z7281 u118 118),Z1344,Z1344⟩,(R u106 Z3005 106),(R Z4168 u78 78)⟩,⟨⟨Z349,(R Z6248 u92 92),Z349,Z349⟩,Z1659,(R u127 Z3263 127),(R Z4732 u126 126)⟩,⟨⟨(R u79 Z743 79),(R (R Z6719 u70 70) u92 92),(R u79 Z743 79),(R u79 Z743 79)⟩,(R Z2236 u108 108),Z3521,Z5034⟩,⟨⟨(R Z1046 u22 22),(R Z7067 u74 74),(R Z1046 u22 22),(R Z1046 u22 22)⟩,(R u113 Z2623 113),Z3799,(R (R (R (R Z5381 u22 22) u36 36) u86 86) u126 126)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6038 u70 70),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1404,(R Z7572 u92 92),Z1404,Z1404⟩,(R u127 Z3056 127),(R (R (R Z4274 u22 22) u36 36) u86 86)⟩,⟨⟨(R u65 Z452 65),(R Z6410 u98 98),(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1786 u36 36),Z3320,Z4857⟩,⟨⟨(R u15 Z764 15),(R Z6783 u98 98),(R u15 Z764 15),(R u15 Z764 15)⟩,(R u63 (R u15 Z2417 15) 63),Z3595,(R (R (R Z5082 u22 22) u78 78) u86 86)⟩,⟨⟨(R u88 (R u84 Z1225 84) 88),(R (R Z7115 u74 74) u92 92),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,Z2694,Z3855,(R Z5532 u36 36)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z6122 u74 74) u92 92),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1495,(R (R Z7643 u92 92) u98 98),Z1495,Z1495⟩,(R Z3119 u92 92),Z4428⟩,⟨⟨(R u79 Z545 79),(R Z6484 u92 92),(R u79 Z545 79),(R u79 Z545 79)⟩,(R Z1894 u38 38),Z3392,(R (R Z4946 u22 22) u86 86)⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R (R Z6846 u98 98) u118 118),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,(R u113 Z2529 113),Z3644,(R (R Z5325 u22 22) u86 86)⟩,⟨⟨Z1286,(R Z7176 u92 92),Z1286,Z1286⟩,(R u63 Z2826 63),(R Z3958 u112 112),(R Z5694 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5874,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1306,(R Z7237 u92 92),Z1306,Z1306⟩,(R u113 Z2940 113),Z4098⟩,⟨⟨(R u15 Z305 15),(R Z6196 u98 98),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z7766 u98 98) u118 118),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u63 Z3245 63),(R Z4680 u112 112)⟩,⟨⟨(R (R (R Z617 u74 74) u92 92) u108 108),(R Z6596 u118 118),(R (R (R Z617 u74 74) u92 92) u108 108),(R (R (R Z617 u74 74) u92 92) u108 108)⟩,(R Z2105 u42 42),Z3488,Z4999⟩,⟨⟨(R u84 Z1000 84),(R Z7040 u74 74),(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u113 Z2569 113),Z3756,(R (R (R Z5353 u22 22) u36 36) u86 86)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5986,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1364,Z7331,Z1364,Z1364⟩,Z3018,(R (R Z4188 u78 78) u126 126)⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z6264 u101 101),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,(R u49 (R u1 Z1679 1) 49),(R u63 Z3268 63),Z4740⟩,⟨⟨(R u79 Z747 79),(R Z6735 u74 74),(R u79 Z747 79),(R u79 Z747 79)⟩,Z2241,Z3540,(R Z5046 u126 126)⟩,⟨⟨(R Z1070 u86 86),(R Z7076 u74 74),(R Z1070 u86 86),(R Z1070 u86 86)⟩,Z2645,Z3823,(R (R Z5406 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z6062 u70 70) u98 98),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1413,Z7587,Z1413,Z1413⟩,(R u127 Z3063 127),(R (R (R Z4298 u22 22) u86 86) u112 112)⟩,⟨⟨Z480,Z6440,Z480,Z480⟩,Z1812,Z3326,(R (R (R Z4905 u22 22) u78 78) u86 86)⟩,⟨⟨(R u15 Z768 15),Z6817,(R u15 Z768 15),(R u15 Z768 15)⟩,(R u127 (R u79 Z2447 79) 127),Z3615,(R (R (R (R Z5087 u22 22) u78 78) u86 86) u126 126)⟩,⟨⟨Z1235,(R Z7119 u74 74),Z1235,Z1235⟩,(R u49 Z2719 49),Z3866,Z5560⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z6132 u74 74) u98 98),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1504,(R (R (R Z7650 u92 92) u98 98) u118 118),Z1504,Z1504⟩,(R (R Z3123 u92 92) u108 108),Z4464⟩,⟨⟨(R u79 Z557 79),(R Z6494 u98 98),(R u79 Z557 79),(R u79 Z557 79)⟩,Z1990,Z3399,(R (R Z4950 u22 22) u86 86)⟩,⟨⟨(R Z889 u22 22),(R (R (R Z6891 u70 70) u74 74) u98 98),(R Z889 u22 22),(R Z889 u22 22)⟩,(R u113 Z2533 113),Z3661,(R (R (R Z5330 u22 22) u36 36) u86 86)⟩,⟨⟨Z1290,(R Z7186 u118 118),Z1290,Z1290⟩,(R u127 Z2850 127),Z4000,(R Z5747 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5954 u70 70),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1321,(R Z7246 u118 118),Z1321,Z1321⟩,(R u113 Z2953 113),Z4109⟩,⟨⟨(R u15 Z317 15),Z6222,(R u15 Z317 15),(R u15 Z317 15)⟩,(R u127 (R u79 Z1599 79) 127),(R u127 Z3250 127),(R Z4700 u109 109)⟩,⟨⟨(R u15 Z630 15),Z6664,(R u15 Z630 15),(R u15 Z630 15)⟩,(R Z2135 u109 109),Z3495,Z5010⟩,⟨⟨(R u88 (R u84 Z1008 84) 88),(R Z7044 u74 74),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,(R u49 Z2596 49),Z3762,(R (R (R Z5369 u22 22) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6008,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1389 u92 92),(R Z7353 u98 98),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u63 Z3031 63),(R (R Z4259 u22 22) u86 86)⟩,⟨⟨(R u1 Z408 1),Z6284,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R (R Z1734 u36 36) u38 38) u42 42),(R u63 Z3272 63),(R (R (R Z4789 u22 22) u36 36) u86 86)⟩,⟨⟨(R u79 Z753 79),(R Z6747 u74 74),(R u79 Z753 79),(R u79 Z753 79)⟩,(R u44 Z2261 44),Z3560,(R (R Z5053 u112 112) u126 126)⟩,⟨⟨Z1142,(R Z7101 u74 74),Z1142,Z1142⟩,(R Z2669 u20 20),Z3830,(R (R (R Z5413 u22 22) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6092 u70 70),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1464,Z7631,Z1464,Z1464⟩,Z3086,(R (R Z4307 u22 22) u86 86)⟩,⟨⟨Z512,(R (R Z6453 u92 92) u98 98),Z512,Z512⟩,Z1817,Z3353,(R Z4918 u78 78)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z6821 u92 92) u101 101),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R u49 Z2514 49),Z3620,(R (R Z5313 u22 22) u86 86)⟩,⟨⟨Z1259,(R (R Z7131 u74 74) u98 98),Z1259,Z1259⟩,Z2755,Z3875,Z5605⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z6158 u74 74),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1513,(R (R Z7685 u92 92) u118 118),Z1513,Z1513⟩,(R u63 Z3136 63),(R (R Z4572 u36 36) u109 109)⟩,⟨⟨(R u44 Z569 44),(R Z6536 u98 98),(R u44 Z569 44),(R u44 Z569 44)⟩,(R Z2029 u101 101),Z3418,Z4968⟩,⟨⟨Z917,(R Z6908 u70 70),Z917,Z917⟩,(R u113 Z2538 113),Z3684,(R (R Z5337 u22 22) u86 86)⟩,⟨⟨Z1294,(R Z7215 u92 92),Z1294,Z1294⟩,Z2860,Z4040,(R (R Z5775 u36 36) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5964,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1338 u74 74) u92 92),(R Z7254 u98 98),(R (R Z1338 u74 74) u92 92),(R (R Z1338 u74 74) u92 92)⟩,Z2978,(R (R (R Z4126 u22 22) u78 78) u86 86)⟩,⟨⟨(R u79 Z341 79),Z6232,(R u79 Z341 79),(R u79 Z341 79)⟩,(R Z1631 u24 24),(R u127 Z3254 127),(R Z4716 u112 112)⟩,⟨⟨(R Z694 u46 46),Z6706,(R Z694 u46 46),(R Z694 u46 46)⟩,(R u44 Z2191 44),Z3505,(R Z5019 u36 36)⟩,⟨⟨(R (R u84 Z1020 84) u92 92),(R Z7052 u74 74),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,(R u49 Z2609 49),Z3769,(R (R (R Z5376 u22 22) u36 36) u86 86)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6028,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1397,(R Z7428 u92 92),Z1397,Z1397⟩,(R u127 Z3045 127),(R (R Z4266 u22 22) u86 86)⟩,⟨⟨(R u1 Z423 1),(R Z6304 u92 92),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1765,(R u127 Z3297 127),(R (R Z4797 u22 22) u86 86)⟩,⟨⟨(R u15 Z760 15),Z6758,(R u15 Z760 15),(R u15 Z760 15)⟩,(R Z2318 u46 46),Z3582,(R (R (R Z5075 u22 22) u78 78) u86 86)⟩,⟨⟨Z1181,(R (R (R Z7108 u74 74) u92 92) u98 98),Z1181,Z1181⟩,(R u84 Z2682 84),Z3843,(R (R (R Z5417 u22 22) u86 86) u126 126)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z6108 u74 74),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1479,(R Z7637 u92 92),Z1479,Z1479⟩,Z3093,Z4348⟩,⟨⟨(R u15 Z519 15),(R (R Z6464 u92 92) u101 101),(R u15 Z519 15),(R u15 Z519 15)⟩,(R u104 Z1863 104),Z3372,(R (R Z4940 u22 22) u86 86)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6829 u98 98),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R u113 Z2525 113),Z3637,(R (R (R Z5317 u22 22) u36 36) u86 86)⟩,⟨⟨Z1265,(R (R Z7137 u74 74) u101 101),Z1265,Z1265⟩,Z2806,Z3884,Z5641⟩⟩,⟨⟨⟨Z249,(R Z6168 u74 74),Z249,Z249⟩,⟨(R (R Z1548 u86 86) u126 126),(R Z7697 u101 101),(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,(R (R Z3175 u109 109) u126 126),(R (R Z4588 u36 36) u126 126)⟩,⟨⟨(R u44 Z580 44),(R Z6548 u98 98),(R u44 Z580 44),(R u44 Z580 44)⟩,(R u104 (R u102 Z2068 102) 104),Z3455,Z4977⟩,⟨⟨(R Z941 u20 20),(R (R (R Z6972 u70 70) u92 92) u98 98),(R Z941 u20 20),(R Z941 u20 20)⟩,(R u49 Z2544 49),Z3699,(R (R Z5341 u22 22) u86 86)⟩,⟨⟨Z1298,Z7221,Z1298,Z1298⟩,(R u104 (R u88 Z2904 88) 104),(R (R Z4057 u22 22) u86 86),(R Z5833 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5862 u126 126),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1303,(R Z7232 u92 92),Z1303,Z1303⟩,(R u49 Z2927 49),Z4080⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z6186 u92 92),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z7731,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u63 Z3238 63),Z4644⟩,⟨⟨(R (R (R Z614 u74 74) u92 92) u108 108),(R Z6568 u98 98),(R (R (R Z614 u74 74) u92 92) u108 108),(R (R (R Z614 u74 74) u92 92) u108 108)⟩,Z2095,Z3464,Z4988⟩,⟨⟨Z969,(R (R Z6992 u70 70) u98 98),Z969,Z969⟩,(R u49 Z2549 49),Z3733,(R (R Z5350 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5981 u92 92),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1345,(R Z7290 u118 118),Z1345,Z1345⟩,(R u106 Z3007 106),(R (R Z4176 u78 78) u112 112)⟩,⟨⟨Z353,Z6250,Z353,Z353⟩,(R u49 (R u1 Z1669 1) 49),(R u63 Z3265 63),(R Z4733 u78 78)⟩,⟨⟨(R u79 Z744 79),(R Z6720 u70 70),(R u79 Z744 79),(R u79 Z744 79)⟩,(R Z2237 u108 108),Z3524,(R Z5042 u109 109)⟩,⟨⟨(R Z1048 u22 22),(R (R Z7070 u74 74) u92 92),(R Z1048 u22 22),(R Z1048 u22 22)⟩,(R u113 Z2633 113),Z3800,(R (R Z5395 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z6040 u70 70),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1406,(R Z7575 u92 92),Z1406,Z1406⟩,(R u127 Z3057 127),(R (R Z4282 u22 22) u86 86)⟩,⟨⟨Z460,(R Z6412 u98 98),Z460,Z460⟩,(R Z1788 u36 36),Z3323,(R Z4879 u112 112)⟩,⟨⟨(R u15 Z765 15),(R Z6806 u92 92),(R u15 Z765 15),(R u15 Z765 15)⟩,(R u63 (R u15 Z2420 15) 63),Z3596,(R (R (R (R Z5084 u22 22) u78 78) u86 86) u112 112)⟩,⟨⟨(R u88 (R u84 Z1226 84) 88),(R (R (R Z7116 u74 74) u92 92) u118 118),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,Z2700,Z3860,Z5540⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z6124 u74 74) u92 92),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1497,(R (R (R Z7644 u92 92) u98 98) u101 101),Z1497,Z1497⟩,(R (R Z3120 u92 92) u108 108),(R Z4432 u36 36)⟩,⟨⟨(R u79 Z550 79),(R (R Z6488 u92 92) u118 118),(R u79 Z550 79),(R u79 Z550 79)⟩,(R Z1896 u38 38),Z3393,(R (R (R Z4947 u22 22) u86 86) u109 109)⟩,⟨⟨(R (R Z886 u20 20) u22 22),(R Z6847 u98 98),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,(R u113 Z2530 113),Z3647,(R (R Z5327 u22 22) u86 86)⟩,⟨⟨Z1287,(R Z7178 u98 98),Z1287,Z1287⟩,(R u127 Z2846 127),Z3976,Z5696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5882 u74 74),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1307,(R Z7238 u98 98),Z1307,Z1307⟩,(R u113 Z2943 113),Z4100⟩,⟨⟨(R u15 Z308 15),Z6198,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z7767 u98 98),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u63 Z3247 63),Z4688⟩,⟨⟨Z618,Z6600,Z618,Z618⟩,(R Z2107 u42 42),Z3489,Z5004⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),(R (R Z7041 u74 74) u92 92),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,(R u113 Z2576 113),Z3758,(R (R Z5360 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5990 u98 98),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1381,(R Z7332 u92 92),Z1381,Z1381⟩,(R u63 Z3019 63),(R (R Z4254 u22 22) u86 86)⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z6270,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,(R u113 (R u65 Z1701 65) 113),(R u63 Z3269 63),(R Z4747 u112 112)⟩,⟨⟨(R u79 Z748 79),(R (R Z6736 u74 74) u92 92),(R u79 Z748 79),(R u79 Z748 79)⟩,(R u44 Z2248 44),Z3542,(R (R Z5047 u109 109) u112 112)⟩,⟨⟨(R Z1071 u86 86),(R (R Z7095 u74 74) u92 92),(R Z1071 u86 86),(R Z1071 u86 86)⟩,Z2647,Z3826,(R (R (R Z5407 u22 22) u86 86) u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6068 u70 70),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1418 u20 20),(R Z7588 u98 98),(R Z1418 u20 20),(R Z1418 u20 20)⟩,Z3071,(R (R (R Z4300 u22 22) u86 86) u112 112)⟩,⟨⟨(R Z481 u42 42),Z6448,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1813,Z3328,(R Z4910 u78 78)⟩,⟨⟨(R u79 Z790 79),(R Z6818 u92 92),(R u79 Z790 79),(R u79 Z790 79)⟩,(R (R Z2478 u40 40) u46 46),Z3617,(R (R Z5144 u78 78) u112 112)⟩,⟨⟨Z1236,(R Z7125 u74 74),Z1236,Z1236⟩,(R u113 Z2739 113),Z3868,(R Z5573 u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z6136 u74 74),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1507,(R (R Z7651 u92 92) u98 98),Z1507,Z1507⟩,Z3124,Z4548⟩,⟨⟨Z562,Z6510,Z562,Z562⟩,(R Z2001 u40 40),Z3412,(R (R (R Z4951 u22 22) u86 86) u126 126)⟩,⟨⟨(R u84 Z904 84),(R (R Z6892 u70 70) u74 74),(R u84 Z904 84),(R u84 Z904 84)⟩,(R u113 Z2534 113),Z3663,(R (R Z5334 u22 22) u86 86)⟩,⟨⟨Z1291,(R Z7190 u92 92),Z1291,Z1291⟩,(R u127 Z2852 127),(R Z4012 u36 36),(R Z5748 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5958 u74 74),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1323,Z7247,Z1323,Z1323⟩,(R u113 Z2956 113),Z4112⟩,⟨⟨(R u15 Z318 15),Z6224,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1606,(R u127 Z3251 127),(R Z4704 u109 109)⟩,⟨⟨Z677,Z6670,Z677,Z677⟩,(R u110 (R u106 Z2168 106) 110),Z3496,(R Z5015 u36 36)⟩,⟨⟨(R u88 (R u84 Z1009 84) 88),(R Z7047 u74 74),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,(R u49 Z2597 49),Z3763,(R (R Z5370 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6018,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1390 u92 92),(R Z7361 u98 98),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u63 Z3036 63),(R (R Z4260 u22 22) u86 86)⟩,⟨⟨(R u1 Z411 1),(R Z6288 u118 118),(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1735 u36 36) u38 38),(R u63 Z3273 63),(R (R Z4793 u22 22) u86 86)⟩,⟨⟨(R u79 Z757 79),(R Z6752 u92 92),(R u79 Z757 79),(R u79 Z757 79)⟩,(R u44 (R (R Z2263 u36 36) u42 42) 44),Z3572,Z5054⟩,⟨⟨(R Z1153 u24 24),(R Z7104 u74 74),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R (R Z2670 u20 20) u36 36),Z3831,(R (R (R (R Z5414 u22 22) u86 86) u112 112) u126 126)⟩⟩,⟨⟨⟨Z141,(R (R Z6094 u70 70) u118 118),Z141,Z141⟩,⟨Z1470,(R Z7632 u118 118),Z1470,Z1470⟩,(R u44 Z3087 44),(R (R (R Z4310 u22 22) u86 86) u126 126)⟩,⟨⟨(R u15 Z513 15),(R (R Z6454 u92 92) u98 98),(R u15 Z513 15),(R u15 Z513 15)⟩,(R u104 Z1850 104),Z3355,(R (R Z4937 u22 22) u86 86)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6826 u92 92),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R u49 Z2515 49),Z3632,(R (R Z5314 u22 22) u86 86)⟩,⟨⟨Z1260,(R (R Z7134 u74 74) u98 98),Z1260,Z1260⟩,Z2764,Z3879,Z5606⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z6160 u74 74),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1516,(R Z7688 u98 98),Z1516,Z1516⟩,(R u63 Z3137 63),(R (R Z4576 u36 36) u112 112)⟩,⟨⟨Z576,(R (R Z6538 u98 98) u101 101),Z576,Z576⟩,(R u104 (R u102 Z2057 102) 104),Z3420,(R Z4969 u36 36)⟩,⟨⟨Z934,(R Z6911 u70 70),Z934,Z934⟩,(R u113 Z2540 113),Z3686,(R (R Z5338 u22 22) u86 86)⟩,⟨⟨Z1295,Z7216,Z1295,Z1295⟩,Z2870,Z4044,(R (R Z5784 u36 36) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5966,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1340 u74 74) u92 92),(R (R Z7255 u98 98) u118 118),(R (R Z1340 u74 74) u92 92),(R (R Z1340 u74 74) u92 92)⟩,(R Z2989 u42 42),(R Z4136 u78 78)⟩,⟨⟨(R u79 Z343 79),Z6242,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u88 Z1646 88),(R u127 Z3257 127),(R (R Z4720 u112 112) u126 126)⟩,⟨⟨(R Z695 u46 46),Z6708,(R Z695 u46 46),(R Z695 u46 46)⟩,(R u44 Z2192 44),Z3506,(R (R Z5020 u36 36) u126 126)⟩,⟨⟨Z1023,(R (R Z7056 u74 74) u92 92),Z1023,Z1023⟩,(R u49 Z2610 49),Z3773,(R (R (R (R Z5378 u22 22) u36 36) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z6030 u70 70) u74 74),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1398,(R Z7567 u92 92),Z1398,Z1398⟩,(R u127 Z3049 127),(R (R Z4267 u22 22) u86 86)⟩,⟨⟨(R u1 Z426 1),(R Z6310 u98 98),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1782,Z3317,Z4827⟩,⟨⟨(R u15 Z761 15),(R Z6762 u118 118),(R u15 Z761 15),(R u15 Z761 15)⟩,(R Z2319 u46 46),Z3585,(R (R (R Z5076 u22 22) u78 78) u86 86)⟩,⟨⟨(R u88 (R u84 Z1213 84) 88),(R (R Z7109 u74 74) u92 92),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,(R u84 Z2688 84),Z3847,Z5510⟩⟩,⟨⟨⟨(R u84 Z175 84),(R Z6118 u74 74),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1480,(R Z7640 u92 92),Z1480,Z1480⟩,Z3099,(R Z4356 u112 112)⟩,⟨⟨(R u15 Z524 15),(R Z6470 u92 92),(R u15 Z524 15),(R u15 Z524 15)⟩,(R (R Z1868 u98 98) u108 108),Z3375,(R (R Z4941 u22 22) u86 86)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6836,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R u113 Z2526 113),Z3639,(R (R Z5321 u22 22) u86 86)⟩,⟨⟨Z1282,(R (R Z7146 u74 74) u101 101),Z1282,Z1282⟩,(R u63 Z2814 63),Z3885,(R Z5647 u112 112)⟩⟩,⟨⟨⟨Z258,Z6170,Z258,Z258⟩,⟨(R (R (R Z1550 u78 78) u86 86) u126 126),(R Z7706 u101 101),(R (R (R Z1550 u78 78) u86 86) u126 126),(R (R (R Z1550 u78 78) u86 86) u126 126)⟩,Z3182,Z4628⟩,⟨⟨(R u44 Z581 44),(R Z6558 u98 98),(R u44 Z581 44),(R u44 Z581 44)⟩,(R u104 (R u102 Z2069 102) 104),Z3456,Z4980⟩,⟨⟨(R u84 Z948 84),(R (R Z6973 u70 70) u92 92),(R u84 Z948 84),(R u84 Z948 84)⟩,(R u49 Z2545 49),Z3703,(R (R (R Z5342 u22 22) u36 36) u86 86)⟩,⟨⟨Z1299,Z7226,Z1299,Z1299⟩,Z2912,(R (R Z4058 u22 22) u86 86),(R (R Z5853 u109 109) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5864 u109 109) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1304,(R Z7235 u92 92),Z1304,Z1304⟩,(R u49 Z2929 49),(R Z4084 u36 36)⟩,⟨⟨Z300,(R Z6188 u92 92),Z300,Z300⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z7733 u98 98) u101 101),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u63 Z3240 63),(R Z4648 u126 126)⟩,⟨⟨(R (R (R Z615 u74 74) u92 92) u108 108),Z6580,(R (R (R Z615 u74 74) u92 92) u108 108),(R (R (R Z615 u74 74) u92 92) u108 108)⟩,Z2096,Z3465,Z4989⟩,⟨⟨(R u88 (R u84 Z997 84) 88),(R (R Z6995 u70 70) u98 98),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,(R u49 Z2550 49),Z3735,(R (R (R Z5351 u22 22) u86 86) u126 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5982 u92 92),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1351,Z7291,Z1351,Z1351⟩,(R u106 Z3011 106),(R Z4180 u78 78)⟩,⟨⟨Z354,(R Z6256 u98 98),Z354,Z354⟩,(R u49 (R u1 Z1675 1) 49),(R u63 Z3266 63),(R (R Z4735 u22 22) u86 86)⟩,⟨⟨(R u79 Z745 79),(R (R Z6721 u70 70) u98 98),(R u79 Z745 79),(R u79 Z745 79)⟩,(R Z2238 u108 108),Z3536,(R Z5043 u112 112)⟩,⟨⟨Z1063,(R (R Z7072 u74 74) u98 98),Z1063,Z1063⟩,(R u113 Z2635 113),Z3810,(R (R (R Z5404 u22 22) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z6056 u70 70) u92 92),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1407,(R Z7577 u92 92),Z1407,Z1407⟩,(R u127 Z3061 127),(R (R Z4292 u22 22) u86 86)⟩,⟨⟨Z470,Z6416,Z470,Z470⟩,(R Z1789 u36 36),Z3324,Z4892⟩,⟨⟨(R u15 Z766 15),(R Z6808 u98 98),(R u15 Z766 15),(R u15 Z766 15)⟩,(R u63 (R u15 Z2421 15) 63),Z3613,(R (R (R Z5085 u22 22) u78 78) u86 86)⟩,⟨⟨(R u88 (R u84 Z1227 84) 88),(R (R Z7117 u74 74) u92 92),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,(R u49 Z2706 49),Z3861,(R Z5545 u36 36)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z6126 u74 74),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1500,(R (R Z7646 u92 92) u98 98),Z1500,Z1500⟩,(R (R Z3121 u92 92) u108 108),(R Z4456 u112 112)⟩,⟨⟨(R u79 Z551 79),(R Z6490 u92 92),(R u79 Z551 79),(R u79 Z551 79)⟩,Z1977,Z3395,(R (R (R Z4948 u22 22) u86 86) u112 112)⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R (R Z6884 u70 70) u74 74),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,(R u113 Z2531 113),Z3649,(R (R Z5328 u22 22) u86 86)⟩,⟨⟨Z1288,Z7179,Z1288,Z1288⟩,(R u127 Z2847 127),(R Z3980 u78 78),(R Z5728 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5890,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1308,Z7239,Z1308,Z1308⟩,(R u113 Z2946 113),(R Z4104 u109 109)⟩,⟨⟨(R u15 Z309 15),Z6200,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z7768 u98 98) u118 118),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u127 Z3248 127),(R Z4692 u126 126)⟩,⟨⟨(R u15 Z621 15),(R Z6620 u101 101),(R u15 Z621 15),(R u15 Z621 15)⟩,(R Z2108 u42 42),Z3491,(R Z5008 u112 112)⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),(R Z7042 u74 74),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,(R (R Z2593 u98 98) u118 118),Z3759,(R (R (R Z5362 u22 22) u86 86) u126 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5992 u98 98),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1382,(R (R Z7333 u92 92) u98 98),Z1382,Z1382⟩,(R u63 Z3024 63),(R (R Z4257 u22 22) u86 86)⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z6272,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,(R u113 (R u65 Z1705 65) 113),(R u63 Z3270 63),Z4749⟩,⟨⟨(R u79 Z751 79),(R Z6737 u74 74),(R u79 Z751 79),(R u79 Z751 79)⟩,(R u44 Z2249 44),Z3553,(R Z5049 u109 109)⟩,⟨⟨Z1129,(R (R Z7097 u74 74) u98 98),Z1129,Z1129⟩,Z2652,Z3828,(R (R (R (R Z5408 u22 22) u86 86) u109 109) u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6078 u70 70),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1420 u20 20),(R Z7591 u98 98),(R Z1420 u20 20),(R Z1420 u20 20)⟩,(R u44 Z3079 44),(R (R Z4302 u22 22) u86 86)⟩,⟨⟨(R Z483 u42 42),(R Z6450 u92 92),(R Z483 u42 42),(R Z483 u42 42)⟩,Z1814,Z3351,(R Z4915 u78 78)⟩,⟨⟨Z811,(R (R Z6819 u92 92) u98 98),Z811,Z811⟩,(R u49 Z2509 49),Z3618,(R (R Z5179 u78 78) u112 112)⟩,⟨⟨Z1247,(R Z7127 u74 74),Z1247,Z1247⟩,(R u113 Z2744 113),Z3873,Z5600⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z6140 u74 74) u101 101),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1510,(R (R Z7652 u92 92) u101 101),Z1510,Z1510⟩,(R u63 Z3127 63),(R Z4560 u36 36)⟩,⟨⟨Z565,Z6522,Z565,Z565⟩,(R Z2002 u40 40),Z3413,Z4958⟩,⟨⟨(R u84 Z905 84),(R (R Z6895 u70 70) u74 74),(R u84 Z905 84),(R u84 Z905 84)⟩,(R u113 Z2535 113),Z3670,(R (R (R Z5335 u22 22) u86 86) u109 109)⟩,⟨⟨Z1292,Z7193,Z1292,Z1292⟩,Z2855,Z4020,Z5750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5960 u74 74),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1332,(R Z7248 u98 98),Z1332,Z1332⟩,(R u113 Z2958 113),Z4116⟩,⟨⟨(R u15 Z320 15),(R Z6226 u118 118),(R u15 Z320 15),(R u15 Z320 15)⟩,Z1629,(R u127 Z3252 127),(R Z4712 u112 112)⟩,⟨⟨Z682,Z6672,Z682,Z682⟩,(R (R u106 (R (R Z2186 u74 74) u98 98) 106) u108 108),Z3498,(R (R Z5016 u36 36) u109 109)⟩,⟨⟨(R u84 Z1012 84),(R Z7050 u74 74),(R u84 Z1012 84),(R u84 Z1012 84)⟩,(R u49 Z2598 49),Z3764,(R (R Z5371 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R (R Z87 u70 70) u74 74) u98 98),Z6020,(R (R (R Z87 u70 70) u74 74) u98 98),(R (R (R Z87 u70 70) u74 74) u98 98)⟩,⟨(R Z1392 u92 92),(R (R Z7424 u92 92) u98 98),(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u63 Z3037 63),(R (R Z4262 u22 22) u86 86)⟩,⟨⟨(R u1 Z414 1),Z6290,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1736 u36 36) u42 42),(R u63 Z3274 63),(R (R (R Z4795 u22 22) u86 86) u112 112)⟩,⟨⟨Z758,Z6753,Z758,Z758⟩,(R u44 (R (R Z2266 u36 36) u42 42) 44),Z3575,(R Z5055 u126 126)⟩,⟨⟨(R Z1154 u24 24),(R Z7106 u74 74),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R (R Z2671 u20 20) u36 36),Z3832,(R (R Z5415 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z6104 u74 74),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1471,(R (R Z7633 u92 92) u98 98),Z1471,Z1471⟩,(R u44 Z3088 44),(R Z4332 u36 36)⟩,⟨⟨(R u15 Z517 15),(R (R Z6456 u92 92) u98 98),(R u15 Z517 15),(R u15 Z517 15)⟩,(R u104 Z1851 104),Z3357,(R (R Z4938 u22 22) u86 86)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z6827 u92 92) u118 118),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u49 Z2518 49),Z3633,(R (R Z5315 u22 22) u86 86)⟩,⟨⟨Z1262,(R (R (R Z7135 u74 74) u98 98) u118 118),Z1262,Z1262⟩,(R (R Z2776 u22 22) u38 38),Z3880,Z5630⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z6164 u74 74) u118 118),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1519,(R Z7691 u98 98),Z1519,Z1519⟩,(R u127 Z3163 127),(R Z4580 u36 36)⟩,⟨⟨Z577,(R (R Z6540 u98 98) u101 101),Z577,Z577⟩,(R u104 (R u102 Z2059 102) 104),Z3451,Z4973⟩,⟨⟨Z937,(R (R Z6961 u70 70) u98 98),Z937,Z937⟩,(R u49 Z2542 49),Z3688,(R (R (R Z5339 u22 22) u86 86) u126 126)⟩,⟨⟨Z1296,(R Z7217 u98 98),Z1296,Z1296⟩,(R (R Z2883 u24 24) u40 40),(R Z4048 u126 126),(R Z5824 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5968,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1341,(R Z7256 u98 98),Z1341,Z1341⟩,(R Z2990 u42 42),(R (R Z4152 u36 36) u78 78)⟩,⟨⟨(R u79 Z344 79),Z6244,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u88 Z1647 88),(R u127 Z3258 127),Z4724⟩,⟨⟨(R u15 Z741 15),(R (R Z6713 u70 70) u74 74),(R u15 Z741 15),(R u15 Z741 15)⟩,(R u44 Z2193 44),Z3517,Z5030⟩,⟨⟨Z1038,(R Z7057 u74 74),Z1038,Z1038⟩,(R u113 Z2621 113),Z3774,(R (R (R Z5379 u22 22) u36 36) u86 86)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6032 u70 70) u74 74),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1400,(R (R Z7568 u92 92) u98 98),Z1400,Z1400⟩,(R u127 Z3050 127),(R (R Z4270 u22 22) u86 86)⟩,⟨⟨(R u65 Z446 65),(R Z6404 u92 92),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1783,Z3318,Z4836⟩,⟨⟨(R u15 Z762 15),(R Z6767 u92 92),(R u15 Z762 15),(R u15 Z762 15)⟩,Z2401,Z3589,(R (R (R Z5077 u22 22) u78 78) u86 86)⟩,⟨⟨(R u88 (R u84 Z1214 84) 88),(R (R (R Z7110 u74 74) u92 92) u101 101),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,Z2690,Z3848,(R Z5511 u36 36)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z6120 u74 74),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1481,(R (R Z7641 u92 92) u118 118),Z1481,Z1481⟩,Z3108,Z4364⟩,⟨⟨(R u15 Z531 15),(R Z6472 u92 92),(R u15 Z531 15),(R u15 Z531 15)⟩,Z1885,Z3378,(R (R (R Z4942 u22 22) u36 36) u86 86)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6837 u118 118),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R u113 Z2527 113),Z3641,(R (R (R Z5323 u22 22) u86 86) u112 112)⟩,⟨⟨Z1283,(R Z7171 u74 74),Z1283,Z1283⟩,(R u63 Z2815 63),Z3886,(R Z5648 u112 112)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),Z6172,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u126 126),Z7720,(R (R (R Z1551 u78 78) u86 86) u126 126),(R (R (R Z1551 u78 78) u86 86) u126 126)⟩,Z3195,(R Z4632 u109 109)⟩,⟨⟨(R u44 Z585 44),(R Z6560 u98 98),(R u44 Z585 44),(R u44 Z585 44)⟩,(R u104 (R u102 Z2072 102) 104),Z3458,Z4983⟩,⟨⟨(R u84 Z950 84),(R (R Z6976 u70 70) u92 92),(R u84 Z950 84),(R u84 Z950 84)⟩,(R u49 Z2546 49),Z3726,(R (R Z5346 u22 22) u86 86)⟩,⟨⟨Z1300,(R Z7227 u92 92),Z1300,Z1300⟩,(R u49 Z2920 49),(R (R Z4059 u22 22) u86 86),(R Z5855 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5869 u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1305,(R (R Z7236 u92 92) u118 118),Z1305,Z1305⟩,(R u49 Z2932 49),Z4092⟩,⟨⟨(R u15 Z302 15),(R Z6194 u98 98),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7756 u98 98),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u63 Z3241 63),(R Z4676 u109 109)⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z6592,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,Z2099,Z3467,Z4996⟩,⟨⟨(R u84 Z999 84),(R Z7037 u74 74),(R u84 Z999 84),(R u84 Z999 84)⟩,(R u49 Z2551 49),Z3739,(R (R Z5352 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5984 u92 92),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1356,(R Z7292 u118 118),Z1356,Z1356⟩,(R Z3013 u126 126),(R Z4184 u78 78)⟩,⟨⟨Z364,Z6260,Z364,Z364⟩,(R u49 (R u1 Z1678 1) 49),(R u63 Z3267 63),Z4738⟩,⟨⟨(R u79 Z746 79),(R Z6731 u74 74),(R u79 Z746 79),(R u79 Z746 79)⟩,(R Z2240 u108 108),Z3539,Z5045⟩,⟨⟨Z1065,(R Z7073 u74 74),Z1065,Z1065⟩,(R u113 Z2636 113),Z3813,(R (R Z5405 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6058 u70 70),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1410,Z7585,Z1410,Z1410⟩,(R u127 Z3062 127),(R (R (R Z4294 u22 22) u86 86) u109 109)⟩,⟨⟨Z471,Z6438,Z471,Z471⟩,Z1796,Z3325,(R Z4899 u112 112)⟩,⟨⟨(R u15 Z767 15),Z6812,(R u15 Z767 15),(R u15 Z767 15)⟩,(R u127 (R u79 Z2446 79) 127),Z3614,(R (R (R Z5086 u22 22) u78 78) u86 86)⟩,⟨⟨(R u88 (R Z1232 u86 86) 88),(R (R Z7118 u74 74) u98 98),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,(R u49 Z2707 49),Z3864,(R (R Z5547 u36 36) u112 112)⟩⟩,⟨⟨⟨Z189,(R (R Z6130 u74 74) u98 98),Z189,Z189⟩,⟨Z1503,(R (R Z7649 u92 92) u98 98),Z1503,Z1503⟩,(R (R Z3122 u92 92) u108 108),Z4460⟩,⟨⟨(R u79 Z555 79),(R Z6492 u92 92),(R u79 Z555 79),(R u79 Z555 79)⟩,Z1989,Z3397,(R (R Z4949 u22 22) u86 86)⟩,⟨⟨(R Z888 u20 20),(R (R (R Z6889 u70 70) u74 74) u92 92),(R Z888 u20 20),(R Z888 u20 20)⟩,(R u113 Z2532 113),Z3651,(R (R Z5329 u22 22) u86 86)⟩,⟨⟨Z1289,Z7182,Z1289,Z1289⟩,(R u127 Z2849 127),(R (R Z3986 u22 22) u86 86),Z5730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5915 u98 98),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1319,Z7245,Z1319,Z1319⟩,(R u113 Z2947 113),(R Z4108 u112 112)⟩,⟨⟨(R u15 Z315 15),Z6212,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7852 u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u127 Z3249 127),(R (R Z4696 u109 109) u112 112)⟩,⟨⟨(R u15 Z622 15),Z6662,(R u15 Z622 15),(R u15 Z622 15)⟩,(R u106 Z2112 106),Z3493,Z5009⟩,⟨⟨(R u84 Z1006 84),(R (R Z7043 u74 74) u98 98),(R u84 Z1006 84),(R u84 Z1006 84)⟩,Z2594,Z3761,(R (R (R Z5363 u22 22) u36 36) u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5996,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1388 u92 92),Z7350,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u63 Z3025 63),(R (R Z4258 u22 22) u86 86)⟩,⟨⟨Z406,Z6282,Z406,Z406⟩,(R (R (R Z1733 u36 36) u38 38) u42 42),(R u63 Z3271 63),(R (R Z4785 u22 22) u86 86)⟩,⟨⟨(R u79 Z752 79),(R (R Z6738 u74 74) u98 98),(R u79 Z752 79),(R u79 Z752 79)⟩,(R u44 Z2252 44),Z3559,(R Z5052 u112 112)⟩,⟨⟨Z1141,(R Z7098 u74 74),Z1141,Z1141⟩,(R Z2668 u36 36),Z3829,(R (R (R Z5412 u22 22) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6090 u70 70),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1447,(R Z7596 u98 98),Z1447,Z1447⟩,(R u44 Z3085 44),(R (R Z4305 u22 22) u86 86)⟩,⟨⟨(R Z484 u42 42),(R Z6452 u92 92),(R Z484 u42 42),(R Z484 u42 42)⟩,Z1815,Z3352,(R (R Z4917 u78 78) u112 112)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6820 u92 92),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R u49 Z2511 49),Z3619,(R Z5181 u78 78)⟩,⟨⟨Z1254,(R (R Z7128 u74 74) u98 98),Z1254,Z1254⟩,(R (R Z2750 u101 101) u118 118),Z3874,(R Z5604 u112 112)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z6148 u74 74),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1512,(R (R Z7661 u92 92) u101 101),Z1512,Z1512⟩,(R u63 Z3128 63),(R Z4568 u36 36)⟩,⟨⟨Z567,(R Z6534 u98 98),Z567,Z567⟩,(R u104 Z2010 104),Z3417,Z4966⟩,⟨⟨(R Z915 u86 86),(R (R Z6907 u70 70) u98 98),(R Z915 u86 86),(R Z915 u86 86)⟩,(R u113 Z2537 113),Z3680,(R (R (R Z5336 u22 22) u86 86) u112 112)⟩,⟨⟨Z1293,Z7196,Z1293,Z1293⟩,Z2859,(R Z4032 u109 109),(R Z5762 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5962,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1335 u74 74) u92 92),(R Z7251 u98 98),(R (R Z1335 u74 74) u92 92),(R (R Z1335 u74 74) u92 92)⟩,Z2965,(R Z4120 u126 126)⟩,⟨⟨(R u79 Z340 79),Z6230,(R u79 Z340 79),(R u79 Z340 79)⟩,(R Z1630 u24 24),(R u127 Z3253 127),(R Z4713 u112 112)⟩,⟨⟨Z688,(R Z6702 u118 118),Z688,Z688⟩,Z2189,Z3501,(R (R Z5017 u36 36) u112 112)⟩,⟨⟨(R u88 (R u84 Z1015 84) 88),(R (R Z7051 u74 74) u118 118),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,(R u49 Z2608 49),Z3765,(R (R (R Z5372 u22 22) u86 86) u126 126)⟩⟩,⟨⟨⟨Z88,Z6026,Z88,Z88⟩,⟨Z1395,(R Z7425 u92 92),Z1395,Z1395⟩,Z3042,(R (R Z4263 u22 22) u86 86)⟩,⟨⟨(R u1 Z415 1),Z6292,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R Z1737 u38 38) u42 42),(R u127 Z3295 127),(R (R Z4796 u22 22) u86 86)⟩,⟨⟨(R u15 Z759 15),(R Z6754 u98 98),(R u15 Z759 15),(R u15 Z759 15)⟩,Z2313,Z3578,(R (R (R Z5074 u22 22) u78 78) u86 86)⟩,⟨⟨(R u88 Z1156 88),(R (R Z7107 u74 74) u92 92),(R u88 Z1156 88),(R u88 Z1156 88)⟩,(R (R Z2673 u20 20) u36 36),Z3842,(R (R (R Z5416 u22 22) u86 86) u126 126)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z6106 u74 74),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1478,(R Z7634 u92 92),Z1478,Z1478⟩,(R u44 Z3091 44),Z4340⟩,⟨⟨(R u15 Z518 15),(R Z6460 u92 92),(R u15 Z518 15),(R u15 Z518 15)⟩,Z1854,Z3359,(R (R Z4939 u22 22) u86 86)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z6828 u92 92),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,(R u49 Z2524 49),Z3635,(R (R Z5316 u22 22) u86 86)⟩,⟨⟨Z1264,(R (R Z7136 u74 74) u98 98),Z1264,Z1264⟩,(R (R Z2778 u22 22) u38 38),Z3881,(R Z5639 u112 112)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z6166 u74 74),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1527,(R Z7694 u98 98),Z1527,Z1527⟩,(R u127 Z3165 127),(R Z4584 u36 36)⟩,⟨⟨Z579,(R Z6546 u98 98),Z579,Z579⟩,(R u104 (R u102 Z2060 102) 104),Z3452,(R Z4975 u112 112)⟩,⟨⟨(R Z940 u20 20),(R Z6970 u70 70),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u49 Z2543 49),Z3697,(R (R Z5340 u22 22) u86 86)⟩,⟨⟨Z1297,Z7218,Z1297,Z1297⟩,(R (R Z2884 u24 24) u40 40),(R Z4052 u78 78),Z5826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5978,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1343,(R Z7263 u118 118),Z1343,Z1343⟩,(R u106 Z2994 106),(R Z4160 u78 78)⟩,⟨⟨(R u79 Z346 79),(R Z6246 u92 92),(R u79 Z346 79),(R u79 Z346 79)⟩,(R Z1655 u92 92),(R u127 Z3259 127),(R Z4728 u126 126)⟩,⟨⟨(R u79 Z742 79),(R Z6714 u70 70),(R u79 Z742 79),(R u79 Z742 79)⟩,(R u44 Z2198 44),Z3519,(R Z5032 u112 112)⟩,⟨⟨(R Z1045 u22 22),(R (R Z7058 u74 74) u98 98),(R Z1045 u22 22),(R Z1045 u22 22)⟩,(R u113 Z2622 113),Z3794,(R (R (R Z5380 u22 22) u36 36) u86 86)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6034 u70 70),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1401,(R Z7569 u92 92),Z1401,Z1401⟩,(R u127 Z3051 127),(R (R Z4272 u22 22) u86 86)⟩,⟨⟨(R u65 Z449 65),Z6406,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1785,Z3319,(R Z4855 u112 112)⟩,⟨⟨(R u15 Z763 15),(R Z6781 u92 92),(R u15 Z763 15),(R u15 Z763 15)⟩,(R u63 (R u15 Z2411 15) 63),Z3591,(R (R (R (R Z5078 u22 22) u36 36) u78 78) u86 86)⟩,⟨⟨(R u88 (R u84 Z1215 84) 88),(R (R Z7112 u74 74) u92 92),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,(R u84 Z2693 84),Z3854,Z5519⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z6121 u74 74) u92 92),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1494,(R Z7642 u92 92),Z1494,Z1494⟩,(R Z3118 u108 108),(R Z4420 u126 126)⟩,⟨⟨(R u79 Z544 79),(R Z6482 u92 92),(R u79 Z544 79),(R u79 Z544 79)⟩,Z1886,Z3380,(R (R Z4944 u22 22) u86 86)⟩,⟨⟨Z864,Z6838,Z864,Z864⟩,(R u113 Z2528 113),Z3642,(R (R Z5324 u22 22) u86 86)⟩,⟨⟨Z1285,(R (R Z7172 u74 74) u118 118),Z1285,Z1285⟩,(R u63 Z2824 63),(R (R Z3911 u22 22) u86 86),Z5650⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),Z6174,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u126 126),(R Z7721 u118 118),(R (R (R Z1552 u78 78) u86 86) u126 126),(R (R (R Z1552 u78 78) u86 86) u126 126)⟩,(R Z3200 u46 46),(R Z4636 u112 112)⟩,⟨⟨(R (R Z612 u74 74) u92 92),(R (R Z6562 u98 98) u118 118),(R (R Z612 u74 74) u92 92),(R (R Z612 u74 74) u92 92)⟩,(R (R u104 Z2081 104) u112 112),Z3460,Z4985⟩,⟨⟨(R u84 Z951 84),(R Z6983 u70 70),(R u84 Z951 84),(R u84 Z951 84)⟩,(R u49 Z2547 49),Z3729,(R (R (R Z5348 u22 22) u86 86) u112 112)⟩,⟨⟨Z1301,(R (R Z7228 u92 92) u98 98),Z1301,Z1301⟩,(R u49 Z2921 49),Z4064,(R Z5858 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15546 ok15546)
