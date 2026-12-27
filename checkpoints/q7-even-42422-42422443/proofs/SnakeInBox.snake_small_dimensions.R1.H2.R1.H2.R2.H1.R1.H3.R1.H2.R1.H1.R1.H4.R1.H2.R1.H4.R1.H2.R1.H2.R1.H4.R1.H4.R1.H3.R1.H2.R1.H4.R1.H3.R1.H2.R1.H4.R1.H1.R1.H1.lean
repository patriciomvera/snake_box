import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s35800 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408225) (lf 9002857874867945439268) (lf 57349)) (node (lf 25841409253391) (lf 8043618164838932889616) (lf 25841409253391) (lf 25841409253391)) (node (lf 12470512451469747699730) (lf 123158187999296) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16980549861) (lf 891820484734795844) (lf 16980549861) (lf 16980549861))) (node (node (lf 7453250302387237781643) (lf 9663963152) (lf 990883183661350950) (lf 7453250302387237781643)) (node (lf 135802102669491) (lf 1135017065582231580) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101305051) (lf 9298276037806919712880) (lf 15101305051) (lf 15101305051)) (node (lf 139105067245789) (lf 127558315901020) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12416458889) (lf 105564055535668) (lf 9002902918560800620594) (lf 12416458889)) (node (lf 138551351550138) (lf 16912449576) (lf 138551351550138) (lf 138551351550138)) (node (lf 1892455) (lf 127552744841228) (lf 1892455) (lf 1892455)) (node (lf 17248821441) (lf 8117396129536604045320) (lf 17248821441) (lf 17248821441))) (node (node (lf 29139809902597) (lf 14362001475) (lf 1044950574888009788) (lf 29139809902597)) (node (lf 8486466157489704943750) (lf 1135017065582231604) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211023) (lf 1099000915765919782) (lf 7584211023) (lf 7584211023)) (node (lf 3424565) (lf 1044938477038698508) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630585349) (lf 3375473) (lf 1044946175230820388) (lf 4630585349)) (node (lf 12953444497) (lf 8265123208911926280208) (lf 12953444497) (lf 12953444497)) (node (lf 48934106587207) (lf 117661166649416) (lf 48934106587207) (lf 48934106587207)) (node (lf 2039929) (lf 1062957271447494724) (lf 2039929) (lf 2039929))) (node (node (lf 3154239495) (lf 107214597963804) (lf 7748461266753439596586) (lf 3154239495)) (node (lf 66524816023607) (lf 1117012562409111580) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555800609) (lf 1004406080123928584) (lf 53332555800609) (lf 53332555800609)) (node (lf 9445872513899808129212) (lf 6936606350433440595976) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10478020867438799962124) (lf 12215148598) (lf 1044938479991488568) (lf 10478020867438799962124)) (node (lf 11806492703664705601568) (lf 1008901980485484590) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 136904835915977) (lf 846766896274964516) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326217) (lf 8707754990291166740488) (lf 3326217) (lf 3326217))) (node (node (lf 88859811084653856798556166) (lf 1117005968225271886) (lf 7748542345840383574084) (lf 88859811084653856798556166)) (node (lf 1044945627757707400) (lf 1135030259721961524) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 202317723713644) (lf 860288695843356722) (lf 202317723713644) (lf 202317723713644)) (node (lf 3473729) (lf 1044956069225005068) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11208417415) (lf 3449251) (lf 7231889380094826070054) (lf 11208417415)) (node (lf 92487031319406406334308386) (lf 102258474123292) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 66526963769417) (lf 119860592590926) (lf 66526963769417) (lf 66526963769417)) (node (lf 1121531563521933496) (lf 945866978798223434) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1224996691971784712) (lf 138549404860444) (lf 9002902914162754109482) (lf 1224996691971784712)) (node (lf 67623924949035) (lf 123151745187880) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925349) (lf 1062924286098661384) (lf 1925349) (lf 1925349)) (node (lf 2105567) (lf 6272640657369000624136) (lf 2105567) (lf 2105567))) (node (node (lf 1269911) (lf 13087752250) (lf 1044946176572997688) (lf 1269911)) (node (lf 1663171) (lf 131953073193006) (lf 1663171) (lf 1663171)) (node (lf 8255266891) (lf 990896932388569124) (lf 8255266891) (lf 8255266891)) (node (lf 3522845) (lf 6936714439023520940044) (lf 3522845) (lf 3522845))) (node (node (lf 1333096278779002888) (lf 1117015863829921888) (lf 1062958370959065158) (lf 1333096278779002888)) (node (lf 1053962173196812426) (lf 136351656640566) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8255348851) (lf 846777891391242296) (lf 8255348851) (lf 8255348851)) (node (lf 3195211) (lf 7231889378995314442276) (lf 3195211) (lf 3195211)))) (node (node (node (lf 109960827576454) (lf 3441023) (lf 828753596807315494) (lf 109960827576454)) (node (lf 64325524332597) (lf 1008908577555300380) (lf 64325524332597) (lf 64325524332597)) (node (lf 120410684874907) (lf 138553498501216) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846119099) (lf 127557442461778) (lf 16846119099) (lf 16846119099))) (node (node (lf 1237015) (lf 131952334995496) (lf 7231970451485188653106) (lf 1237015)) (node (lf 9224227823600260169882) (lf 981890277923356712) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693637) (lf 846753702135431180) (lf 7315693637) (lf 7315693637)) (node (lf 8658067521) (lf 6789203534629336137736) (lf 8658067521) (lf 8658067521))) (node (node (lf 6510092321) (lf 1116998271643877440) (lf 882808886963765308) (lf 6510092321)) (node (lf 98531217785703672605851654) (lf 12482723892) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13429788193594314408036) (lf 860290894061338662) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3457321) (lf 6936741460621285212172) (lf 3457321) (lf 3457321))) (node (node (lf 1400997) (lf 819734300642836496) (lf 1098999263142838360) (lf 1400997)) (node (lf 13893181585) (lf 117660227125306) (lf 13893181585) (lf 13893181585)) (node (lf 9224480056519836713138) (lf 1098979471933562936) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3424599) (lf 7231952429390097743908) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 90119) (lf 3514795) (lf 882795692824231972) (lf 90119)) (node (lf 11142328850567594852366) (lf 9150449830861283524624) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16309248211) (lf 8265069192104676802624) (lf 16309248211) (lf 16309248211)) (node (lf 8121147447) (lf 945863679390810175) (lf 8121147447) (lf 8121147447))) (node (node (lf 9887580933094851559428) (lf 963877532305375248) (lf 1062977066549215270) (lf 9887580933094851559428)) (node (lf 100617327796375) (lf 15033171996) (lf 100617327796375) (lf 100617327796375)) (node (lf 138553499295962) (lf 15571083327) (lf 138553499295962) (lf 138553499295962)) (node (lf 141304224719085) (lf 129757942898796) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3959660571) (lf 117658683621428) (lf 127555294920754) (lf 3959660571)) (node (lf 516151) (lf 1008923970718318632) (lf 516151) (lf 516151)) (node (lf 16040927463) (lf 1098955282677751820) (lf 16040927463) (lf 16040927463)) (node (lf 3195139) (lf 7231970428395444469768) (lf 3195139) (lf 3195139))) (node (node (lf 10773348921001831055364) (lf 15033983072) (lf 1062952873400926268) (lf 10773348921001831055364)) (node (lf 48933166964745) (lf 15033172020) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175194347) (lf 882798991828877354) (lf 16175194347) (lf 16175194347)) (node (lf 3473719) (lf 7748515293456293724172) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1105927) (lf 3482023) (lf 990882084149723172) (lf 1105927)) (node (lf 1974417) (lf 102258474024988) (lf 1974417) (lf 1974417)) (node (lf 48934106488855) (lf 136352864600136) (lf 48934106488855) (lf 48934106488855)) (node (lf 113643749955258445950812216) (lf 909835982755938374) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 9731956871) (lf 286748) (lf 8707691958588081111082) (lf 9731956871)) (node (lf 66524279119913) (lf 1135043453861691420) (lf 66524279119913) (lf 66524279119913)) (node (lf 12987084341976450662432) (lf 891817738707189768) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1056879) (lf 9002641686692668473352) (lf 1056879) (lf 1056879))) (node (node (lf 270351) (lf 981884785264377910) (lf 7748515317645549535288) (lf 270351)) (node (lf 12953559201) (lf 102266258800686) (lf 12953559201) (lf 12953559201)) (node (lf 136905372803273) (lf 1004410480049553444) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326221) (lf 990866690986934280) (lf 3326221) (lf 3326221))) (node (node (lf 127005875298439) (lf 1008923977362178134) (lf 990899676335767620) (lf 127005875298439)) (node (lf 12175328519692063694914) (lf 105565330604086) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 132507192107241) (lf 882810542271004722) (lf 132507192107241) (lf 132507192107241)) (node (lf 3178821) (lf 6789149506826970382372) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122313) (lf 3187075) (lf 6936777503711955402790) (lf 1122313)) (node (lf 133603213631667) (lf 117653515960348) (lf 133603213631667) (lf 133603213631667)) (node (lf 1549304248956297288) (lf 138552290541646) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 8389615707) (lf 990902975072010314) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731940489) (lf 13086654504) (lf 127554758049834) (lf 9731940489)) (node (lf 103916399648923) (lf 12214255656) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925351) (lf 860277698176778252) (lf 1925351) (lf 1925351)) (node (lf 2056415) (lf 7231871349203642138632) (lf 2056415) (lf 2056415))) (node (node (lf 1237135) (lf 1080971125435793466) (lf 990893079266000952) (lf 1237135)) (node (lf 1459205866317692932) (lf 9150512897748741242926) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 15906726091) (lf 127554355453988) (lf 15906726091) (lf 15906726091)) (node (lf 3473695) (lf 7748371178268217606156) (lf 3473695) (lf 3473695))) (node (node (lf 10994520702000933650442) (lf 1117024659922944112) (lf 1099005865715728454) (lf 10994520702000933650442)) (node (lf 43435743043599) (lf 8855446061760190873654) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255332435) (lf 1004410481391730744) (lf 8255332435) (lf 8255332435)) (node (lf 3342667) (lf 765702102512386084) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2885787659) (lf 13086654499) (lf 9002839861568947552294) (lf 2885787659)) (node (lf 93091568025198314593337380) (lf 900825483422728220) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8191345281055680184474) (lf 9150548944137946316878) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732084797) (lf 1099000918718709842) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1237127) (lf 138551552344104) (lf 1044938479588835378) (lf 1237127)) (node (lf 68723839311931) (lf 13422362664) (lf 68723839311931) (lf 68723839311931)) (node (lf 6778560549) (lf 1004411577950584844) (lf 6778560549) (lf 6778560549)) (node (lf 8657969249) (lf 7748434226463977652232) (lf 8657969249) (lf 8657969249))) (node (node (lf 15100813457) (lf 963880282359513160) (lf 9002893916859104002108) (lf 15100813457)) (node (lf 127007486189767) (lf 900825483422728244) (lf 127007486189767) (lf 127007486189767)) (node (lf 1639378441600868452) (lf 1004410480183771174) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3309867) (lf 801717705391882252) (lf 3309867) (lf 3309867))) (node (node (lf 12684976293) (lf 981863889644093456) (lf 1099005867192123484) (lf 12684976293)) (node (lf 15101141137) (lf 9298140900131284402234) (lf 15101141137) (lf 15101141137)) (node (lf 68727597867061) (lf 1004410481660166204) (lf 68727597867061) (lf 68727597867061)) (node (lf 3293529) (lf 828752497295687716) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1138823) (lf 3309923) (lf 9002893903664964468772) (lf 1138823)) (node (lf 16040452267) (lf 117657408552976) (lf 16040452267) (lf 16040452267)) (node (lf 1810643) (lf 8265123235300205346880) (lf 1810643) (lf 1810643)) (node (lf 16712130775) (lf 107758515585092) (lf 16712130775) (lf 16712130775))) (node (node (lf 1206980094371930116) (lf 1008913528579162128) (lf 6936777505910978658346) (lf 1206980094371930116)) (node (lf 9076653869361651925142) (lf 1135020364117164060) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778327) (lf 738665112055087112) (lf 778327) (lf 778327)) (node (lf 141304224522429) (lf 134155988795487) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12550627467) (lf 123158389325876) (lf 1062977067354521650) (lf 12550627467)) (node (lf 1564855) (lf 1080987063388209192) (lf 1564855) (lf 1564855)) (node (lf 16040911047) (lf 1004393987374891044) (lf 16040911047) (lf 16040911047)) (node (lf 3293443) (lf 1044938476770263048) (lf 3293443) (lf 3293443))) (node (node (lf 1368103) (lf 16644333688) (lf 9003002003250161090620) (lf 1368103)) (node (lf 128106595147973) (lf 1008919572671742004) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943823) (lf 105014769680426) (lf 16040943823) (lf 16040943823)) (node (lf 3359035) (lf 8707745985290935238668) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764803079) (lf 3195253) (lf 1044956070835617828) (lf 4764803079)) (node (lf 30240126951443) (lf 117653515862044) (lf 30240126951443) (lf 30240126951443)) (node (lf 1108007568553951430) (lf 8265123239698251857992) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905775456441) (lf 990900776048754758) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11745222791) (lf 117660831105052) (lf 1044938479051964458) (lf 11745222791)) (node (lf 136902151184567) (lf 1008901980485435432) (lf 136902151184567) (lf 136902151184567)) (node (lf 1153045214564941984) (lf 1004418174752014344) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1007679) (lf 6936714436824497684488) (lf 1007679) (lf 1007679))) (node (node (lf 188431) (lf 1008913531129298998) (lf 8707746009480191049784) (lf 188431)) (node (lf 9445602264933595545760) (lf 8265006131814288850990) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1117020816129425608) (lf 909832139095752740) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3490065) (lf 1044956068956569608) (lf 3490065) (lf 3490065))) (node (node (lf 1035927981061849222) (lf 1135024764781297750) (lf 1044956072983101508) (lf 1035927981061849222)) (node (lf 99740291233317385788735498) (lf 9298023804341949300790) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177961) (lf 1004418177570586674) (lf 16175177961) (lf 16175177961)) (node (lf 3293509) (lf 7748380198661611896868) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9740061023700435124228) (lf 3416479) (lf 8117369124431514189862) (lf 9740061023700435124228)) (node (lf 133053390676130) (lf 138546787024924) (lf 133053390676130) (lf 133053390676130)) (node (lf 67626072694859) (lf 136353804124246) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980599027) (lf 127558315753546) (lf 16980599027) (lf 16980599027))) (node (node (lf 1187977) (lf 327715) (lf 7231952437086679138354) (lf 1187977)) (node (lf 102816351084699) (lf 864793387331960872) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990891) (lf 1004393985764278284) (lf 1990891) (lf 1990891)) (node (lf 2023615) (lf 8707610875103090622472) (lf 2023615) (lf 2023615))) (node (node (lf 1826959) (lf 12886237248) (lf 1044956072177795128) (lf 1826959)) (node (lf 15369576645) (lf 9150593962542034059310) (lf 15369576645) (lf 15369576645)) (node (lf 16846250187) (lf 1098983323445657636) (lf 16846250187) (lf 16846250187)) (node (lf 3195173) (lf 8707601870102859120652) (lf 3195173) (lf 3195173))) (node (node (lf 12550791339) (lf 79167521783824) (lf 1098989367538155594) (lf 12550791339)) (node (lf 16040714443) (lf 8265006138411358617658) (lf 16040714443) (lf 16040714443)) (node (lf 16846332147) (lf 122607895248952) (lf 16846332147) (lf 16846332147)) (node (lf 3490127) (lf 7231925407792333471780) (lf 3490127) (lf 3490127)))) (node (node (node (lf 10403029131) (lf 89619861667856) (lf 9002857875967457067046) (lf 10403029131)) (node (lf 1499191) (lf 1080969471201902620) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 8855446079352376918102) (lf 1810525) (lf 1810525)) (node (lf 68727329366077) (lf 15570034776) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14429642887) (lf 927848737299611694) (lf 882803389405626418) (lf 14429642887)) (node (lf 35738221977629) (lf 1117002666804314152) (lf 35738221977629) (lf 35738221977629)) (node (lf 15638241445) (lf 945832893937762316) (lf 15638241445) (lf 15638241445)) (node (lf 17249050865) (lf 8707664918298619166728) (lf 17249050865) (lf 17249050865))) (node (node (lf 319523) (lf 1117002669690388552) (lf 1044943977818144828) (lf 319523)) (node (lf 127008023109831) (lf 1008911876090232884) (lf 127008023109831) (lf 127008023109831)) (node (lf 139104396091621) (lf 990896932522786854) (lf 139104396091621) (lf 139104396091621)) (node (lf 3457327) (lf 7305739392490930634764) (lf 3457327) (lf 3457327))) (node (node (lf 1351821) (lf 8043564121643404345360) (lf 1351821) (lf 1351821)) (node (lf 131955221397648) (lf 7896107289032050409536) (lf 131955221397648) (lf 131955221397648)) (node (lf 13724936101522781798452) (lf 105015977639996) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3490139) (lf 9002839860469435924516) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1597579) (lf 3260781) (lf 1044943976207532068) (lf 1597579)) (node (lf 8781505959233624260750) (lf 136349106503696) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 2007261) (lf 9298167925027583557696) (lf 2007261) (lf 2007261)) (node (lf 16577781975) (lf 127556503724100) (lf 16577781975) (lf 16577781975))) (node (node (lf 1140973575) (lf 107214061027356) (lf 6936804527508742930474) (lf 1140973575)) (node (lf 35737953558581) (lf 1117010363385823260) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827031) (lf 860285394489851912) (lf 1827031) (lf 1827031)) (node (lf 139104127525053) (lf 6051162634893771505672) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 33537051025421) (lf 837769597188259894) (lf 7305757431078695960632) (lf 33537051025421)) (node (lf 70922862567481) (lf 1135043453861691432) (lf 70922862567481) (lf 70922862567481)) (node (lf 15503777959) (lf 860288694903832612) (lf 15503777959) (lf 15503777959)) (node (lf 3211529) (lf 1044942874816839688) (lf 3211529) (lf 3211529))) (node (node (lf 30239321546759) (lf 16912449603) (lf 7748524331441874059332) (lf 30239321546759)) (node (lf 128106595147913) (lf 1117010363385823284) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040714415) (lf 127556168007722) (lf 16040714415) (lf 16040714415)) (node (lf 3350935) (lf 9002956940865608237068) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 3252619) (lf 9003074047650059616292) (lf 11208302727)) (node (lf 32439284424723) (lf 138546786926620) (lf 32439284424723) (lf 32439284424723)) (node (lf 9076798001593970114710) (lf 9298167929425630068808) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956185273) (lf 127558315720774) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1187857) (lf 123158389325852) (lf 882798991359115306) (lf 1187857)) (node (lf 1531963) (lf 109955995041832) (lf 1531963) (lf 1531963)) (node (lf 942187) (lf 1004423672310235144) (lf 942187) (lf 942187)) (node (lf 115457138689183988937637950) (lf 8117306057544056471560) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1319063) (lf 1135007172595253302) (lf 1044943977549709368) (lf 1319063)) (node (lf 614467) (lf 113261375242286) (lf 614467) (lf 614467)) (node (lf 7449976939) (lf 1004418176631062564) (lf 7449976939) (lf 7449976939)) (node (lf 3391773) (lf 9003074032256896827400) (lf 3391773) (lf 3391773))) (node (node (lf 31338833174537) (lf 1117012567442522202) (lf 9003074065242245660740) (lf 31338833174537)) (node (lf 129207314768011) (lf 113261912113206) (lf 129207314768011) (lf 129207314768011)) (node (lf 17248952553) (lf 127556168073266) (lf 17248952553) (lf 17248952553)) (node (lf 3260743) (lf 8707610890496253411364) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9740205152083120300036) (lf 3539325) (lf 6936804525309719674918) (lf 9740205152083120300036)) (node (lf 33538661834789) (lf 864793387331960860) (lf 33538661834789) (lf 33538661834789)) (node (lf 121510733439179) (lf 136354072559706) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315739) (lf 115455096979538) (lf 16846315739) (lf 16846315739))) (node (node (lf 3422773267) (lf 117658683621416) (lf 8117396152626348228658) (lf 3422773267)) (node (lf 7010609527555859234970) (lf 900825483422728232) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990819) (lf 860288693293219852) (lf 1990819) (lf 1990819)) (node (lf 2105473) (lf 6936741458422261956616) (lf 2105473) (lf 2105473))) (node (node (lf 4362346525) (lf 963875884313002048) (lf 1099005864776204344) (lf 4362346525)) (node (lf 56630687948871) (lf 1008906378532012084) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941613) (lf 860285396503117862) (lf 1941613) (lf 1941613)) (node (lf 3326245) (lf 6936723446222775697420) (lf 3326245) (lf 3326245))) (node (node (lf 15772115115) (lf 981863889643995152) (lf 1062977069502005330) (lf 15772115115)) (node (lf 16040714383) (lf 8265042167208377647162) (lf 16040714383) (lf 16040714383)) (node (lf 16577880243) (lf 127558315606072) (lf 16577880243) (lf 16577880243)) (node (lf 3227987) (lf 8117369123332002562084) (lf 3227987) (lf 3227987)))) (node (node (node (lf 13624270987) (lf 878301992559493136) (lf 9002893904764476096550) (lf 13624270987)) (node (lf 93696104730989123407855638) (lf 963880277192015900) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057693) (lf 9298239996915272777818) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658288700) (lf 134153237332056) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12416376969) (lf 100066497314868) (lf 9002893911361545863218) (lf 12416376969)) (node (lf 12953559227) (lf 14630469672) (lf 12953559227) (lf 12953559227)) (node (lf 16443547845) (lf 990896930777956364) (lf 16443547845) (lf 16443547845)) (node (lf 17249018081) (lf 7305739390291907379208) (lf 17249018081) (lf 17249018081))) (node (node (lf 1368227) (lf 13825065027) (lf 909830484728037436) (lf 1368227)) (node (lf 8486466157489772093634) (lf 927851479636181044) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1135039063399416036) (lf 1062954526560845862) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3227955) (lf 8707691942095406694412) (lf 3227955) (lf 3227955))) (node (node (lf 1941645) (lf 1134986279256490000) (lf 1941645) (lf 1941645)) (node (lf 1728595) (lf 9298059838636526469184) (lf 1728595) (lf 1728595)) (node (lf 16980549875) (lf 127558315638844) (lf 16980549875) (lf 16980549875)) (node (lf 3293533) (lf 846766895805202468) (lf 3293533) (lf 3293533)))))) (node (node (node (node (node (lf 90117) (lf 3440993) (lf 7305793448880598712356) (lf 90117)) (node (lf 61026049810471) (lf 105562780467216) (lf 61026049810471) (lf 61026049810471)) (node (lf 12470512453668770955282) (lf 131954281152576) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1135043461982863588) (lf 1004411581708681284) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1155085) (lf 10939924496) (lf 127554489614374) (lf 1155085)) (node (lf 101717107859607) (lf 13825064988) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103322218715) (lf 122606552866852) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067245757) (lf 1062970465587028060) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 101165808402568) (lf 109964249595956) (lf 9002920932959310135346) (lf 101165808402568)) (node (lf 1564735) (lf 963883575726948392) (lf 1564735) (lf 1564735)) (node (lf 7449927751) (lf 127558315245580) (lf 7449927751) (lf 7449927751)) (node (lf 9482761497348356702400) (lf 1044936277746974728) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 55528894308389) (lf 14362894422) (lf 9002956967253887303740) (lf 55528894308389)) (node (lf 1646665) (lf 13825065012) (lf 1646665) (lf 1646665)) (node (lf 7584210991) (lf 1004403883382341674) (lf 7584210991) (lf 7584210991)) (node (lf 3359031) (lf 9002857861673805905932) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483134469) (lf 3408241) (lf 8707773020082839044132) (lf 2483134469)) (node (lf 16174817455) (lf 8855419019271705673744) (lf 16174817455) (lf 16174817455)) (node (lf 65426915254355) (lf 119860189937736) (lf 65426915254355) (lf 65426915254355)) (node (lf 70926621122649) (lf 1098986074036666436) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 5301723143) (lf 102265520603164) (lf 828755795830571050) (lf 5301723143)) (node (lf 66524279136297) (lf 1117015860944044060) (lf 66524279136297) (lf 66524279136297)) (node (lf 12986944728738600517664) (lf 882810539452432392) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 9335178535360133824700) (lf 7231754255613330292744) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10478164982626875817996) (lf 13087719478) (lf 8707709980683172020280) (lf 10478164982626875817996)) (node (lf 11806492703664705568800) (lf 6863008546213539004462) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 136905372803301) (lf 1004406082002976804) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178765) (lf 9002902895471056437256) (lf 3178765) (lf 3178765))) (node (node (lf 100617059360903) (lf 981902377450422358) (lf 1044946177378304068) (lf 100617059360903)) (node (lf 1663051) (lf 7084387493895012302902) (lf 1663051) (lf 1663051)) (node (lf 1657395039200723052) (lf 1004403883919212594) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3506497) (lf 1099005861823414284) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355901063) (lf 3473785) (lf 1044928583178731558) (lf 13355901063)) (node (lf 92487031301390908245950482) (lf 105557411659804) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1549291054346977352) (lf 123159127523406) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 1153058410315186360) (lf 111063492919370) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1224996691971768328) (lf 138551552344092) (lf 1044946175633473578) (lf 1224996691971768328)) (node (lf 94905178124558541550665754) (lf 138546787024936) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990885) (lf 1098983321566609416) (lf 1990885) (lf 1990885)) (node (lf 2105535) (lf 6567788562548890320904) (lf 2105535) (lf 2105535))) (node (node (lf 1269903) (lf 963877535123947578) (lf 8707773031077955321912) (lf 1269903)) (node (lf 1728707) (lf 136351119769646) (lf 1728707) (lf 1728707)) (node (lf 7181262891) (lf 990882084351082532) (lf 7181262891) (lf 7181262891)) (node (lf 3359007) (lf 7231862344203410636812) (lf 3359007) (lf 3359007))) (node (node (lf 1400875) (lf 1117015865977405536) (lf 1098987168514900038) (lf 1400875)) (node (lf 8634058124478159274122) (lf 138550679928886) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679251) (lf 1004406083345154104) (lf 7852679251) (lf 7852679251)) (node (lf 3244363) (lf 7305676355290286866468) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1138699) (lf 3473791) (lf 8117396146029278461990) (lf 1138699)) (node (lf 64325255864357) (lf 1080966172666970140) (lf 64325255864357) (lf 64325255864357)) (node (lf 138003407855771) (lf 136355548954736) (lf 138003407855771) (lf 138003407855771)) (node (lf 9298289549712696230074) (lf 127558315819090) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3691175955) (lf 131954482479144) (lf 7453331380370105925682) (lf 3691175955)) (node (lf 1548349) (lf 1008911876090232872) (lf 1548349) (lf 1548349)) (node (lf 7315693605) (lf 882810539720867852) (lf 7315693605) (lf 7315693605)) (node (lf 8658034801) (lf 6936777487219280986120) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319057) (lf 1135012670153392192) (lf 8117450201319434911804) (lf 1319057)) (node (lf 98531217821732469624815622) (lf 963872580610506804) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1639371844329750628) (lf 1004406082137194534) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3162411) (lf 6789203536828359393292) (lf 3162411) (lf 3162411))) (node (node (lf 1548459) (lf 837748699420753936) (lf 129757942218840) (lf 1548459)) (node (lf 16175079631) (lf 123157785346106) (lf 16175079631) (lf 16175079631)) (node (lf 2007157) (lf 1099000916973879352) (lf 2007157) (lf 2007157)) (node (lf 3178841) (lf 7305739405685070168100) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 155659) (lf 3539297) (lf 8117450188125295378468) (lf 155659)) (node (lf 11142328850567594819598) (lf 109960827043856) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1089990970954113218) (lf 9150512907644345892928) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7986667575) (lf 945863686705791044) (lf 7986667575) (lf 7986667575))) (node (node (lf 1206973497100812292) (lf 981874338628845584) (lf 1099005863568244774) (lf 1206973497100812292)) (node (lf 135801968418983) (lf 16107044892) (lf 135801968418983) (lf 135801968418983)) (node (lf 1826911) (lf 860264503768612872) (lf 1826911) (lf 1826911)) (node (lf 141304224719069) (lf 129757942218847) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6107144219) (lf 117660831105076) (lf 1098976173398622258) (lf 6107144219)) (node (lf 516143) (lf 1117010363385823272) (lf 516143) (lf 516143)) (node (lf 16577798375) (lf 1099000914021089292) (lf 16577798375) (lf 16577798375)) (node (lf 3219847) (lf 7305757404690416893960) (lf 3219847) (lf 3219847))) (node (node (lf 88255274414891845003001860) (lf 16107462768) (lf 1098981670956761148) (lf 88255274414891845003001860)) (node (lf 48933166948361) (lf 16107044916) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175194343) (lf 1004410480452206634) (lf 16175194343) (lf 16175194343)) (node (lf 3506487) (lf 882782498684698636) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1006706695) (lf 3506545) (lf 127554355396644) (lf 1006706695)) (node (lf 131954281660560) (lf 105557411561500) (lf 131954281660560) (lf 131954281660560)) (node (lf 65426915254295) (lf 138551887888456) (lf 65426915254295) (lf 65426915254295)) (node (lf 13872528070710259286072) (lf 945864779774967878) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 13892722831) (lf 1335324) (lf 9002839863767970807850) (lf 13892722831)) (node (lf 66524816023593) (lf 837765192095219752) (lf 66524816023593) (lf 66524816023593)) (node (lf 17248821469) (lf 1004411577682149384) (lf 17248821469) (lf 17248821469)) (node (lf 1056863) (lf 6125057697579801018376) (lf 1056863) (lf 1056863))) (node (node (lf 778273) (lf 981891933365026870) (lf 882806687940509752) (lf 778273)) (node (lf 17248559293) (lf 8264979110216524578862) (lf 17248559293) (lf 17248559293)) (node (lf 9150666052579048063176) (lf 891817740586237988) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3375377) (lf 127552476348424) (lf 3375377) (lf 3375377))) (node (node (lf 819750800901554310) (lf 1080981571400237142) (lf 127556502880324) (lf 819750800901554310)) (node (lf 12175256455500754599946) (lf 8265006136212335362102) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194349) (lf 882803389875388466) (lf 16175194349) (lf 16175194349)) (node (lf 3195205) (lf 6936723459416915230756) (lf 3195205) (lf 3195205)))) (node (node (node (lf 22541129293831) (lf 3219847) (lf 7231925408891845099558) (lf 22541129293831)) (node (lf 102266796662946) (lf 119852807651356) (lf 102266796662946) (lf 102266796662946)) (node (lf 1794139) (lf 119861129461846) (lf 1794139) (lf 1794139)) (node (lf 8389615675) (lf 1004423676739420234) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731940489) (lf 107214597963816) (lf 1098971775352111146) (lf 9731940489)) (node (lf 138001394393267) (lf 963870381587218472) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990887) (lf 738667311078342668) (lf 1990887) (lf 1990887)) (node (lf 2056383) (lf 7305658325498614562824) (lf 2056383) (lf 2056383))) (node (node (lf 1564823) (lf 1116999922454822970) (lf 127555697573944) (lf 1564823)) (node (lf 11953940559313576148996) (lf 9298086850338686091310) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906726059) (lf 127558315442212) (lf 15906726059) (lf 15906726059)) (node (lf 3490079) (lf 738667310608580620) (lf 3490079) (lf 3490079))) (node (node (lf 10994736881380318601250) (lf 1117024662070427760) (lf 9002956974950468698186) (lf 10994736881380318601250)) (node (lf 12322920488879339945998) (lf 7379562422871689527354) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8255332403) (lf 1004411580903374904) (lf 8255332403) (lf 8255332403)) (node (lf 3359055) (lf 1044928583044513828) (lf 3359055) (lf 3359055)))) (node (node (node (lf 5033271307) (lf 1335363) (lf 7231970444888118886438) (lf 5033271307)) (node (lf 11363716799950966136882) (lf 12885426204) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 9224371956933029675162) (lf 8265123247394833252438) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727732019261) (lf 120959097602136) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1499287) (lf 107214061076526) (lf 9002857882564526833714) (lf 1499287)) (node (lf 33539064504349) (lf 963880277192015912) (lf 33539064504349) (lf 33539064504349)) (node (lf 15906709733) (lf 909832137485139980) (lf 15906709733) (lf 15906709733)) (node (lf 8657969217) (lf 801715506368626696) (lf 8657969217) (lf 8657969217))) (node (node (lf 15101075617) (lf 963880284506996808) (lf 7453376421863937851452) (lf 15101075617)) (node (lf 113812943986823) (lf 12885426228) (lf 113812943986823) (lf 113812943986823)) (node (lf 139104396091627) (lf 1004411579695415334) (lf 139104396091627) (lf 139104396091627)) (node (lf 3326251) (lf 1044932979480477708) (lf 3326251) (lf 3326251))) (node (node (lf 11476967565) (lf 1008885487810969616) (lf 1099008067020685420) (lf 11476967565)) (node (lf 16175079569) (lf 9298167921729048674362) (lf 16175079569) (lf 16175079569)) (node (lf 66528306044981) (lf 891816085010505788) (lf 66528306044981) (lf 66528306044981)) (node (lf 3342681) (lf 8117396144929766834212) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1335431) (lf 3342691) (lf 7453376408669798318116) (lf 1335431)) (node (lf 11745419407) (lf 119856431841296) (lf 11745419407) (lf 11745419407)) (node (lf 1728709) (lf 9150566950839874437184) (lf 1728709) (lf 1728709)) (node (lf 16712130743) (lf 122608700555332) (lf 16712130743) (lf 16712130743))) (node (node (lf 9664831626) (lf 1116982327450206224) (lf 7453286339975785627690) (lf 9664831626)) (node (lf 9076653869361651826838) (lf 981902372551442460) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778319) (lf 1004392885984198664) (lf 778319) (lf 778319)) (node (lf 139104664527069) (lf 134155989672052) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14698111115) (lf 131952334995508) (lf 1099005864373551154) (lf 14698111115)) (node (lf 1564847) (lf 1117015860944044072) (lf 1564847) (lf 1564847)) (node (lf 16040911015) (lf 860280998322323492) (lf 16040911015) (lf 16040911015)) (node (lf 3318163) (lf 8707709954294892953608) (lf 3318163) (lf 3318163))) (node (node (lf 30239724216359) (lf 16644595832) (lf 1062977068025610300) (lf 30239724216359)) (node (lf 110514274869385) (lf 1117005965339246644) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943791) (lf 122606955724842) (lf 16040943791) (lf 16040943791)) (node (lf 3391803) (lf 891789697939456012) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4765048839) (lf 3277173) (lf 9003001990056021557284) (lf 4765048839)) (node (lf 63225610018867) (lf 119852807553052) (lf 63225610018867) (lf 63225610018867)) (node (lf 999917328870719638) (lf 9298140907827865796680) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141303956283625) (lf 1004423676470984774) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 13892706439) (lf 119857706909724) (lf 9002857878166480322602) (lf 13892706439)) (node (lf 16711622839) (lf 100059182432296) (lf 16711622839) (lf 16711622839)) (node (lf 876645) (lf 74773166751752) (lf 876645) (lf 876645)) (node (lf 974959) (lf 7231862342004387381256) (lf 974959) (lf 974959))) (node (node (lf 778255) (lf 1080963977066709046) (lf 9002893914660080746552) (lf 778255)) (node (lf 1597507) (lf 109962840309806) (lf 1597507) (lf 1597507)) (node (lf 1117024664621465800) (lf 909817291058266148) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3522833) (lf 9003001974662858768392) (lf 3522833) (lf 3522833))) (node (node (lf 8486322024707295297670) (lf 1135024766928781398) (lf 9003002007648207601732) (lf 8486322024707295297670)) (node (lf 129207314800843) (lf 109963377180726) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175177961) (lf 105015306551346) (lf 16175177961) (lf 16175177961)) (node (lf 3342661) (lf 747687704002871332) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9740205138888510980100) (lf 3441021) (lf 1044932981225308198) (lf 9740205138888510980100)) (node (lf 33538930286643) (lf 864791188308672540) (lf 33538930286643) (lf 33538930286643)) (node (lf 104575551798932480008470554) (lf 138552827412566) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980599019) (lf 1062960569982378058) (lf 16980599019) (lf 16980599019))) (node (node (lf 1319057) (lf 1335336) (lf 7305739413381651562546) (lf 1319057)) (node (lf 138001260109995) (lf 900822184887795752) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925315) (lf 860280996711710732) (lf 1925315) (lf 1925315)) (node (lf 1958111) (lf 9002758780282980319240) (lf 1958111) (lf 1958111))) (node (node (lf 8191210140627507527822) (lf 12885450816) (lf 8707854095871248138296) (lf 8191210140627507527822)) (node (lf 125357748953282) (lf 837769590141796404) (lf 125357748953282) (lf 125357748953282)) (node (lf 16846250155) (lf 1098968476817285156) (lf 16846250155) (lf 16846250155)) (node (lf 3227941) (lf 9002749775282748817420) (lf 3227941) (lf 3227941))) (node (node (lf 11745452171) (lf 79168327090192) (lf 1044956073385754698) (lf 11745452171)) (node (lf 13893197967) (lf 8855301948771138011194) (lf 13893197967) (lf 13893197967)) (node (lf 16443662547) (lf 1004423675531460664) (lf 16443662547) (lf 16443662547)) (node (lf 3539279) (lf 7305712384087305895972) (lf 3539279) (lf 3539279)))) (node (node (node (lf 11476770955) (lf 89619861766160) (lf 7305793449980110340134) (lf 11476770955)) (node (lf 31339772796967) (lf 1116998268757737500) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057755) (lf 9150593984532266614870) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329235005) (lf 15571083352) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14429905047) (lf 963877534318641198) (lf 8117450195821876772914) (lf 14429905047)) (node (lf 68723839311925) (lf 1135017065582231592) (lf 68723839311925) (lf 68723839311925)) (node (lf 16443613413) (lf 1004418175020449804) (lf 16443613413) (lf 16443613413)) (node (lf 17249050849) (lf 9002812823478508863496) (lf 17249050849) (lf 17249050849))) (node (node (lf 352291) (lf 1117002671837872200) (lf 8707755018878469062716) (lf 352291)) (node (lf 118211393151111) (lf 1080969471201902644) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175177957) (lf 1004423674323501094) (lf 16175177957) (lf 16175177957)) (node (lf 3506479) (lf 7748461250260765179916) (lf 3506479) (lf 3506479))) (node (node (lf 1941669) (lf 900799095143563280) (lf 1941669) (lf 1941669)) (node (lf 131956429406352) (lf 8043681241621995257920) (lf 131956429406352) (lf 131956429406352)) (node (lf 13724936103172250566708) (lf 122608163684412) (lf 13724936103172250566708) (lf 13724936103172250566708)) (node (lf 3178845) (lf 7231970443788607258660) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 106663500660870) (lf 3309933) (lf 9002902910864219226148) (lf 106663500660870)) (node (lf 1581231) (lf 138548129792016) (lf 1581231) (lf 1581231)) (node (lf 2007237) (lf 9298239982621621616704) (lf 2007237) (lf 2007237)) (node (lf 16577781943) (lf 127556502937668) (lf 16577781943) (lf 16577781943))) (node (node (lf 3154255887) (lf 10939170844) (lf 7231952432688632627242) (lf 3154255887)) (node (lf 31339772813353) (lf 1135024762163740700) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827023) (lf 1004400582565707784) (lf 1827023) (lf 1827023)) (node (lf 9445872513900345131228) (lf 6124949611188743929864) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 51129237069837) (lf 878304194132918326) (lf 7748479288848530505784) (lf 51129237069837)) (node (lf 11806208975238779568160) (lf 819750793317351470) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 9076870068535266164902) (lf 828752497765449764) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227913) (lf 8707745983091911983112) (lf 3227913) (lf 3227913))) (node (node (lf 56628540153895) (lf 16913031292) (lf 1044943978355015748) (lf 56628540153895)) (node (lf 15638012101) (lf 1135024762163740724) (lf 15638012101) (lf 15638012101)) (node (lf 8855513644349823500462) (lf 127558315491370) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3375425) (lf 990868890010189836) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355786375) (lf 3375481) (lf 6567806593440074252326) (lf 13355786375)) (node (lf 63225610002451) (lf 900815587817930780) (lf 63225610002451) (lf 63225610002451)) (node (lf 53332287348809) (lf 9150666034429723279432) (lf 53332287348809) (lf 53332287348809)) (node (lf 1153058410315284712) (lf 1062958370959122502) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 9346855575561) (lf 131952334995484) (lf 1044942877098541098) (lf 9346855575561)) (node (lf 33539064487979) (lf 426024) (lf 33539064487979) (lf 33539064487979)) (node (lf 876579) (lf 127556167729160) (lf 876579) (lf 876579)) (node (lf 2105595) (lf 1044925282630533128) (lf 2105595) (lf 2105595))) (node (node (lf 1319055) (lf 1135014320695902262) (lf 9002902921859335503928) (lf 1319055)) (node (lf 680003) (lf 117659421818926) (lf 680003) (lf 680003)) (node (lf 7315742795) (lf 105014367027236) (lf 7315742795) (lf 7315742795)) (node (lf 3440925) (lf 6125057699778824273932) (lf 3440925) (lf 3440925))) (node (node (lf 31338833158153) (lf 1135026965952036954) (lf 9002920943954426413126) (lf 31338833158153)) (node (lf 1053962173398212802) (lf 117659958689846) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1974505) (lf 127558315556914) (lf 1974505) (lf 1974505)) (node (lf 3342663) (lf 9002758795676143108132) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9731907719) (lf 3359103) (lf 7231952430489609371686) (lf 9731907719)) (node (lf 64325524299827) (lf 900822184887795740) (lf 64325524299827) (lf 64325524299827)) (node (lf 138003542139083) (lf 138553095848026) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846315707) (lf 122609640079442) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570256915) (lf 119857706909736) (lf 1044936280565547058) (lf 5570256915)) (node (lf 9224227824150620029098) (lf 12885426216) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8929278100447367282850) (lf 828739303625916428) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067577) (lf 7453250292487068925960) (lf 8658067577) (lf 8658067577))) (node (node (lf 6509830173) (lf 981890282822516800) (lf 9003074058645175894072) (lf 6509830173)) (node (lf 47834057990151) (lf 1135007169977434164) (lf 47834057990151) (lf 47834057990151)) (node (lf 68727060930667) (lf 1004400584578973734) (lf 68727060930667) (lf 68727060930667)) (node (lf 3162407) (lf 7305658327697637818380) (lf 3162407) (lf 3162407))) (node (node (lf 15771984011) (lf 1008885487810871312) (lf 1099005866521034834) (lf 15771984011)) (node (lf 8781650092016033906830) (lf 9150485882748046737466) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315731) (lf 1062954527768805432) (lf 16846315731) (lf 16846315731)) (node (lf 3277139) (lf 1044932981091090468) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11476885643) (lf 837759150552727568) (lf 1044943976341749798) (lf 11476885643)) (node (lf 93696104730989123407757334) (lf 981894675969933340) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1567320846489067610) (lf 9298276025712291807322) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 114852675792889672121417788) (lf 134148203995224) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1319049) (lf 100060054863924) (lf 7748524321546269409330) (lf 1319049)) (node (lf 139101174472891) (lf 15033172008) (lf 139101174472891) (lf 139101174472891)) (node (lf 16443547813) (lf 990868890211549196) (lf 16443547813) (lf 16443547813)) (node (lf 17249018049) (lf 7453313342881852227592) (lf 17249018049) (lf 17249018049))) (node (node (lf 1400995) (lf 13826023502) (lf 1044946176841433148) (lf 1400995)) (node (lf 7896134315035445444742) (lf 963880277192015924) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1957999) (lf 1062940778773078054) (lf 1957999) (lf 1957999)) (node (lf 3277107) (lf 9002839847275296391180) (lf 3277107) (lf 3277107))) (node (node (lf 15906349221) (lf 100065222246416) (lf 15906349221) (lf 15906349221)) (node (lf 63228026216531) (lf 113262583201856) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104933028069) (lf 1062952873400983612) (lf 139104933028069) (lf 139104933028069)) (node (lf 3342685) (lf 8117414159328276348964) (lf 3342685) (lf 3342685)))))) (node (node (node (node (node (lf 155653) (lf 3473761) (lf 7453367401470543560740) (lf 155653)) (node (lf 61026049810447) (lf 8043645186436697161744) (lf 61026049810447) (lf 61026049810447)) (node (lf 14698602707) (lf 136352327729216) (lf 14698602707) (lf 14698602707)) (node (lf 2023543) (lf 909834889686761540) (lf 2023543) (lf 2023543))) (node (node (lf 15944059559947) (lf 13087408144) (lf 1062940778773020710) (lf 15944059559947)) (node (lf 135802102669479) (lf 14362001436) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980353243) (lf 122607492390962) (lf 16980353243) (lf 16980353243)) (node (lf 139105067180253) (lf 1062972122370768988) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1269787) (lf 1597492) (lf 9002956961756329164850) (lf 1269787)) (node (lf 532543) (lf 1117005965339246632) (lf 532543) (lf 532543)) (node (lf 7986798663) (lf 1062954524816015372) (lf 7986798663) (lf 7986798663)) (node (lf 3162371) (lf 8707691939896383438856) (lf 3162371) (lf 3162371))) (node (node (lf 10773132748219717271556) (lf 14631329882) (lf 990895278289256508) (lf 10773132748219717271556)) (node (lf 48933166964805) (lf 14362001460) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449960527) (lf 846770194809847850) (lf 7449960527) (lf 7449960527)) (node (lf 3408183) (lf 7305793435686459179020) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630618117) (lf 3441009) (lf 945846087607533604) (lf 4630618117)) (node (lf 1581201) (lf 9150566924451595370512) (lf 1581201) (lf 1581201)) (node (lf 48934106587159) (lf 123158724870216) (lf 48934106587159) (lf 48934106587159)) (node (lf 66528305946681) (lf 1098986069003329604) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5301985295) (lf 107214866432028) (lf 8117396148228301717546) (lf 5301985295)) (node (lf 35737953542185) (lf 1135030259721961500) (lf 35737953542185) (lf 35737953542185)) (node (lf 106390194929471084095537184) (lf 882780300131205128) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 9445872510601273245884) (lf 630578720528236552) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10478164998020239958042) (lf 963870386754863158) (lf 9002857885863061717048) (lf 10478164998020239958042)) (node (lf 12953559225) (lf 100067235512366) (lf 12953559225) (lf 12953559225)) (node (lf 132506789388489) (lf 882810541331480612) (lf 132506789388489) (lf 132506789388489)) (node (lf 3244301) (lf 1044946173351772168) (lf 3244301) (lf 3244301))) (node (node (lf 127005875364007) (lf 981902379597906006) (lf 8707773037675025088580) (lf 127005875364007)) (node (lf 58829979639883) (lf 102266795671606) (lf 58829979639883) (lf 58829979639883)) (node (lf 202318730371182) (lf 860290894866645042) (lf 202318730371182) (lf 202318730371182)) (node (lf 3522881) (lf 6272640672762163413028) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13356032135) (lf 3506553) (lf 9002776811174164250662) (lf 13356032135)) (node (lf 92487031319405306755432466) (lf 109955995041820) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1549304248956297302) (lf 131955220676686) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 1153058410180968632) (lf 111057050468426) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 9731956873) (lf 10939170856) (lf 1044950573680050218) (lf 9731956873)) (node (lf 94905178124558541550600218) (lf 864791188308672552) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876163) (lf 1098953083654496264) (lf 1876163) (lf 1876163)) (node (lf 2056439) (lf 6789149491433807593480) (lf 2056439) (lf 2056439))) (node (node (lf 1564827) (lf 1008908582051905594) (lf 1044950574619574328) (lf 1564827)) (node (lf 1613893) (lf 138550143057966) (lf 1613893) (lf 1613893)) (node (lf 16040960235) (lf 1004423674189283364) (lf 16040960235) (lf 16040960235)) (node (lf 3408159) (lf 7305649320498383061004) (lf 3408159) (lf 3408159))) (node (node (lf 32438747488267) (lf 1135030262339436640) (lf 1044956073117319238) (lf 32438747488267)) (node (lf 1695823) (lf 9298086854736732602422) (lf 1695823) (lf 1695823)) (node (lf 7852679219) (lf 882810542673657912) (lf 7852679219) (lf 7852679219)) (node (lf 3260747) (lf 7453250307880231714852) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1006739467) (lf 3506559) (lf 1044936279760240678) (lf 1006739467)) (node (lf 64325524299813) (lf 1116994970222805020) (lf 64325524299813) (lf 64325524299813)) (node (lf 138003407790235) (lf 138554572243056) (lf 138003407790235) (lf 138003407790235)) (node (lf 2072701) (lf 1062964968028889170) (lf 2072701) (lf 2072701))) (node (node (lf 5838659603) (lf 136352529055784) (lf 846774592386596914) (lf 5838659603)) (node (lf 35738222026805) (lf 1116998268757737512) (lf 35738222026805) (lf 35738222026805)) (node (lf 7852564549) (lf 882782499154460684) (lf 7852564549) (lf 7852564549)) (node (lf 8658034785) (lf 7231925392399170682888) (lf 8658034785) (lf 8658034785))) (node (node (lf 1581217) (lf 13423108168) (lf 1044942878306500668) (lf 1581217)) (node (lf 98531217821735768159698950) (lf 1080966172666970164) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1639378441600868458) (lf 882810541465698342) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3244331) (lf 6936777489418304241676) (lf 3244331) (lf 3244331))) (node (node (lf 1400973) (lf 864770297587630096) (lf 134155988795480) (lf 1400973)) (node (lf 15101190289) (lf 131953878499386) (lf 15101190289) (lf 15101190289)) (node (lf 66528306159669) (lf 882810542942093372) (lf 66528306159669) (lf 66528306159669)) (node (lf 3211609) (lf 7453313358275015016484) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 548883) (lf 3162467) (lf 1044942876695887908) (lf 548883)) (node (lf 91277957943849737030778894) (lf 8043681215233716191248) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14832787653) (lf 8265105220901695832128) (lf 14832787653) (lf 14832787653)) (node (lf 16712130803) (lf 945863680263340100) (lf 16712130803) (lf 16712130803))) (node (node (lf 1206980094371930122) (lf 981891930814890000) (lf 9003074048749571244070) (lf 1206980094371930122)) (node (lf 7010591510958326464662) (lf 16643981340) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794719) (lf 630578720997998600) (lf 794719) (lf 794719)) (node (lf 141304224719037) (lf 129757943160940) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 6107127827) (lf 119859854393396) (lf 1044956071775141938) (lf 6107127827)) (node (lf 1581247) (lf 1008926169741606952) (lf 1581247) (lf 1581247)) (node (lf 15638257863) (lf 860278799299035172) (lf 15638257863) (lf 15638257863)) (node (lf 3227907) (lf 846751502642413576) (lf 3227907) (lf 3227907))) (node (node (lf 10773348927598900822020) (lf 16107724912) (lf 1044956072446230588) (lf 10773348927598900822020)) (node (lf 1477229061188665352) (lf 16643981364) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 16175194319) (lf 1004411579963850794) (lf 16175194319) (lf 16175194319)) (node (lf 3522871) (lf 8117450174931155845132) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1543577607) (lf 3539313) (lf 1062939679261392932) (lf 1543577607)) (node (lf 1466419) (lf 109955994943516) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215052822) (lf 8043708267617806041160) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905775554793) (lf 108858027212870) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 11745222795) (lf 548892) (lf 7453331375972059414570) (lf 11745222795)) (node (lf 11511308769138242388008) (lf 864786790262095912) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 15101304993) (lf 909801897895477256) (lf 15101304993) (lf 15101304993)) (node (lf 1007735) (lf 6567779555349635563528) (lf 1007735) (lf 1007735))) (node (node (lf 221207) (lf 1008906383028650038) (lf 8117450199120411656248) (lf 221207)) (node (lf 12953526433) (lf 7379562416274619760686) (lf 12953526433) (lf 12953526433)) (node (lf 1117024664621465828) (lf 891802892548751396) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3440913) (lf 1062924286098604040) (lf 3440913) (lf 3440913))) (node (node (lf 1035927981531652258) (lf 1117010366271782998) (lf 1062957271447437380) (lf 1035927981531652258)) (node (lf 12175328513094792527882) (lf 8855301946572114755638) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194345) (lf 1004410480989077554) (lf 16175194345) (lf 16175194345)) (node (lf 3227973) (lf 7231871364596804927524) (lf 3227973) (lf 3227973)))) (node (node (node (lf 22541129293829) (lf 3309947) (lf 7748434242956652068902) (lf 22541129293829)) (node (lf 1089973376620322978) (lf 123151745187868) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51133398278219) (lf 123159664394326) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255135803) (lf 127556906377290) (lf 8255135803) (lf 8255135803))) (node (node (lf 10805715085) (lf 105564055535656) (lf 1062977066817650730) (lf 10805715085)) (node (lf 103916399583387) (lf 1008906378532012072) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892547) (lf 860278797688422412) (lf 1892547) (lf 1892547)) (node (lf 2023663) (lf 747672310840082440) (lf 2023663) (lf 2023663))) (node (node (lf 1826967) (lf 1135014320964337722) (lf 1062950674377670712) (lf 1826967)) (node (lf 11953940559313576148996) (lf 8265105211006091182126) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040943819) (lf 1062939679261188132) (lf 16040943819) (lf 16040943819)) (node (lf 3522847) (lf 8117306059743079727116) (lf 3522847) (lf 3522847))) (node (node (lf 10994736874783047434250) (lf 1135039060579942512) (lf 990902974870650954) (lf 10994736874783047434250)) (node (lf 12322920488879339913230) (lf 105565599039546) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7718199347) (lf 101160975851576) (lf 7718199347) (lf 7718199347)) (node (lf 3440975) (lf 6789203550022498926628) (lf 3440975) (lf 3440975)))) (node (node (node (lf 5033517067) (lf 89619861569552) (lf 1044938478783528998) (lf 5033517067)) (node (lf 11363716799950764785700) (lf 963875879145439260) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 9224371956933029609626) (lf 9150566962934502342742) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 70926889558125) (lf 120952655151192) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1761431) (lf 11678277678) (lf 7305793456577180106802) (lf 1761431)) (node (lf 68723570860085) (lf 981894675969933352) (lf 68723570860085) (lf 68723570860085)) (node (lf 16443580645) (lf 909804096918732812) (lf 16443580645) (lf 16443580645)) (node (lf 8657838145) (lf 8117369107938839773192) (lf 8657838145) (lf 8657838145))) (node (node (lf 1335331) (lf 1008916278633300040) (lf 891816086218522684) (lf 1335331)) (node (lf 127008023060679) (lf 963875879145439284) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175177963) (lf 1004418176765280294) (lf 16175177963) (lf 16175177963)) (node (lf 3359023) (lf 9002812825677532119052) (lf 3359023) (lf 3359023))) (node (node (lf 12684976269) (lf 1134986279256391696) (lf 12684976269) (lf 12684976269)) (node (lf 131956429406408) (lf 9298276008120105762874) (lf 131956429406408) (lf 131956429406408)) (node (lf 13724936103172250681444) (lf 909830485197799484) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3359067) (lf 1044936279626022948) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597575) (lf 3178861) (lf 7748524313849688014884) (lf 1597575)) (node (lf 16040452263) (lf 123154966773776) (lf 16040452263) (lf 16040452263)) (node (lf 2007251) (lf 8855446067257749012544) (lf 2007251) (lf 2007251)) (node (lf 16577880279) (lf 990899676537126980) (lf 16577880279) (lf 16577880279))) (node (node (lf 1171471) (lf 10939072540) (lf 1044932981493743658) (lf 1171471)) (node (lf 9076653868811560468630) (lf 1008923970718318620) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843423) (lf 860278797419986952) (lf 1843423) (lf 1843423)) (node (lf 139104664527037) (lf 1099008059235991647) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14698373275) (lf 131954482479156) (lf 9003074055346641010738) (lf 14698373275)) (node (lf 1581121) (lf 1135030259721961512) (lf 1581121) (lf 1581121)) (node (lf 16577781959) (lf 860285396368900132) (lf 16577781959) (lf 16577781959)) (node (lf 3326211) (lf 9002857859474782650376) (lf 3326211) (lf 3326211))) (node (node (lf 25841275035655) (lf 16912449571) (lf 1099005865044639804) (lf 25841275035655)) (node (lf 15638012103) (lf 981902372551442484) (lf 15638012103) (lf 15638012103)) (node (lf 16040911055) (lf 990885382885965866) (lf 16040911055) (lf 16040911055)) (node (lf 3440955) (lf 1044943974596919308) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9597689991) (lf 3309941) (lf 1062977066414997540) (lf 9597689991)) (node (lf 32439150206995) (lf 123151745089564) (lf 32439150206995) (lf 32439150206995)) (node (lf 1108007568553951382) (lf 8855446071655795523656) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303956283577) (lf 127556637941830) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 13892968591) (lf 119859854393372) (lf 7305793452179133595690) (lf 13892968591)) (node (lf 16711688377) (lf 102258474123304) (lf 16711688377) (lf 16711688377)) (node (lf 942181) (lf 122604674023432) (lf 942181) (lf 942181)) (node (lf 909407) (lf 7305649318299359805448) (lf 909407) (lf 909407))) (node (node (lf 86441664369572614215221262) (lf 1116992774085738550) (lf 7453376419664914595896) (lf 86441664369572614215221262)) (node (lf 565315) (lf 7600959373956556062766) (lf 565315) (lf 565315)) (node (lf 1117024664621449416) (lf 945860936114782244) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3391763) (lf 1062977064535949320) (lf 3391763) (lf 3391763))) (node (node (lf 31338833174565) (lf 1008926169741606947) (lf 1062977068562481220) (lf 31338833174565)) (node (lf 120410416439435) (lf 8265042165009354391606) (lf 120410416439435) (lf 120410416439435)) (node (lf 17248952557) (lf 122607492595762) (lf 17248952557) (lf 17248952557)) (node (lf 3162439) (lf 8117315080136474017828) (lf 3162439) (lf 3162439)))) (node (node (node (lf 79791760605864921497911300) (lf 3473789) (lf 8707664934791293583398) (lf 79791760605864921497911300)) (node (lf 31339638579237) (lf 900819985864507420) (lf 31339638579237) (lf 31339638579237)) (node (lf 104576584825608357357961242) (lf 123159932829786) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599003) (lf 1098989367538212938) (lf 16980599003) (lf 16980599003))) (node (node (lf 3422740499) (lf 548904) (lf 7748461271151486107698) (lf 3422740499)) (node (lf 138001260109979) (lf 12482723880) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925283) (lf 765688908842614796) (lf 1925283) (lf 1925283)) (node (lf 1958079) (lf 6567806576947399835656) (lf 1958079) (lf 1958079))) (node (node (lf 1318945) (lf 13087801408) (lf 9003002001051137835064) (lf 1318945)) (node (lf 1630279) (lf 864791188308672564) (lf 1630279) (lf 1630279)) (node (lf 15772246187) (lf 1099000915631702052) (lf 15772246187) (lf 15772246187)) (node (lf 3260709) (lf 6567788564747913576460) (lf 3260709) (lf 3260709))) (node (node (lf 15772016811) (lf 864770297587531792) (lf 1062977068965134410) (lf 15772016811)) (node (lf 16040714439) (lf 9298023806540972556346) (lf 16040714439) (lf 16040714439)) (node (lf 16443662515) (lf 127556168122424) (lf 16443662515) (lf 16443662515)) (node (lf 3162451) (lf 7748434241857140441124) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13624254603) (lf 107212047810576) (lf 1044942876830105638) (lf 13624254603)) (node (lf 65424633258007) (lf 1135012667535654940) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332555816989) (lf 9150666042126304673878) (lf 53332555816989) (lf 53332555816989)) (node (lf 68726792364093) (lf 129755190755416) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1237129) (lf 1008913530592428078) (lf 1044942877635412018) (lf 1237129)) (node (lf 68723839311901) (lf 13825065000) (lf 68723839311901) (lf 68723839311901)) (node (lf 15906676933) (lf 105012756414476) (lf 15906676933) (lf 15906676933)) (node (lf 17249050817) (lf 6936804508817045258248) (lf 17249050817) (lf 17249050817))) (node (node (lf 417827) (lf 13825064995) (lf 9002902924058358759484) (lf 417827)) (node (lf 127007486173319) (lf 1135012667535654964) (lf 127007486173319) (lf 127007486173319)) (node (lf 16980517101) (lf 127556167974950) (lf 16980517101) (lf 16980517101)) (node (lf 3522863) (lf 828739303156154380) (lf 3522863) (lf 3522863))) (node (node (lf 1548429) (lf 9664102416) (lf 1548429) (lf 1548429)) (node (lf 1080987069697294480) (lf 8265042170506912530496) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 139104933028083) (lf 990895278490615868) (lf 139104933028083) (lf 139104933028083)) (node (lf 3244381) (lf 7453331372673524531236) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 872488965) (lf 3342701) (lf 7748542328248197529636) (lf 872488965)) (node (lf 1433745) (lf 8043708236831480463376) (lf 1433745) (lf 1433745)) (node (lf 134155184259268) (lf 9298276011418640646208) (lf 134155184259268) (lf 134155184259268)) (node (lf 16577650871) (lf 127558315704388) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301739535) (lf 13086654492) (lf 7305739408983605051434) (lf 5301739535)) (node (lf 66524279136309) (lf 1008926169741606940) (lf 66524279136309) (lf 66524279136309)) (node (lf 1843297) (lf 828737102455177224) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345131196) (lf 6567671468958578475016) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 33537319477261) (lf 864791194952532022) (lf 846777890921480248) (lf 33537319477261)) (node (lf 11806492703664705601592) (lf 837765192095268910) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 136905372803303) (lf 1004403882979688484) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260681) (lf 9002893888271801679880) (lf 3260681) (lf 3260681))) (node (node (lf 30239724199943) (lf 963883583041880142) (lf 8707755023276515573828) (lf 30239724199943)) (node (lf 13490495625) (lf 1008926169741606964) (lf 13490495625) (lf 13490495625)) (node (lf 1974385) (lf 1062942977796333610) (lf 1974385) (lf 1974385)) (node (lf 3408193) (lf 127552744783884) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208351879) (lf 3408249) (lf 6789167522324991524902) (lf 11208351879)) (node (lf 63225878437907) (lf 11677319196) (lf 63225878437907) (lf 63225878437907)) (node (lf 66526963769431) (lf 9298276015816687157320) (lf 66526963769431) (lf 66526963769431)) (node (lf 9445854497302812360888) (lf 1098987168514957382) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 18143082815497) (lf 131954482479132) (lf 9002893906963499352106) (lf 18143082815497)) (node (lf 67624059232307) (lf 117653515960360) (lf 67624059232307) (lf 67624059232307)) (node (lf 106994141370981130044981282) (lf 127552476405768) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105591) (lf 8707601867903835865096) (lf 2105591) (lf 2105591))) (node (node (lf 1564833) (lf 864793393975787578) (lf 7748542339243313807416) (lf 1564833)) (node (lf 1614019) (lf 119858445107246) (lf 1614019) (lf 1614019)) (node (lf 7315742763) (lf 90166329540644) (lf 7315742763) (lf 7315742763)) (node (lf 3473693) (lf 6567779557548658819084) (lf 3473693) (lf 3473693))) (node (node (lf 1333096278779019300) (lf 1080987066810892384) (lf 9002956972751445442630) (lf 1333096278779019300)) (node (lf 981897982089117834) (lf 123157516910646) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2105585) (lf 1099000916571226162) (lf 2105585) (lf 2105585)) (node (lf 3424585) (lf 6789167521225479897124) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13490004103) (lf 3383707) (lf 7453313359374526644262) (lf 13490004103)) (node (lf 64324987412517) (lf 12482723868) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510733373595) (lf 131956428636256) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846250203) (lf 990907373118521426) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570453523) (lf 123156241842216) (lf 8707691962986127622194) (lf 5570453523)) (node (lf 9224227824150620029082) (lf 927847081589604392) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876069) (lf 1004403881369075724) (lf 1876069) (lf 1876069)) (node (lf 8658067569) (lf 765686709349597192) (lf 8658067569) (lf 8658067569))) (node (node (lf 4362346513) (lf 1008911880586788928) (lf 7305793462074738245692) (lf 4362346513)) (node (lf 98531217821735768226848834) (lf 864793387331960884) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 68727060930661) (lf 860288695038050342) (lf 68727060930661) (lf 68727060930661)) (node (lf 3375401) (lf 1044926382410612748) (lf 3375401) (lf 3375401))) (node (node (lf 102816082649227) (lf 1080943082922541072) (lf 127558113525848) (lf 102816082649227)) (node (lf 15101190345) (lf 9298059835337991585850) (lf 15101190345) (lf 15101190345)) (node (lf 16846315699) (lf 1062950674377728056) (lf 16846315699) (lf 16846315699)) (node (lf 3293523) (lf 9002812838871671652388) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13624369291) (lf 878304191582781456) (lf 8707755006783841157158) (lf 13624369291)) (node (lf 101717107957927) (lf 1008916274136809500) (lf 101717107957927) (lf 101717107957927)) (node (lf 12839492374438441861148) (lf 9150666047623862812768) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 114852675792886373586534460) (lf 134155384815704) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1515681) (lf 107214597963828) (lf 891810588660383794) (lf 1515681)) (node (lf 16980091067) (lf 16107044904) (lf 16980091067) (lf 16980091067)) (node (lf 15369543845) (lf 1004423672578670604) (lf 15369543845) (lf 15369543845)) (node (lf 17248952545) (lf 7748461248061741924360) (lf 17248952545) (lf 17248952545))) (node (node (lf 1466531) (lf 14362001443) (lf 9002920938456868274236) (lf 1466531)) (node (lf 8486430125394151096454) (lf 981894675969933364) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584211051) (lf 1098983323579875366) (lf 7584211051) (lf 7584211051)) (node (lf 3375413) (lf 7305757406889440149516) (lf 3375413) (lf 3375413))) (node (node (lf 1062952877562298508) (lf 8043600150440423374864) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 50033618214931) (lf 117660629778496) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980582645) (lf 1098981670956818492) (lf 16980582645) (lf 16980582645)) (node (lf 3318163) (lf 1044938478649311268) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286725) (lf 3490145) (lf 7748515306650433257508) (lf 286725)) (node (lf 11142328850567594852390) (lf 8265006115321614434320) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16309215443) (lf 138551351017536) (lf 16309215443) (lf 16309215443)) (node (lf 8121147479) (lf 909834883244310596) (lf 8121147479) (lf 8121147479))) (node (node (lf 15944059559941) (lf 927848735286345744) (lf 1044956070969835558) (lf 15944059559941)) (node (lf 135802102669463) (lf 14630469660) (lf 135802102669463) (lf 135802102669463)) (node (lf 16980386013) (lf 107764958093380) (lf 16980386013) (lf 16980386013)) (node (lf 139105067049149) (lf 1099000919389798492) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1946378259) (lf 113262784528436) (lf 990889780731117618) (lf 1946378259)) (node (lf 516155) (lf 981902372551442472) (lf 516155) (lf 516155)) (node (lf 6912794663) (lf 1062926485121916940) (lf 6912794663) (lf 6912794663)) (node (lf 3187075) (lf 9002839845076273135624) (lf 3187075) (lf 3187075))) (node (node (lf 10773348927599102173218) (lf 15033720928) (lf 127555966009404) (lf 10773348927599102173218)) (node (lf 40136939708425) (lf 14630469684) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449731119) (lf 882810541734133802) (lf 7449731119) (lf 7449731119)) (node (lf 3424567) (lf 7453367388276404027404) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630814725) (lf 3457393) (lf 9002956954059747770404) (lf 4630814725)) (node (lf 1974465) (lf 3489988636) (lf 1974465) (lf 1974465)) (node (lf 65426915254343) (lf 131954818023496) (lf 65426915254343) (lf 65426915254343)) (node (lf 13872528070710259515448) (lf 1099000917779185732) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 9731956875) (lf 105564055535644) (lf 1044936280028676138) (lf 9731956875)) (node (lf 66524816023605) (lf 1135039055815114780) (lf 66524816023605) (lf 66524816023605)) (node (lf 12987084341976450695200) (lf 1004410478170505224) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056891) (lf 1044912088490803208) (lf 1056891) (lf 1056891))) (node (node (lf 85837127663781805736280076) (lf 963877534855512118) (lf 7305793459875714990136) (lf 85837127663781805736280076)) (node (lf 141300197728441) (lf 7084387489496965791790) (lf 141300197728441) (lf 141300197728441)) (node (lf 136904835899593) (lf 882795693293994020) (lf 136904835899593) (lf 136904835899593)) (node (lf 3293453) (lf 9002956938666584981512) (lf 3293453) (lf 3293453))) (node (node (lf 127005338427527) (lf 1008923975214694486) (lf 9002956971651933814852) (lf 127005338427527)) (node (lf 50033081278475) (lf 7379562420672666271798) (lf 50033081278475) (lf 50033081278475)) (node (lf 202318730371180) (lf 1004406082942500914) (lf 202318730371180) (lf 202318730371180)) (node (lf 3547567) (lf 6567788577942053109796) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7305658333200028598407) (lf 3539321) (lf 6789203551122010554406) (lf 7305658333200028598407)) (node (lf 92487031319406406267060242) (lf 426012) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1549304248486510664) (lf 136353267253326) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 2056315) (lf 122609103208522) (lf 2056315) (lf 2056315))) (node (node (lf 1187983) (lf 4496719912) (lf 9002956957358282653738) (lf 1187983)) (node (lf 103916399648939) (lf 900819985864507432) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876131) (lf 1099000913752653832) (lf 1876131) (lf 1876131)) (node (lf 2056431) (lf 6936723444023752441864) (lf 2056431) (lf 2056431))) (node (node (lf 1826971) (lf 1080966176089964602) (lf 8707809059874974351416) (lf 1826971)) (node (lf 1459221259681833026) (lf 8265069182209072152622) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 16846266603) (lf 127556167958564) (lf 16846266603) (lf 16846266603)) (node (lf 3440927) (lf 7453223273088327909388) (lf 3440927) (lf 3440927))) (node (node (lf 58827831894059) (lf 1135030264486920288) (lf 1062977068696698950) (lf 58827831894059)) (node (lf 61028197556295) (lf 9150548930943806783542) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986896947) (lf 882806688410271800) (lf 7986896947) (lf 7986896947)) (node (lf 3293515) (lf 7748398213060121411620) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1812045835) (lf 3539327) (lf 8707691956389057855526) (lf 1812045835)) (node (lf 11363464596172608782372) (lf 1135009369000722460) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 9224371956933029675210) (lf 138555109113976) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732084845) (lf 1098993765584617535) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 5838921751) (lf 138549404860456) (lf 8117414167024857743410) (lf 5838921751)) (node (lf 35738222026781) (lf 1135012667535654952) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852564517) (lf 891789698409218060) (lf 7852564517) (lf 7852564517)) (node (lf 8658034753) (lf 7305712368694143107080) (lf 8658034753) (lf 8658034753))) (node (node (lf 1843361) (lf 13423370312) (lf 8707746011679214305340) (lf 1843361)) (node (lf 118211393167559) (lf 1135009369000722484) (lf 118211393167559) (lf 118211393167559)) (node (lf 1639378441399517284) (lf 882796792805621798) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3260715) (lf 7305712370893166362636) (lf 3260715) (lf 3260715))) (node (node (lf 1941675) (lf 9664004112) (lf 1062977070173093980) (lf 1941675)) (node (lf 16175079625) (lf 136351925076026) (lf 16175079625) (lf 16175079625)) (node (lf 68727597867109) (lf 882808887433527356) (lf 68727597867109) (lf 68727597867109)) (node (lf 3277145) (lf 7748461263454904713252) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260771) (lf 8707745998485074772004) (lf 77978150488493595035746308)) (node (lf 11745452199) (lf 113259361976336) (lf 11745452199) (lf 11745452199)) (node (lf 16443482323) (lf 9150548936441364922432) (lf 16443482323) (lf 16443482323)) (node (lf 16712130791) (lf 1004418178778546244) (lf 16712130791) (lf 16712130791))) (node (node (lf 1206980094170578948) (lf 1008895936393117712) (lf 6789203553321033809962) (lf 1206980094170578948)) (node (lf 9076653869361651925158) (lf 16912449564) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778331) (lf 860277697908342792) (lf 778331) (lf 778331)) (node (lf 141304224653533) (lf 134155989409908) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6107389979) (lf 123156241842228) (lf 9003001997752602951730) (lf 6107389979)) (node (lf 1564859) (lf 1135026961187029032) (lf 1564859) (lf 1564859)) (node (lf 15638257831) (lf 747687704472633380) (lf 15638257831) (lf 15638257831)) (node (lf 3285391) (lf 8117414143935113560072) (lf 3285391) (lf 3285391))) (node (node (lf 15302172834) (lf 16643981347) (lf 8707854098070271393852) (lf 15302172834)) (node (lf 13490512069) (lf 16912449588) (lf 13490512069) (lf 13490512069)) (node (lf 16175194287) (lf 1004418177033715754) (lf 16175194287) (lf 16175194287)) (node (lf 3277113) (lf 1044942875085275148) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2617319431) (lf 3178869) (lf 1098968476817227812) (lf 2617319431)) (node (lf 32439284441139) (lf 327708) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804116164807) (lf 8855401035659521736776) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554745) (lf 122608834773062) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 13892706443) (lf 1597468) (lf 8117414162626811232298) (lf 13892706443)) (node (lf 12953526455) (lf 11677319208) (lf 12953526455) (lf 12953526455)) (node (lf 17248821409) (lf 945830694914506760) (lf 17248821409) (lf 17248821409)) (node (lf 1007727) (lf 6789140484234552836104) (lf 1007727) (lf 1007727))) (node (node (lf 221199) (lf 1008906378532118582) (lf 1044942878038065208) (lf 221199)) (node (lf 17248559289) (lf 105564793733166) (lf 17248559289) (lf 17248559289)) (node (lf 1080992019110461640) (lf 1004411579561197604) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3457297) (lf 1098953083654438920) (lf 3457297) (lf 3457297))) (node (node (lf 1035923583015338118) (lf 1117010368419266646) (lf 1098986069003272260) (lf 1035923583015338118)) (node (lf 12175328519691862294538) (lf 9150449851752004452406) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1974511) (lf 1004411580500721714) (lf 1974511) (lf 1974511)) (node (lf 3260741) (lf 7305658340891777351716) (lf 3260741) (lf 3260741)))) (node (node (node (lf 40134926016521) (lf 3391869) (lf 801731999043043366) (lf 40134926016521)) (node (lf 133053122240674) (lf 131948911951900) (lf 133053122240674) (lf 133053122240674)) (node (lf 67626206978123) (lf 131955757547606) (lf 67626206978123) (lf 67626206978123)) (node (lf 114248065300118170422165562) (lf 127556905590858) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 1187981) (lf 109962102112296) (lf 6936804531906789441586) (lf 1187981)) (node (lf 138001394393243) (lf 1116992771199516712) (lf 138001394393243) (lf 138001394393243)) (node (lf 1892515) (lf 747674510333100044) (lf 1892515) (lf 1892515)) (node (lf 2023647) (lf 1044926382142177288) (lf 2023647) (lf 2023647))) (node (node (lf 1564815) (lf 12885426211) (lf 1098979471933505592) (lf 1564815)) (node (lf 1459221259480481796) (lf 9150548926545760272430) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943787) (lf 1062939679261450276) (lf 16040943787) (lf 16040943787)) (node (lf 3178789) (lf 1044925282898968588) (lf 3178789) (lf 3178789))) (node (node (lf 10994736881380117200906) (lf 1135043458626453624) (lf 127556905533514) (lf 10994736881380117200906)) (node (lf 13893198023) (lf 8043645209526441345082) (lf 13893198023) (lf 13893198023)) (node (lf 16577896691) (lf 105015709204536) (lf 16577896691) (lf 16577896691)) (node (lf 3457359) (lf 6936777502612443775012) (lf 3457359) (lf 3457359)))) (node (node (node (lf 9597722763) (lf 107212047613968) (lf 8707709970787567370278) (lf 9597722763)) (node (lf 11363716799950966136868) (lf 1008911876090232860) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 9224371956382669815962) (lf 9298140915524447191126) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366109) (lf 15570821208) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12282159239) (lf 13087653934) (lf 7748515314347014651954) (lf 12282159239)) (node (lf 68723570860061) (lf 1008916274136809512) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638241477) (lf 945860934504169484) (lf 15638241477) (lf 15638241477)) (node (lf 17249050873) (lf 1044932979212042248) (lf 17249050873) (lf 17249050873))) (node (node (lf 303139) (lf 1008916280780783688) (lf 8117459208518689669180) (lf 303139)) (node (lf 118210990497927) (lf 981890277923356724) (lf 118210990497927) (lf 118210990497927)) (node (lf 16980484331) (lf 122606687289382) (lf 16980484331) (lf 16980484331)) (node (lf 3440943) (lf 7231952416195958210572) (lf 3440943) (lf 3440943))) (node (node (lf 1548453) (lf 95667175669776) (lf 1548453) (lf 1548453)) (node (lf 123159128375440) (lf 109964048269376) (lf 123159128375440) (lf 123159128375440)) (node (lf 13724918087124272316468) (lf 1004418178241675324) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 3391835) (lf 8707691955289546227748) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335435) (lf 3244397) (lf 891802892078989348) (lf 1335435)) (node (lf 16040452239) (lf 131951059927056) (lf 16040452239) (lf 16040452239)) (node (lf 1810629) (lf 9150593972437638709312) (lf 1810629) (lf 1810629)) (node (lf 16577880247) (lf 1004423676336767044) (lf 16577880247) (lf 16577880247))) (node (node (lf 1140973579) (lf 13086556188) (lf 9002812842170206535722) (lf 1140973579)) (node (lf 1515577) (lf 1080981565829988380) (lf 1515577) (lf 1515577)) (node (lf 1827035) (lf 1004393985495842824) (lf 1827035) (lf 1827035)) (node (lf 139104664395965) (lf 1099008066416705644) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 119859250946186) (lf 138551552344116) (lf 7231970454783723536440) (lf 119859250946186)) (node (lf 35738222010401) (lf 1117024657037197352) (lf 35738222010401) (lf 35738222010401)) (node (lf 16577781927) (lf 1004400584444756004) (lf 16577781927) (lf 16577781927)) (node (lf 3178761) (lf 7453367386077380771848) (lf 3178761) (lf 3178761))) (node (node (lf 56628003282983) (lf 16912769148) (lf 7453376426261984362564) (lf 56628003282983)) (node (lf 13490512009) (lf 1008923970718318644) (lf 13490512009) (lf 13490512009)) (node (lf 16040911023) (lf 1004423674591936554) (lf 16040911023) (lf 16040911023)) (node (lf 3506491) (lf 9002902897670079692812) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10134560903) (lf 3342709) (lf 1099005863434027044) (lf 10134560903)) (node (lf 63225878454323) (lf 136347495235612) (lf 63225878454323) (lf 63225878454323)) (node (lf 1108007568553853078) (lf 9150593976835685220424) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905641238713) (lf 127556637155398) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7600842263877932630150) (lf 123156241842204) (lf 7453367404769078444074) (lf 7600842263877932630150)) (node (lf 136352328261814) (lf 105557411659816) (lf 136352328261814) (lf 136352328261814)) (node (lf 876647) (lf 990866691188293640) (lf 876647) (lf 876647)) (node (lf 909375) (lf 738665111585325064) (lf 909375) (lf 909375))) (node (node (lf 1319067) (lf 1116999922186387510) (lf 891813887195267128) (lf 1319067)) (node (lf 581699) (lf 8265042160611307880494) (lf 581699) (lf 581699)) (node (lf 1925227) (lf 945846088077295652) (lf 1925227) (lf 1925227)) (node (lf 3375389) (lf 1099005861554978824) (lf 3375389) (lf 3375389))) (node (node (lf 22542605918217) (lf 1008926176385433690) (lf 1099005865581510724) (lf 22542605918217)) (node (lf 129206509461643) (lf 9150485880549023481910) (lf 129206509461643) (lf 129206509461643)) (node (lf 1974509) (lf 990889780932476978) (lf 1974509) (lf 1974509)) (node (lf 3211591) (lf 1044926384021225508) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9740205152082650513412) (lf 3506557) (lf 9002812839971183280166) (lf 9740205152082650513412)) (node (lf 64325255864371) (lf 12214255644) (lf 64325255864371) (lf 64325255864371)) (node (lf 104576584825608357357895706) (lf 131956025983066) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980598971) (lf 115461539430482) (lf 16980598971) (lf 16980598971))) (node (node (lf 5570224147) (lf 1597480) (lf 828760193877082162) (lf 5570224147)) (node (lf 138001260044443) (lf 1008908577555300392) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990851) (lf 860285394758287372) (lf 1990851) (lf 1990851)) (node (lf 9445859000902036996286) (lf 6789167505832317108232) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 2214830097) (lf 927847087293972544) (lf 1062977067757174840) (lf 2214830097)) (node (lf 47834058006599) (lf 12214255668) (lf 47834058006599) (lf 47834058006599)) (node (lf 9224444023324234301610) (lf 860280998456541222) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3309861) (lf 6789149493632830849036) (lf 3309861) (lf 3309861))) (node (node (lf 12550758539) (lf 9663905808) (lf 990907372917162066) (lf 12550758539)) (node (lf 13893165199) (lf 109963645616186) (lf 13893165199) (lf 13893165199)) (node (lf 16577880275) (lf 127555697631288) (lf 16577880275) (lf 16577880275)) (node (lf 3195219) (lf 801730899531415588) (lf 3195219) (lf 3195219)))) (node (node (node (lf 11476787339) (lf 819744752043212816) (lf 8707745999584586399782) (lf 11476787339)) (node (lf 93696104730989123407855654) (lf 13422362652) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718605853) (lf 9298167939321234718810) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658419804) (lf 129749620613208) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1515671) (lf 1116999921649516590) (lf 8707746006181656166450) (lf 1515671)) (node (lf 68723570810909) (lf 14362001448) (lf 68723570810909) (lf 68723570810909)) (node (lf 15906676901) (lf 76972190007308) (lf 15906676901) (lf 15906676901)) (node (lf 17249018097) (lf 7231952413996934955016) (lf 17249018097) (lf 17249018097))) (node (node (lf 1351843) (lf 13825761358) (lf 7748542341442337062972) (lf 1351843)) (node (lf 127008023044231) (lf 13422362676) (lf 127008023044231) (lf 127008023044231)) (node (lf 16980484325) (lf 127558315458598) (lf 16980484325) (lf 16980484325)) (node (lf 3162419) (lf 1044936278015410188) (lf 3162419) (lf 3162419))) (node (node (lf 1941693) (lf 981863889644191760) (lf 1941693) (lf 1941693)) (node (lf 131956429357200) (lf 9150485886046581620800) (lf 131956429357200) (lf 131956429357200)) (node (lf 16712114419) (lf 127556168155196) (lf 16712114419) (lf 16712114419)) (node (lf 3277149) (lf 7748479277853414228004) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 2483101701) (lf 3285391) (lf 909817290588504100) (lf 2483101701)) (node (lf 1974447) (lf 8043744265628499492880) (lf 1974447) (lf 1974447)) (node (lf 1761367) (lf 113263120072776) (lf 1761367) (lf 1761367)) (node (lf 9150697582724241866934) (lf 1062957277017636932) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5301723147) (lf 100066497314844) (lf 7453313361573549899818) (lf 5301723147)) (node (lf 35737953558569) (lf 1080983764853276700) (lf 35737953558569) (lf 35737953558569)) (node (lf 70925010313305) (lf 860290892048072712) (lf 70925010313305) (lf 70925010313305)) (node (lf 9445872513900345000124) (lf 6789032397843495747592) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 51131384569869) (lf 864791188510081078) (lf 8117414170323392626744) (lf 51131384569869)) (node (lf 96718788228421268288241696) (lf 11677368366) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 132506789404873) (lf 860290893927120932) (lf 132506789404873) (lf 132506789404873)) (node (lf 3293449) (lf 1044943974328483848) (lf 3293449) (lf 3293449))) (node (node (lf 56628003266567) (lf 1008919579315667022) (lf 9002902928456405270596) (lf 56628003266567)) (node (lf 15638012041) (lf 1080987063388209204) (lf 15638012041) (lf 15638012041)) (node (lf 1657395039200723052) (lf 1098971775352168490) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3440961) (lf 1098955282677694476) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355835527) (lf 3424633) (lf 6936741474914936373286) (lf 13355835527)) (node (lf 92484965266054652776169490) (lf 100059182432284) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 66526426882121) (lf 117661569302606) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153058410315284664) (lf 1099000917913403462) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1224996691971784716) (lf 136352529055772) (lf 1044943976610185258) (lf 1224996691971784716)) (node (lf 32439015923739) (lf 119852807651368) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892581) (lf 127558315212808) (lf 1892581) (lf 1892581)) (node (lf 2105583) (lf 9002749773083725561864) (lf 2105583) (lf 2105583))) (node (node (lf 1826977) (lf 12483584058) (lf 909828285704781880) (lf 1826977)) (node (lf 1630403) (lf 123156980039726) (lf 1630403) (lf 1630403)) (node (lf 7449960523) (lf 122606553071652) (lf 7449960523) (lf 7449960523)) (node (lf 3490077) (lf 6789140486433576091660) (lf 3490077) (lf 3490077))) (node (node (lf 1333096278779019272) (lf 1080987068958376032) (lf 127556637098054) (lf 1333096278779019272)) (node (lf 1053955576127045770) (lf 131953610063926) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1990771) (lf 860290895269298232) (lf 1990771) (lf 1990771)) (node (lf 3162443) (lf 6936741473815424745508) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13490069641) (lf 3408255) (lf 7748461264554416341030) (lf 13490069641)) (node (lf 33538930286629) (lf 981886979388424220) (lf 33538930286629) (lf 33538930286629)) (node (lf 138003542139035) (lf 136354475212896) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846250171) (lf 127557443248210) (lf 16846250171) (lf 16846250171))) (node (node (lf 10109185075051814371347) (lf 123158389325864) (lf 9002839868166017318962) (lf 10109185075051814371347)) (node (lf 9224227824150619963546) (lf 963875879145439272) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852630117) (lf 860290892316508172) (lf 7852630117) (lf 7852630117)) (node (lf 8658067553) (lf 1044928581165465608) (lf 8658067553) (lf 8658067553))) (node (node (lf 6509830161) (lf 1080969474624847936) (lf 7748515319844572790844) (lf 6509830161)) (node (lf 98530627489893313900199942) (lf 900822184887795764) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13429788193594314408036) (lf 1004403883113906214) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3424553) (lf 9002758782482003574796) (lf 3424553) (lf 3424553))) (node (node (lf 8633913991695749628042) (lf 1134986279256293392) (lf 1062970465587003480) (lf 8633913991695749628042)) (node (lf 16174932169) (lf 113262180548666) (lf 16174932169) (lf 16174932169)) (node (lf 16309182643) (lf 1062972119954849848) (lf 16309182643) (lf 16309182643)) (node (lf 3342675) (lf 6936804524210208047140) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13624500363) (lf 864780748316999696) (lf 1044946175365038118) (lf 13624500363)) (node (lf 101717107957911) (lf 1117002666804314140) (lf 101717107957911) (lf 101717107957911)) (node (lf 1567320846489067548) (lf 9298240000213807661152) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 139105067245805) (lf 127558113550428) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1515657) (lf 102265520603188) (lf 1044943977147056178) (lf 1515657)) (node (lf 16980123837) (lf 16643981352) (lf 16980123837) (lf 16980123837)) (node (lf 9003074085041038983332) (lf 127556167761932) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 17248952513) (lf 828737104132898824) (lf 17248952513) (lf 17248952513))) (node (node (lf 1351717) (lf 14362632278) (lf 945859281747066940) (lf 1351717)) (node (lf 8486466154191170060422) (lf 1008916274136809524) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584211047) (lf 1098969576328912934) (lf 7584211047) (lf 7584211047)) (node (lf 3391797) (lf 7748479264659274694668) (lf 3391797) (lf 3391797))) (node (node (lf 1433647) (lf 102264245534736) (lf 1433647) (lf 1433647)) (node (lf 12470512453668972421186) (lf 119859653066816) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712114405) (lf 1099000917242314812) (lf 16712114405) (lf 16712114405)) (node (lf 3375457) (lf 8707709969688055742500) (lf 3375457) (lf 3375457)))))))
set_option maxRecDepth 524288 in
private def p35800 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x180a3afc8410ebd1e1e4208786a6a74d3c2f7418f835a12fc0c753518bde0d349a7c7b110694d3601e9341252d4d2e28b850f0c794d260b381028ae315ac2b884daa68f044c9185345807201141d05343808a14641c05341816202b400d434d866a0d3299fc4cd002a4a5a99ec3110c2603ac148533b891a1bb42525339890e12c28fdc11123f54c6e076931aa66f0564173933582120492999c113014e054a998c4eb0a614cbe0ad932d901604943a0c7a70e814cae32b82da8953123425453298b16162426d5327862203ac1465325900620fe420883ea647027459c53218a1e14b298fc6bd0d8a1a6a98ec6f10aea1a7298dc4990c320db421b531987420f3c1c053178682155426d5315892a059c37984b085bb0c3c16e531382ce12c2409c53d00d212f40e688130ed71e643b55311a61a4c3e01c81b0a61b145c28986d6a617074416d424382ea090a984cc05151a0b9c5f352758de249d2983c6f506611c7e3fe871ea60b058c081530382f2143c0d6530181360c242c186e9251648862d2876da4421db297fc09b04150b7e18782dea5fb0c3c32b82dea5f71b6c2f48678a5df4bbc97952f982e601a40e452f78b2e164c26d52f58842111a979c17300d2073a978c3a107aa0e028dfd1ab070e46fa977d21d0e454bb636286bb0c854bae36e8678a5d303b421a520b8672150c90592e4a5cf00941a752e582e601b40e7434f89c20d3a383c4e10a7a0cd40b98069004a1c1a3d8c7fd0f614b8e09b814102054b862dc85ad0dad4b7e0be80e90362132c12752dd89e61a5430152db8992132c3314baf8a322eba96cc30d0e0205ac19852d78dea1a8296ac6e925a7160c968c805259f20a441385a4a59b160c185809b04114b2e370831ea593123437484a6a4c7137c93152c789c614f40b9806924be0734962d21d0e9d4b0e94d86ef0dad4b0619f849b09320e0295fc6310c721b5a95ec21900f202d41df52bb80da07323bbc8490eed4ae695c81bb03723eb295cd05b036e3f8295bd2b709ce138c8dc52b7a01e137c8084279861209e21a5c0210696014c95ac7190f5549fe182927ea56700841a552b1867e00fc05a8380a55f05e40228215035d4ab613e8baea55701d41de52a98f364a9e42e876c82471234253812310024a964288738a54703b408152a18c1249f294fc6e9091a16041e6929d8b4a48843e5529b8ca6194426d52998a9a166a94bc179035d4a5603a83be975f05e45d752938aa20efc1dd80170cb2136a948c30d03ee0cc2947c4ed0c6e14b2946c5830b494a2e2c1819304154a2603a83c0a50f1964204846aa50b12340b0927f094e4a0e3d188079012201a940c309053e49fe0b08322a4fb0c240c98583041604c413d527b81d605941578102a4f3193408782c2a4ef0c3c32f92758b121b5a939c497061e198436b52718a4218ea937c5fd0d3d49b62ef824ea4c312f49308566a4d7141c0198362a4a33e0c02a92498ea21c664258718a4870e7c030471389ba452c27884eb09de13b47f4914d2256453c01392491eea49448a587570e261ec4277912b09e20cd47f480272485191632b86d68c83191435e8640a4d3205c3a952678cde159a928d25b24a149963da87a8868f0cd41a352638ce2159a930c815109220320c3c16f030d497e0b780230319497629d8562a4b705bc92cc2650319495e19a834ea4ab14f42b152538ce21592928c1f52239493e1a5924d8ace492e3d688179072205a920c2650ce217c23b1d2410ec51c3e38788330be149267f485590046453c0b784dd098e130c19a834509fe492c924818d21ae0994128911d05720b1c85180690a7a1c1e0e787630e0e1ea41a7524b866a13743ab87130f620d3a924c17509ba13c42768fe9229e09740c652478c3a03cc148524581a20182921c4dd069d1efe3df924190921ea291fc7bf10921d3a0c4c02502e613a40c4523d81f603d40a9523b8bba198412852398c3a03cc21a5237826a1fbc4288744a46b1efc4248722a46718b431986d690771e0c42e883aa46319542355229868248a22b4c50f050601040d845658ad212cc2b2522f81fa48b607b8152a45714ec2b352298aaa01fc1df52278cbe0b6a352c49b0b320f6a351c6a30d761a92912c075012547ce0be91f2a427484c3b152238d72169442d922190ba208290fc8490f7d1ed638387b4a43b21243b1521b8cea159a90cc0ed02a51f6e38787da8f6f13f4908477b8e1e1dea385c70b0f6d482e1d687c70ed1481e010801f003a481c7a1920b1e9d485e2b392158f7e484e4248814a42305dc0c7520f8dba1692906c4ef24170cf41cd8352a41316ec29747c78e261f1a903d2071e8613bc7a7475b90921d6a3bcc7790ecb20e43b2520789e213f47c75205900a1cbe414872ea40703c400d520181de006a8ffc0e9003547f604d80c0975f01140d84321860a0c82567cbaf054e0a641528ace975f47e45d7829b15c947e614e82a9158947ce2ea824ea3e303ac08150eba2aa09947f54f8382de06227b2d1f321d647c27a0cf651e8209747c150eba3f2400412a90eaa3f71b0c35d81d705bd47ce8f9826104a6097c7ee51f984ae098c7e751f7889a26128f8d1f323e147d600d84d704a147ce8f9825b04ca3f328f9cff104b2437a8f8cfdf219e097489251ef807a01040a94349866a0d228f6c161063d) (ReplayFast.packedGroup 6 0x13c39953ef86aa0f329f6c6bd0d8a1a829f5c56727d31ca440e53e7a5a64d8a9f2c6150dad4f8e2c383caa7c3176436b53df8b0e08229eec7a3100e12a29edc025011d4f6632f82dea7af101423586c508694f560b593d38de62192959c09b0b064aca9d0c2f527410e363de838ca7a3026c05f53cf8d9a08629e6c4790dbe129a9e5c2f52751486624c9218a79320cc3ce53c782c24c629e2c40525d14f0e3ac87b2a783481425453bfa54e1caa9dec1d50aad4eee9008292a77302941e653a982b24ea29dbc66108dd4ed60838124885b182c073842ca76703ac14853858b024e129d8c583271a4ebe9c085a28e831d0442c53ad821e193416253ab8bf21a6a9d4c47926314e9e0758292a74b00e494b467b8cf6129a9d1c50f252d4e863708320a73f16041e5539d809e03029cdc51906fd4e6608584770c92115a9cbc4e3272b497c9c9d2690acd4e4641585a48b4f0454330846c8b43169c35485a0a71f056c253538d82b24e2e3758320a7131cc43d153878dda0c8298cc6ed26314e1604e83caa6f34de42d2538386ae0f329c0c7a510594dfe38287a8a6fb05a4258537b82d221929bcd37109514dde1ab838ca6eb4b7c03053738b0216929b8c80710554dbe3e5872aa6db161c105536b8a1e4c3a399c0c1024f1ccc2d240c3824e030c9b4c72f0e794d9e3ed87aea6cb0be412853518c9211529a6c149020519ee33d933990662002999d363240a0302988d311063d4c6619093118f46201c253530b8f621d2297fc4f124214b7e01a803702a54b2e3888748a57b13ac29652bb826a203a959c0bf0b461cce399882ca54313949a8529389d64c82942c367086d4a0604e80c0a4eb094414a52718bbe0942937c3412631204e0b98812a49f0cd492741af82f206ba933c1792621048e0ad812286970cd41a5525b86824af2920c2a32541482e0bc934ca3fb139c92051f589be499a8f6c3052509219e0be91f490cb125499c4863892e4cca430c65324e9217e036920a90bb0c2c97f485b86264c2a428c0eb25bd213e18292ca869f0cd41a7484b866a4aca424c54325752106273925a90731bb4940482986824a4a404c60f24e11ff6377926e847f05d411f418582de0612191c305064508261858208839705cc0e541cf82e6073a0e6c17303990ec619c83b08fe305748fe44a7891a129a1aec33706b90d8e19b836284f70c2413d41a182e20682105c30b04150eb619c83ac84ef0c2413b420d86160832103c30b040d062e0b7818a839305cc0e4418d82de0632123c175048d09160ba8244848305d412047a7860a47b218fc305063d0c76182831c86370c1418d4401867610021afc33706bd0d8619b836086cb0cdc1b243ff86760ffa229c48f08a5115e24784568797124c1e547438f4e1d0a3d2c7a70f491e363d3878c8eeb1e9c3ba47338f4e1cca09ac80902691cfe404873e8fa320243e8479990121fc2398c8090e61003e3cc800e8eb31e643ac47298f321ca2390c7990e411c463fe87108ff31ff43fc47e98ffa1fa2393c7fd0e4d1f763fe87dc904f20a441347cf90521f3a3b8c8290ee11d8641487608f0321043c047e190821f823dec8410f79037e42880de9067214442747ef90a21fba3c9c8510f251dfe428877e8e9b21743a6471590ba1c523f6c85d0fd91f2e42e87ca8f2321743c8478390ba1e0a40fc81f10651fde40f87f68fcf207c3f3478f903e1e3a3fac8390fe91f0e41c87c28e4b20e439247e590961f923a5c8490e951c1642487048fab21243ea46b990c61ae2426c8670d71204642f86b8901f219435c480d90c21ae23a6c85b0d71193e426864e897b203c25e474b901a12f23a4c811097904d63a581348e8f1d2409a47438e9a04d239ac74702691c563a1813481bf1cd406f400f8e2a003a388c711001d1c36386800e8e131c2400747058e0a003a39cc15b091a129c40088510e724cd292cc16f09be4962161c30705850b1618382c488ab123c22a442d892210b21e6c49307990eae19c83aa875f0ce41d743a986720ea2201c33b0805129624684a4894712342515347892e4d1a99dc16126754cae187932aa463125c9185307861a4c1a989c49526254c3e0bc930ea5d31264974531782f64c5a956c51925594d8e0af92c8a6c31bb493f52e58a864b92955c3412555102e2ef840aa5130d04944525f89c6497a91dc17d247549e61839278a52b0d0494a526b866e49aa943c497250d489e187922684330c4c10c43db89360f6a1a9c33d06a5119e24b846687870d041e143bd86820ef21ddc34107750a3e188828e85270c44149429586220a52170c30f05c10b6e18782da85b30c3c16c41b182f206c20d6c179035906ce0bc81b2849705f4125424f82fa093a9afc343081506ae0bc81aa86ff0cfc1bf4439893210e221bc499086d10d624c8434851b0c44146429186220a42126c17d049909460be825083bf05ec0ef4381867e0e021bec33f06f90de619f837886f70cfc1bd43bf86820efa1e0c341078110c624c8430886712642194331861a0cc2258c495096111be24b846e88d7125c2354469892e11a2236c49708d94d0e19f9342a6bb0acc99e535b89f6484291cc499247149b60be926ca48f0c44923456982f215a29acc4ed0c054abe28c92ae8e8b1d1409a41af897e13c49a281aea6af13b429693558996)) (q (ReplayFast.packedGroup 6 0x63c11d54d180425342a65c7630699531690e81ce831f05e41888313031d08eea65823b1c3338642748d46a95713242bc423b992a532c11d5479804e52aa72fc0dd0e0938d61878311049908ee6a394c5047638d41888313061a386474794970356523415b8029197637541c39478847708eca7094c51c32539402494e7070e052c3688437074239bc5bd8421082a397aa73d4c51c695396a468cbaa9c7134430154e19a8e537c12c81f71bed537ea498db8a52b0c441868d7084774a5411d94931a8e09746dc423b9c32537ca628e351a8e3a24a468cbb070e08ec67f925f2786212aa6fd4d91b714fee01393faa9b30c3c188831329bd4fee9fd818aa52b4a54a6c54df849a132c0d654dd8062015aa6cc30f06223a3ca4a8db8a52b53141878311062605d470c8e351a8e3a2419a948d19760e1c11d8cff10961ea43d9875924be53640d581ad0022132428081df0e9614f46cc423ba98a38d41c38031004e0c4418992951c9a06b418783130992140411d8d9900e701cc0ef5295a98a38d41c38031004e531471a8311062606b494a87bb0eb2063412c81f51bed4a562648501252a0f141b054db80d2022aa6cc30f062208dc1198ba4847714f419a8175061e0c44036834d0f521d2c382823d04762e92a68d4d10699535e00f94c8a9ab0c3c18994d38aaa01fc0ef54d18f661c8402b54cb992a532c1898311097e06b2a67c5430759532e64a8353291a0e6ca6554cd8fb61ee2a65c6d102961b0c09e8311061a040c20d863b056d532602b87518e321d447c154c7878a02e42ce83f08fbb1f743ab54c586220c4c28c80450365530e6ea8e6f0c4a3a3aa60c31106264c0aa5fc5290c7552f62a49288a977138c0c69269245552e60088092a943495ca5087b2a96f4ffc09254b58b760fb2a59c01f09d20e2ca5554b180d61d5ca57c727011d52b61e79228a9574fec0c654a980760dfaa53c06d0a860ebaa52c06b011d526e2a48578a93335940454779800600140e78779048952562ea824ca91f0b9c5b34d7d80d2023a6bcc2bb1aeb14f49794d658e4a1d4a6b0c38b069929065218a4105d229426aec6c30da2190a6acc02728c13436286837e999b173406e8400992b0c3c188948f293234346ac86c306221b441868ccd1afa09745aa8ab3192a3574155863f17193256188830d293234346668d7d04ba17146b282b701fe188464a801f106d355e40f8754999b52646868311061a333412a94951ab933361888d5906262c6c1878b53293234346b28d751ac207d40fb81e3199a35e46ab925f038e1d4c40b830f061a159ca48c665060135d6188830d16aa0c3c5a982e7147d35c6a4b82b69acb35946be84e709ca35c26b2cd751a1a13a420d8d649aeb1edc6b284e103e635e26b8cd0d0f6e35926accd7101fe35622f7c5c50bdd35661888d7129323434a4d862129220c3c64a801f049635646ba86371afa528e27385c5106f17bc41b94a18eb206326b8d49b0d861b4431f8d5d293234346b881bb1aea3254189830d01a2527e2dd822a9ae35244361813d1ae22b04a4ec419096135c6a4d94910bfa10645138ac308f235c2a4dd49106220c345c682b71aba0a841518ab6a93348442788d74a92f1b0c368863aa9231b0c18886d1061a524c6ac94971a1a4d6c6be82571aba4844a4882b6a92f524c6ac8311061a095412e8d5d1afa525615b86371ae9524e187831104955246278863aa91f092c6ac548d86220c4ca45c03903555226179884ea90f0c1c325874ca90b52145b482e916bd521617682f31795520e17480e70c1608bc14c8279109e1e0c3cd484d8f4a2132a40c027068e51fe9e18f82a7c317749f0547d8c1208bc14e8276a8f7152c2bc53e3814a4f8a9e6c12f01814ce623986490dbe056c9e682f7267151e600f81bb09ce098c924c0572492062aa3bc02f0042015c95a8348a8eb0454330846aa8e71bbc2fe863ea8631b7ca1854718df218faa37c0a70152006a9c4d389064551b6084864b058551ae17e92fca8d3186c14a54678dda51929fec15f27f951960af84a8a8c7182c073827a90231e1c3ca47938f262042a30c4e90699517e413873ca8bb103c237545ba2ae18948f5443981e610e2a2cc6070c51515e2028430a8ab0e7c299534fa69e17b2a15c0e72855514e1258f64a8a31e4c3ce5387a552082229ac161270d14ce29984bf0a69513e90280bea89b074416f544b880a10d2a24c4f30c05511e0ad93cca83f507c092544598be510e23c8a8ca8831b1491d8290a87f1f3c402543d832208b414a543b8c2e0942a1cc22f24f150de11782c2a85f039ca17543581e610daa19c0ed086d50c62529339a67219e2a17c491060e182c11782790f1b1e344264b49813a026c5a4467b8dbe19eaa16c343068211a2a15c60b04f150a63ff84a6a84f1d0c3e9542584a20a42a11c73f024950869b780c0a6d303049b48124a83f1cfc3cb473988f21ce2a0ec0ed2509506e1168290a833101491c5417804a0d34a0ac08b28271ca43d954118e221da2a07c6cb0d414b7e96f801aa81b4ce4252540b8f32042c3248135084a11529bdc6f326f550260eb801aa80f209c2d054058fde2002a01d38926c1500615792d8a7ff1cfc3d153fd813a02fa9fdd3c306994fe60d1801aa7ef160c945876d0b454fd60a9828904314fce38084b0a7e3) (q (ReplayFast.packedGroup 6 0x3a3455081291ca211c4749806b153a387427292570f661ca4047811f1bf207ec20e4aa1804a387454ec1291ca202242098e63089a1b0424a86cf092e39cc31d8c55092e10f462c440b892a125c54e843d154107ee24c84970686102c6dd841303f638746a5802509ca0974a5041298252398c24c849709360eec268935e8253125c24d81292556340a5ccc0b9069504a69ef95011d1a04a45cc8e8128ee366c36486c1092a04fc0a3849703de37e416f8675023e2fa452882bb05ca36ec53a824b055e0cc2a3fc2b9060151dea808b9902521b2436081ef0d412e66a3b8665082e2e6470e5477892a125c244538788321a72094d3df2a02020c6a581fd2a023a3427193df1b3614f409487230e521c9c90e881d0eae35d42b3925f05724e1a9efc4970936155603f8555078504a601195011d1a022424a849b29b602e49ef8e1d07de0e3c0948e72a7bf0cec29e84e325ce1c1c3d987ad05721d6440b925f0ace4e1e3328301064a376413182551d2636ec9bfc5d504a10f1e1e483c72575028e24c849b07060e2c1bd803b197d027e04f80a30e0949fe40f85ec991307e47464b098932125c6744a93804e51fc92b455f836e51da094c4211c7102260948a93082e38742388dd90d8212543678497091219945848b991ca2125424c849709363a3429d84e1189a312c61f80891a0632242af881b019e1ec41f78383068d322637495188113138429d8335004a4b9c3d987ad0e52205c044855e9733125c24d92ab07760ef4a808d030a6e13240088e8d258238e419b84e1249a4b9a584c6930d323a4c31e8df904c2376424c8e730c4a2e62583c14d027e017c081408980d616040444a9b814a4f7a549c1291d02376424c849716122a4c54d8c891d2617f493f847518da0aa4583527f95320aa45184c898d921b042f18c889537126424b8b9508ea2922549ca930932125c54d4b099bb2125424c8b09172d322634d869f04c607ec6a54b098d82125424c86cf0c8631cc1548b088113542c374808918df056c96884a6953731bc23a8a9a9527126424b847308f22a4a4bec4430f571f943d54129825208a44be49818dda49fc0528587270d25f624a8499189a546ca89815f093612541f7838319121b0424c848b0d9e125c04e8981189625f407f8cbf150a11d40858e810832105c208863b1c3a0e847318c5126861b946bb84a702461ffc042871501ae021c1a4802f26fd544e24c8a108253125424d83f30252125c24c8c4a8253125424c8c4d2a261ba424c81292a2e546604184992a322a12a8dc499093630faa8cc10b024504a624a849b07da017c65f83832a2602e424c8d03187e1ba424c85810b4a20ac4038129094e545e23a8a8482531ba42c085a510561f4400e812902b64a7c1e5803100d6014c04495158e4a1c6aa89c499189d5446375858102ba543e9678322aa1b1b8c910550b8dd24b449b1550981161c9438647938c9a1e4ca1c55078dd60c72967d2cf0f4154160b086ed0c9211cc179948927934f2433c5503887e11045844ce98686102a27bc4f724213346674934319a1540624b849b29ff15241dd54fd80760dea33ec6df0cf953ee330811505bd53d629d94f189c253c29cdc0452735539e37b86428c8b1bc432241a18066068266fc50f19bd531e03594e6a42f14341be4ea384fa092a6a0c65508cd34c62a483be9a2715541e04d058a7633bc67c94c70ac533e6035808a80cf0cec06d80670e0933be035853b0759337e13e81b099b3195c34e4cd784fa093a669c385069910e630e8438979f130425f83cf06fa1de600883be896b01ac29d921707590916011801f1d45066e0eb811105b1061e06e8259048a066c0c64185830a12d40c3874f243a1ddc689418584821de43bd875503091d260c78311061a06dc15b80ff0c6e32ea121ccd70486096466f8bcf19f21d2420a8cee8e9313a401387491762322e9b392568e93096466f825519b207dc68285cd09d2009c19a818f02e2113466992570f5a1ec440b853d0ac61d242ce8501251e33fa121c4e9004e063c20a8cef0b9a03746458cd904e606d41214c8b99ea13a4013818d0eae1ec41a6838b01fe322a689c241047e12e400581ce97d713a4013818c8487062c121819b8eee1d3a0ccc1710332066c9654bb181ba2ec25e7c30f061a1a5c1804bb18b9a100a5a9c00b04892c763d2884694bf2c74a7d8b5280e7524c66494f51a3e345436586c306220c34a7e825b1aa2297c17682bb045e0b946898bb100e610643504a5f9a3e096c6a886cb061e1b0c09e8145061a105420c8d3508d635042588beb17d21a846988bcf05e2297a5f5c30f061a0bcc17b8a5897d32fa45f5847514cd53f618794f51a3e524c68a8cc903ca344c15d831116a6063c1898b1d29f7064c55a54f9903e2062a7bc8470f4a0c8aa5ec6e7064534c62258693297a35042268d30a9eb07d466454f38996130c29854f1a4ae492c2b154efa3fa355c92c5495861e0c44a4a54ed845214baa75c0cb00c1152e067809280e70c3c189854b00e553a629e91f4a9cf11341d754e5a4d2158aa6ac313061a08aa726c501035933ae29e853b1b3253547264ca39946008400e8ce29947328c0128c8a99a7334ca6a8ceaa97719bca5d4c958576361a0c7cc952982063aa70c4d103bd08ee034806b1b0e5354702418f992a) (ReplayFast.packedGroup 6 0x14b2a0fd46d05de0424a0f55ad8a1214aaa93c5952a4d56ae26d95a986860cfc21855a782fa0d0c2ef84daab4b40641c3900cab47138c7c155a1880e4ba2acfc40724715676152948893ab056c4ea559b8c92042c33c8741024956663c382788f27123c3c9540d81e60a5233ed40d0cf9565e35f86cd0c751e4e1848792a65f4cbc2534b178dca2c5aacac2fb04a11e36184860b0f1a518aac9cebb04ba3bbaac8c13708d51c662f491948e131c6438453118dda4c42ac7c8331079563637484a8a37f46fc795558b804e495aac4c6d50da61b3414a82d102a5561e90e92f2ab0b141c1b24f91804e008c7c8558381e60a4aac0c25d1ed54706013818aa35b3cd48da8387238d068628381a0909f056417a884ea33b1fbc3ce4d658046536c6b28f829e4346747968f21070a3c6a8ced1c1233a0e248d651c1870e0e2c8e0557fa47e0eba39cc6df0e7155f602081b0aaf70ad42995579a4e20a52048c6e5012155de631843d189d55d608a82e0a56b011494b4059a56a0162ab5c0412ad5556e017955aaae70c7cab8cb1d0c5555be16482508c531b6c2f48628aadb492c1a7556b850606c2ab2d5652ad63acc1c28eb4aad70e241c59002aabf0584aaf55698e5233e21c6c38d0f99559e75f83872035559675b9009070e405aab1c7a90f6a0d8aab0c1610121557e37693dd0f4d02462208007800e12a2046c09100060232aadc0212ab555761cc803b242d556e02a92b51095556699284a8aa7720fc4124051803e01420c3c5cd030d4fe60be93f8a49f1384927548d82ba54ea121d49304853a3626f8e8c99a7009466953b18dd64ec20d7c4fd035d1ce61768738a4cf5234933525b8626496aaa0c5092a8154be0ad952eaa4b057ca92555780463e0a322c30f0c8955560129256aaa7138491553d182ba4f4298cc15f26314a2e185928a848b009c122546d85de51b29d0c159274155460b392a2a5cf0cd4973484982e621223d3c6ed0f4d528627494a0aa9f01a4aa6c53d0399552e2728d60a86b1874a1a55498a12142c36b55478c1209e2aa2c1d129f5550e021837aaa83151427584daaa7f14441be553d807e054aa9dc31b25522172a9cd19f04ba43b20c2d537031e37546cc8db9057609cc0c25537831e06d46ea4751a6b64844278929480a306dc3a880508487090c6715535828e0514a99d3e104a154c60bc833f0a324a6aa97c4750949516621e9458aa5b0b941738a4caa570b941738a48aa5308bc13555278b22136aa92c09b289e4d8a8f6c6ed23d9548e04e858107994fce0b593f2aa4301f422e83c0a943009ca50551f8d7e1b1c34d551d8dde18eaa8dc5812a1554660ad8124813f027404f8723011551663729458aa2f126424b951388ea312aa80c499150953262108ccc8d6311543588714a8ef1754301542983ee377aa13c32525b9504e38a9428881f103c31d53c1864a0ada9b4c1d128d54cee10782de9ca3126424d8e509aef126424d8d76a5bb09f415b4dcb807201826adc499093636bc9a18d5a9abf126424d8dcb2686357a668c49909363342960c02f299149260179248a557033c1f94e93849e0b82739ce7304a131e663c8aa69d1b19bc2f64e81866a53a492592e69ce7130c9084c7f8f661ca4a6d4c7998f211d463f470d8e1a495a731c15726d1394668893431a5d38e60b086ed06464a0c99d4e1da8260d326fccc5f08ea2a321e5d427079537661fe835b0e0936ee04e815f1b374f040604d779ad24d0c7014d4b8932126c6b793431c5d340e24c849b1b024d0c71f4cbf8932125c9af4c899ae64d0c7194c7ba6e2168a63bc44d17612fa615d92e49733047c0474b9384fa47ca386c7b30e52023a0fdcd7d28260d3a094c4b9075d0226019850706c1002638687c319dd001e992862a800b04a472881fb0a762e4c70e80071d020024731844d0146022474985c30806002c00283af15431efc1a74089a6b602246a540a38a761f643ed87c30f5e0ebc001834e81132e4c70e80071d02002473181291ca211340fd84e10a76009c1a787a90f5a487c3ea8817075e2ec40368dbb1b36175412882c7243637e2004c0071d0207ec5c98e1d09c204a4728853b082a3a4c739866f014649341a34007800e1044731400782523944003806d1b3605ec0358d0300c600240fd8b931c3a13840448e730146108471c833f003600ec65f8b990125001e0948e5103f614ec5c98e1d17d21ea490f83af09c20ce404486c10d9e104420c8e631ce618ec74983fd07f610845508e39000e00843a58cbf0a0200ec9604be983f62e4c70e84e1068e028c7394b938826398c20d8e9303f615640948e5101121b2436084950d9e125c739863b082e3a0434d844d0cde31ec21e8c7683f707ec6448d028e1f1c3c3d740a381460e1471c440b9712291c23a8b8683f73a340fd840b082a398a205c4190836387401281291ca23a04044814d09321b3c24d844d1ce6108471c934301460d243d487d5176236ec8f985d505260acc96e840b023e37e20fdc1fb1d023a4c0948e5100d6022436086cf092e105c2088e1d1cc639cc31d802509ca495c3d48aa107fa316424a8497087a3152550c49b093202242108e39268635dc0b887d50b8604a4728833908061c14014802f258232fc25f850101fe1d2c9088dd9074a352c312826317252a761ce835283f7)))) (q (q (ReplayFast.packedGroup 6 0xfe01f837aabdf160cab8557982ba0c825eecbf905ca2f72a86c5832a1a082aab8c6e30b4954ee2c393e32cee082a9bcc5812c0d2896a9d85a4944705f40759600944300ec0304a1faae20c8a445c5510775203632a880d144a222c2fe8a058d761b1431f488b8caa222c502880d056a2892406c65511162814113880c9403147c292929a901b19544458a05101a288a4fed5ef248d27c6371937893b303cca1a9239256a55e2406c6e30caa27c42c1865714020c1c32389f7111a0abc4f489fd03261824a3e87890f0e1dc44068133251522360b282ff260d222e44583150455222e32a89f113b2289432a888d111659e450ec6c5141b17f4a8e49d98caa195c50083070c8e1b9c50f8a0d08e247b451083e3143a2764b3d82e70639287e32a82ab13d1283637386550cae280418386472cfa28341f383df1442287424693610b0e287ab3ec6e70caa195c50083070d76191c9ee8a2107c62874b3d832302aa12c2b3dc5870926287e3d1879b0fa21d349dc86070c120d5450f943513f94f76373816126c211049ee56798a46147494d4a9b95364f8cb3bc7d10ee54ebe37593af063959d628683990a5d596e27584c90a8e4afc2964c6f8dd231bab2ac4f50af12b9e5158ae705de2b4260dc6e90dbe306a58acb1508ee28d2669c4e119a558d62749634ac2f1564b0b44078c2a101a60ac6e3182956b62d495ac90cb059c43253b98b0e4ee2aa5c0212a95560e30e9582a56b146495a540b891e502a04fc065013d0f2e24983ca9bb30cdc6ec53f786164fda9fac31327e94bc6b0292f098775954b2d8c3b1809596e14f82ab178130ee1518ba8976f596c5db82a305562e9a575cc3b15d52ede5db829f17ed54fe1ea953eac4716a4b115673a05606d484156718dca129263fcc7f069937e66fc8c58acdf28bc56a82e715b559b607c81528a1314242cd566b86ce50d22f9cd570be558c601c9630acd3050423556678fea1eb2b32c07d08c2045a2cfc1590b3d598e1738be2acc33cc481881b7210d597e28981acacbb416477a81b71fbd596e56c8af105422b1a2cfc59f2c2531ee3748c7b094d5966278852eacaf14ec29e909eacab2bfc56d82a11591594e79a81b921113b467688fef2ca63af2768d6552ca606d476856559e0a06dc8335653837606e47dc565195b647b457d564fa11240d40db8f34ac9b14441ea859aac97577c8c3564982c2056c5155647870e47222cfd3810b3d533e03694ceac8b4d1c69856439e9e06dc7ae5641837606dc834563f83723eeab1ec4e5206d58ee5f593c31ab158e6b1c8ebb1d9f3c0c0da8eceac7358e40dc81bb1f6d58e67f69637836e4192b1ac4e1206958ce27184e9236958c62899296ac5f00849504ee98b861714774562d8b8a17c2b15c7a9243e0ebab14c5c30be1589e7888ffd036e41b2b12cbf117ed588e284962189d614ba028c02f00a1540e77f8fe9036e4182575caf115de10f45754c3baa0630eab0fcfcb036e410ab0ec4e32055586e8ff810280b3212c01080589eb700c40178f5aa0fb00c4017907cac3314f403493eb0115585e27092b6a59f1bac967938ca87f50fc9f15615821611d4a8c4bc998e250ac5e456138dd60c8ab08c4e92901583e3048276a6e34dc42d0560da7ba4d827cac3871f29582e0b086ed0952582694185348b3f1bac2cf56078dd6167c9c0938aac0b0cfc19e83a0ac071924085847708a951de2799476ab57093c16d55a1ab4256aaaacc6e5087a5564a2c5601849e135c8ff4f8b870e3e2aaa3c141029202048ff46d38daa1b4c2a781df2bb601dc0a9412daa8e04b416155ff890a1a6a314cb1d0c5157f624093f2abf704e42584a7585d60bb453a4b47813a026c5a355b785ee56daae2d5c5180d57e62a28578abef058425455f58aee136a003c6e50c0e10f400355f389061a6aaf8c609054255caac2c0332b09558617f92d693f3057c04849df8dce55824e9c9df05e60bd44e949df93be0bc44fc437386e6011a8e1c387238557be9389238abdb05641789572abd7005c04953ab8d8e1afc9d5420d814a0832af4c22f283d568e01195a2abcf1b5436986cd052a55bc0a94bcb85d62f2aaf2c1d70101576e03d95daabc71b9c18f4a7188ea2ffa527ca4f16e62f4c1758a70982b1b943738c14aae71b9cab940a98152011a928c031003e4942af0d1af04ba43c2aefd16507163c42aeec2f71839576e2a781deabb314441bc55d3815203bc0234a67897e574a4b9c2670efe1e724b7c2e505e20bcc533496b92e625bcaec843d12d525ce4b989c2abb311044b752f1a5e214441d04973935e10ec4b9496f935210fc4b74bf1888210f45f855d7982e575621d8c0eab5b13acad655d38982166aae8c47718a9573e300951e8243056417895bb27fe04825b2c2f105e62aa2531c2f105ca2992527ca63149e0b9c5b24a6385e20b945314aa785e20bcc55355cd8a9a0efa038c07100de054aae5c2c9049531d6117942a98772c4c21d8b0a985f30bc63a843b187530be220843d185d57261a1833d0839571e0bd817d12b655d449e55b78c9211dc08595b6ab8b11dc5ff55c38326518aae0c7d10f4556fe284852eab7b064c76755bb82b20bc418f55b9899613442cd55b7824a1d063a092faab6b0a4414780ef252d56ce6988466880f101c21a55b182f205f414755af8a12) (ReplayFast.packedGroup 6 0x27494f4c958cae4b5a643d37126c504b6176812c96ab064c04d858310ba4efc0604b2785622c8e30986429637160c559c6e925a25192555c4c909a20944ada4a6792aa254400d4a5f8dc21b9c63348fb94ce57e2463c6cd2c620a4a2e5c5490781090e1218cc88b8f56a4a378152872313ac18b8578863313049084317899213042964303899a1314296423f899e131c296423d89aa131c2bc423b82f65802101d239175d071e26483c0833b50d495a9582832f0a9c17985e904d50366277850d072214c206ac4fd06a5003606a8d25031e0c3c1888313192a003406c8de504b2297a06cc00d192a035469281e303ea07dc6c38ce31c3e35d490e874f24be568c12e82551c461d246e2400d992a0354692830f061a03646718023001a097412c82551c4637946e2874903c607dc6c38e1f09c6568c3a98817032b0c043328d4481b307940fa8b22801b325406a8d25061e0c4c00682bb1b0e534c0f381e51c0a387c671853b09c6497c11d93950eae0bbca57400d801a063c06a8d2502e237940f181f503ee361c6718e1f0476497c963874f01b206740c988c70e09036606a8d2503ea338c0fb8e1f24be1d3c0f18d87258e08ec0c78171062223ec3828195156500361898311031e03546928c9502e2003411c823d163603646f281e303ea07dc6c38ce31c3e071c271925f0e9e1d2c0cb8ab281b3325406e8e0b061a0c4411c8b550d961b0c17182bb05d2361c5ad81e7082a1a7206ad4931b522aac643818f061e0c0c188830d0ea2371413981f119c607bc0f981e1164e379470f8d871746094c6bc83170632080c10087670ef608fc12080d901aa172c2e392ba992b524c6d44aab8ea22aaca498da9164f07bc0f08b23992a3792555cdc5061e0c44189830d16462c9c14f8aaa9c670f3caae4e1789c65394ad14d9781d60c446cb4dd381d60c4430e8d978dae0a5416a95349ae757d434e4d458a7a159a67ed3e91af932e60b980690e090156002805525fe351202ac0551c2e0fd6906800480ab015427483f5197238cc67e859d000a212c3d688170b663a1492a81e51b2d33f602a849509364aaa1fac00500aa125424d80cb073e5c9202ac055197200141cf80551972034424a849b07dd015667e8dd31d0e0154725800507ea483470b43f5a7be365c03484e7004638cc1fa8c89a82a212a1fac49b000a125464440559ba63a1c2738cfd0046125424d806b00aa00140db8d730a1e0fd470b8e3310961ecc394808b191302e42dd83f287eb13bc1cd920880ab3224011849509363e0ca4087571c2e1c7c00284ef00aa02e41fa405580aa0e0c1a9548189d238cca404c898932126c017803119115c9e1cd80049ba7374c20d8e1687eb16ec1cd83f49ba713a47199481000a06dc0dd8d731ba6143c2dd928eae4b16ec1fa4e338706126424d8387000a5c7c719467d8dbe19f2a94c4f529351df6274838b290104b614e822f0c9617a4096877d2a5104b63c18791025950c623c815b28614a0ea3292832c255c8e2dd86429d5317fc2fb84da9d3b3a74754825d1d315c861928fe8ae3f14341bc571d8226006ab8dc4f30af15c6632c84db076611b2b8bc22706015c562488a84ae27045433082dcae230ad40b28330ae1f21643d28320ae1b1434a5452858c224a12b85cb1d0c4d5c2640a9254ae0f4e742e985cf029610d2b82c2b504555c0e2c695beae034ffc18f56ff828611ba9dbc115276d196632c865d09b55bf62028c548fbb1f740c656fb89ca5552b6ec4e52db95be610792b4adef151c2a48466adeb101462056f383e607e466556f1804a5b3c3df834caddf0994a5056ed80462102b75c493091e01b42a183b0ad9b0ea4b6696d6add31bdcb4c56e78df25a62b72c39314415b66b6c874eadc714f49c956cf8926123cb674cf1882233c2b70c5c504ba0902b6fc4111cb15b761a693672db7170c247849107fd5b5e247848d2dad5b662e1848f09221f541ff56d5891e12442e196d5069d5b5e337847aadab4d9c1ff56d38fce1ee21d4c493091e14ec1d456d183e63a52b67c06b07555b3690f87f2ad9707e468456c9827210cab63c61125d15b160f88d0880b7016c98256c38a760ebab60c01d00a95afe37c9312aa770294a9d531182c24c42b5ec5f50bf6549ab5dc3110c261b5ab5cc6eb2cfd344e03f8d12ad6b0114b5a56b78a46147426d51efa3de06caad2d5a51d755ad628c837cad67186421b56b1a7c2093241bc4e7106d3bae7758ee7070a3b92b57c5db0bae1b5ab56c4f506a55aae28781b0ab1f563c97d539d8ba2173c36b536d82ba4e726e8c0a526d9373e6e88dcf02a55aa62c3819310b95836376960cad4f13ac29556a5a54a1e7418d56a38dd658360b0960cad43183c30684daabeb15bcafa538982ba4e22b4fc61326ba0acc9bf9470ad3b160439949d98c3a2762b4dc2b3274d5a66308863aad2f14a4a73523599f248d46775389a7120302b4ac23104f15a462909690a8cb1ba4a3254f78dca0a9ca7b9458ad270ed41ed56918a4e4a6ab47c6ef0d355a36371809b2d174a343b6928aad13184415a94332aa25a1e1cb8a20ad0b1acc2d256838bea5472b40c611086d50be14c942eacff160c04d93f0acfb0de4aec967b8a2a1b5a8e1d5490a552f76a428bdc9e5f46bc8e18f2eac0f1be4258560182f208629e7d3cf0529)) (q (ReplayFast.packedGroup 6 0xaf4262833d099a0cfc4449209237d232690e92e4917b532caa74889857a259a443c263271921f62748f8290df160c2c0885b91de5cac4bd482d89c2158c925884a857b235c19f833d074216ec43782bd14ce0c0c43c8955267e20b442d4879898a484242dc2b52a0520b6380816b052e0cc417c88d7120a0a6cb4f8922857b21bc15e8297269203ac41688cb05322322416c0eb054a0a7c47e42bd90de0f744ce9733117a1bac182831507d20cfc19e83a10b760c0c115889111be221c44488790b02182c2d29223104a20b432387870f4a50aca83822d057a0b8c42d887c91bf54444bd48bd867e0cf41d085bb1319224607582b3269121be19f833d074216ec437889114ce0c0c3a482ff05f2252445e4891867e0cf41d085bb10de26fc37695f710161e949b088e3054a2452437c33f067a0e842dd886f11220f84112821d133e299c181933f11be23d405286eb251a2084953928b173224c2448c86f067e0cf41d085bb11221bac36e89cb14ce271c478c2ff0e912246437889111e20c54448833f067a0e842dd822b11be5cac4cf9511054a2442478c95514ce23d42c1809b11be169441092a7251649ec498486f8dd223c4afb94650952299c0ad822510dd23c6374833f067a0e842dd8805104e16942c185812e8e0f8410e88f0ae8f0fccb9588eeae8b1134a53562b80da150cb1557438d8a1a72a27c42308a948de0af944f094d10ae4078423085648dc22a569d8dc60274b4e5741850a06c2b9fc15f18f5267619f83430922124cb98899cae7b15642d149cbae7a270c37489caae7b1b8c37289beae77593cb3086752c4d255610d8954ae730bfc3514949939a24544a48739137d5cde8198fd904ae3faab9ac341068635024f8c44113e15cce19f83432e6303b4219572f8de62192399c15f0dd21ccab96c5fd2b91299e00a801914cd5cae2cc833f068202d41ed572981fe1902352c0b50d495c961328fd6a697184c147934b2b695c4629496e8adc70bd411b548f846e25bca47569ba6ce100a087c10f19c55a1634786850dad58d61e78d30ac530a9caaf56018526145430e94a8871b0e349dc55e5855e4c9aad4c2af2b05401608895e49f0f056c23a932e9e8f3e1c7a3802520093e1e01180271f0d567e03e83c2aa6b145430894a8a9cb15142a386d6a9c7098c12f918aa95f1aec2f054918c2651caa40c4c129c5508636686bf0c8517eeb199635201917d62fa85fb09b52c9e37d8b26a82b0c4c056807d02a52f5617b8bd499b31bd466c540d8a2a18441c05405a5ce0094a0a53fb88b212229f2c33f06da567c26d53df980210f45fe40a78156029c1df539589c20d1a5a9c2bb16a6073a9c6c4e927f54dc63088434a5a3074410c41eb821607aa955c15b08ea129a932d2651ab1484e075957c9d0f1874a064e8583b2197c170481185da08bca1c8811285539d60178e748407080c9a14e7983c2086273ac1b900ad39be00880609cd70f3caa143ef87de08a41f64e5780724912721c55108b60f02711c3cf2d69382e26584c30a55381622d888a9be316ec2994db38a1e482206fc0df0e892f3e5e783529b23170c41b4d3b8022491267ac3cf06f92e66309969a96cf181c21f862a94a30b9c9c64a418ace484c97247498df65c420f5c15b08ea4b24a028454830f07ac6f8818703ee39d20c3c1eb1be2061c0fa8cf4830f39bc69d84e30d96061c186830f03d637c418086c30ab21a6c52086650296053c09e814506224e542b3881d04961d646d995a304aa1d246e74a41861e0c4c29e853b1b22534c7214187948233d4186830f03d637c418086971cf21a6473a84df0cca061c00681ef1a76008c528818d0eaa207c20696291cad294618783111c0929060f581f51be108de520896f14ea29620f5c187001a105c1878311049636cc0f58e7904b60b8c36586c3061a39ac34f867316ce2dd41738a5083d7061c20d800c833f01ac5cc4187830e39d40f981871cea07dc6f88d3b292636cc12c94a0832b13ac2d88578830f061ca498db2830f065471181eb1b221384013819f031a1d4c40b81951c1639e40c395531d09061e33282371be20aec0c34237861e0c34180419f83d636440138e0b1cf213840a5830f029e04f40a2830d04b209546f88dcf06021d2433296e31f0506560f58d9119ea3a1c69d92ab1be201a4012853d09c20cd40c7830f061a065490e8d752a9e067ca489394833f05c411b82350e96067c3824195861e0c3440a8194a55735e412c921d0e9e497a743ccf503d636440f78df11c3f0aec38341eb9c3e00940138cf503d634ea70fc1e31be20c4c18794d31c86382c73c84e103ca33d470f81e11a75387e035853b04b2497c9ca87570e4e023c1778187882a061c72b4e0b9c16364470f8cf525ce1ecc3ac8e871a7639be97f8e6e9d0f0c3c1888e0524bd387e0f681eb1be25bbc69d4e0b9c16387c72b4e859c86392e03a854a9c17392c7058cf49c973a042088e6a9c17382c711c1f11a75387e7058d3b292636cc2e280dd1c3e4b9c0f88cf49c3f14f42708335031e05c43d4921d0e9607c467a80692a9e067c01287049c170c3c18894a11c0b09741258db29bcb08bc8674dc589324f926d4c4c30af1361e39c8b8c8cef1b8c3cf87a1107e209cb42862a8bcf179c2ae86769a4b0274a10952299c7129ca0284569993) (q (ReplayFast.packedGroup 6 0x1b7c17b8333004a58ec1a490270f524a8490f8128866701ac19e8343200e38248d380230cd2210441b874f0972487c1e383b081bf0cf41a180df200e469c132802309ce17cc42040df80d612441998343004a0d243d487af243e207c1d783ab096612e425d835b079217b43828e6701bd06ce21d815b08e20cfc1a181b300d621d401283490f521ebc90f87d5103e0ebcb6184b3097214fc2a084030cf617b48c189930bfa266a201c15b092211c42108423080637ac06d81250e6e10643a691750dbe17b243ac33d067e0d0c8af842122b9219619f83431efa10847bf480fa96e55e23f7c15b02164cba3c5c2f505e2245a3a2c48f026a1d1440787ef289d1ac600a8471032a2622252c74914cd06ce19f8341068645ac2109176832b042c0ad89930e92299c376890505e24cba00ad733002900ce309863e802b22bc0ca84190d620054266878b062a255443281b3064a135c127833d067e0d0c43a8625208e43447b190d321aa3f340198507070a1294210956290eb135c12790df11d60a74493486589ae4d94157831512aa4cfc993478b85c611c453382a70dce056418f879f0f461e0439f8197120e240c21e88b910ea26ea358c19505c611c41a083430d620a5c1928a670f160acc45f87a70f461cfc99b890712964edc4dc47a78f4e213cadd89c3139e1b64432478b864a299c14b82e308e21e2c45881592d4a240e1a08343266e241c4a193b713491e2e53382e308e20d041a1878b285622840ac831b0f461cfc99b890712364edc495478b94ce0b8c238878b0f061cfc3cd87a71172240c48388c30dc20c7245cc2e308e21a444328485117226dc483c15902160492481ca6710ea26944dd892b28561e0c3cd884f116923f632486e10cf121d61a08343276e0c02358c19505c6135c1a083430d62093c12893b710ea26bc30989a51162042c20c863f28e21b647c389a890eb106426b8251058e0ae419e8341068621d447e842123963e6481390c71192469a47ec33d067e0d048dd8f97233e406c86088c980d6008c27485431206495a43ac33d067e0d0443a88fd09ce098c89a8f71213a23248934903a98a1ea247ec33d067e0d0480190131f8623f47a24875867a0d041a1842110ea098c803901d1e923f1c47ec4e51193555446487a890eb0cf41a08343227a3f9c7b990a1225201ac2a181cf070a1d8c6ac46b1832a0cfc1a189830d621064475826310e923ae19f8343220a10848804875a1a6108486a46b1867e0d0c7ea84211fa50c0e0118d90832b106423881952e66242a0cac2e309ae00641a0834311fa2274127825114464edc4868195087e10ec5c689110566184ca38419591d6042c248833d067e0d0c4818303120e017c43a8157032a049439b86b10e2a109448a919891d70c14185895511d5245619f83432c764052358c7ed0922108421486b0920f042c9a4927b1222299c3768f8686070cf419f80ff05660e845c68303087a0f9c48848fd868623f44838915084224c248ac33f122924c6b1d8fd4922b58ec7e9490791fa0cfc1a1843f070a3f4c87d8f67220213a42e193532aa923f619e833f068643bc21090ec91eb5144a3648e388e222bc4c2899b02b2042ca5b93a091bf051c36b4869804e13a46458c768d2f13a48e0428f8c260a3a33ed21f0f525552036c87900d9134e90e9708894b13a4aaa42bd84be2faa0cfc4e9152501b60368383057a034415e801500c1065604e84d3120e5cac47540a3adc6523a036c06d057a135c0cf82e3120a22bc25285e30cfa262434b80a301fe266c17f82fd0d2a299c12881948d2f26242f188af05c60d041a1869713361224a1893b70c96250233ec4a509ae131420c85c9a62a5afc30144a5920a0af407f8868832b0cf40ca912b04aa43c20cad6111ab20a943d68195229a205caa940a382b60cf41a0834308f21b7ca18867d2352475c8e6959b094a1724051840310024a949da486989ae0cf41a0886904c6095488591d1235e09446ac82b9058e1ea446490ca90d3135c19e834111ae44ac1288d5905720b1c3d4921d10d1235e86b825d229d21a689f92e52145067e036819f10d1232e91d846690d30cf48b08d590f661d643d6881709ae1314434918b1196180c4cd8419115e461423c96bf1311232e1a1917f068245e419e91610cca554c8c48693230a5cd48fb4869867a45845f582bd04c603fc88e419f80da067c482826504be0af420c80ff229d134e04d80a510ea0f84483419f833e24121d6c2b3049d065615e83410329067e45782f705d60bc44cd894112aa299c32b973511de4b5c9f989850aea26244c686e925aa54ba0cac0ff227d01b60368fc9075a232c7fc833f202e0d0c8128341203e0cf480482bd09a6235c7a5806b032a067c46f90291fd2106407a8349205e10cc3d4826103ce487c434890b205a33bc6ec96c2832b1c8c394921f0f660d3425994c7032a40a246fc0ff0579235e03681e51f91232e19e9009004a07947a543ad80da078c7e4406d867e405c1a190250682407c19e900909ae0ccc0b9806d0a86232c3b492e5057209447eb82bb1ff2235c06e83490f52487c3ea8705075a0d6c66648d7867a402401281f51e95232e1a0901f0a8601b41a19025067a402426987b10f8e0ebc2269029068e0656272902f09c240b48158693032922261cf852e857b) (ReplayFast.packedGroup 6 0x5dc0bc817b207e06dc7df4937844e24da4a0c7d1277122fe00988be92775a3447c493782ee131c26a817b0af224c6af581fc9257237411d817d02f2064caf2892c924f059498348ed853e4c9c496423b91da087411d4923ace6452a48bc17902ee245cb90891b83723eca48bc17902ee06ec1929502922b16ec296491182fa05e4993490d843e0fca485c0ed2d01230e2fe8640824f1ba42c0812727f908ee11d821f11d908ee46188ed04760fca482c09d2711240e0ae961291ef0aac26b48f3809e2212477c17702f223aeb218ea691d33d5c79f81b71d3d23960a4821891c705749bc48c391da087447688c3043e08ec1f848c3abd6230c45588e3132e23b411d89770b02086c4588951127e0b9c96748e391da08ec4bb85810b3a05dc0bd8665047a086c0fe895105c64b3a461c3e7131508ee05a8599047522fe1f38060917315d40fe82292bd5134e269954e916b46447fd825d21cd22c60be817b05fa4caa457c1f70d35229623b890690b321643d293a0914311dc47e489d8f421564a034899a0e240040db8f148bdb04542f648978b260862442c6e7271121e620a96c6881f1be420796be87d70faca334875802a17f436296912a3921be0b088698b02135a432cc3914fa11dc618485b8c1e146a42bc6e127920c723e7c6ed27111eae1798a8e8f4f265c4c388ab12a21e2e23c91ec8e8b0b743a1c1e305c11cee00a865b0cbe5ada384cee91de6173479346b18042493a33dc2ef16e917ce0ad815902ae281a2f6c17d02f6198417045c9880a5b1a29fc5b703f9135e375950e899b13ac2bc44c5a2ca0e1c78844bb89ca0d32259c6f7297d12961c3913888571fc49df885c88475824a3344038d8e1a7a1feced504e63b021f5d2050fe10f1e30982928763195c17e931c87571b1434f43598e12015a1a1c35907fa4b2a1a0c2a313f10cf60b094f685870bbc99a406d85b20b6c09b86bb066100560369733075600544c440df907e189a00ac3b1002a135c262833d099a0d0c24e843d01be25ac45f841d171a180cb9a89b905860b8c1788a6702ca1bd4198822701fe4a3cb0242c3ac2a4a943ce82c30f4e0a9447242c38e761e1c533816512aa23dc26b88e5267e04a449b80eb055e0a34aca930682530a6cae140df802a135c262833d06820d0c094841d078e484444b85e3113a230c06f82c312aa299c44c933f056a2e64450824f0536064c831904720ba417c82d88691f510b0e1a0834302c25674152879f2a0a1e0445a826b276e08b4452935d045e228206fc2e301bd04a616182e302521d2453382f1078e245a161c2c3002a0d0c19e841d0bc60f241e3899a879311d40ad86df2b350f1e00a972c85870f1c16186ed0dbe1ba453385fd044e27321e3c0152b910b0e2fe83b1002a0d041a18985276e50b423383c726fe0414323847926ba245c4a6893b045e039c30588e905860a6cacc8794878f178c1a08343276e50b4233937f020a191c9ae95190e6e1cfc3c888570cf2245c4a6943712750ec600a833d06820d0c458841d0bc6242c1d589a902b60ec42fe89b308f21b7c17b959b134a4edc4a1937f283e4d741178926876322c41d589a902b60d0c00a833d1216107426b84c5135e180c3729735134a042c23a92ab265e0bc44aa8a6711e6089c96989aa87570d0c00a833d083a135c26285c88693106431f401983ea1d2200ac0150032152a19fc2b329210cce20c8640860711243d58348802b21e400a41b38dc24e220cad3b7091104a617182f5094900560d98129002a11c44c4843d0876264c4b383030bfa1214457898502b6042c1998529131a065417186e9265d0cce19e833f2e520e82181c22d26ba248c244834106864edc4a0822f120906ce0d9848702520c0c1f3899b07d222144c6886f0dba12044c286490666124423888af02ae042ca05842a8667027404d885a860704a400a8487045a259c21f849108e212044578993130a266c9ae864912460c243058333110a0fac1f2898d12f621bc36e83570e9a1ae439b87cf06050cce07383090c92042c0ab833312f65cac1f188ef131a160c04d86dd0e890cce0ab80e70612042c248809d06ae1d0c38a87d30e6e0c0e9dc88ef12aa0bd448341b3860a0c2c4aa88ee802b005445740df8e92299c179889c802b0c0c06f8129002a06cc26b84870902266c20c88e3120a299c2f492d911d60abc12743038366241417b8487133506ce06f8129087a2622094d7331305037e09480df002a121c3c58a670e92264a094c0df002a264c240848711c6129206fd73308e20d041a186b101be26a44d2815b276e12144a1941f1365037e3588015067e0d0c4c4843b01be219409481b308423d1413284191f2d06ce7a4826508323e62094c33d068604a42108f492c763e22094c33d067e3e14b1d8f4481bf10ec19e833f06820d0c0d980df02520c0cb1d91a10842465a181c33f06820d0c8098421203904a61a083430252108480e82650832472a094c33f0682404c13284192375037e21d80df0832108419e833f0252400c8cf8265060504a603584d7067e00941a487a90f661ebc90f8759103e0ebc25984b9025223ac80d9479057a0bc489d824f055e299a094d2a105ee17b206fc43b067a0cfc1a1841901be46f480a919902330994b1d40df80d6046421d815b09220d0c213842901be))))) (q (q (q (ReplayFast.packedGroup 6 0x24b20e2c25d20d2106c973905a82db02840fa81f700be05f40bb817902f605b40e28fa9208e40f47ab90670046536c3918727243a1d5c29841c582da0a6c14f8873044a24020b6c05f002605dc0bc80b9038a0a6c10083fd02da01841cf8fb682db05dc0bc817b00be3e9403480a103ee3ee40be8fa7017208ec0ff816d2c723aac06e85bb009601341ca839b0456245c7d792b905f20cdc66988ff0f5208e438243fd8172071410080a103ee017c0be817702f205ec0dd88b11d8658e41fe8ed110fe03741ca839b1d9a3b2c6698ec89163080405081f700be05f4009817702f205ec030839f2ce6414c8219089073a0e5c43f907519a641ea100c0a103ea017c009817702f23cec0dd8e9b24863d720e2c0b900be004c0bc81c50402018243fc7a90f6648743ac85319aea08bc92f4201873e41920e2c0a103ee017c0bc906702f640f429e81f51eae05dc7d480230476026c7629639009e03741cd905b249e20b436e968a81bb131c267920880bf248402f80a1129a0c9414b80dd047607fc11588bf0476131c0bc84cf17320f9c29885cd040205a6441895112ca23cc4c840dd80be24840bc817d01d60a5435e83e9129605a4050894d064a07dc0e2823b032605dc26384b101a2593c2e688ef06a65cbc208830105721c1c6ba87670ef603740db8f1880bf02844a6832500be257443f822912be1ba411d858302f205f44908e8712b20a5c0758b99052a2584302843d144a18aa43fc0a1129a0c9402f895d02f205f44908e8712b20a5c43f815f1732001c4b0488f820a049202fc92102f205f44a6805f01d60a5436286bd0c0a2e6474382971162223c0b08908916302840fb82e302ba0c6c3cf87a3107e1cfc484890f13821b9c31385e30bd22714458869b116e2514238933692130284171831b0f3e20fc0fb86ed278e11c44b48909135a189c2f185e90d3626c24b4c00713211e9e918830080bf08a40bc817d12423a1c050894d064a0a5c0fb8013099e03ac5cc8295047e25ac4b3805f07c20e041d0841b082e4c7c3d3496792ce25c44b6843d12d125ae05082e32c1626f44e086772a0d259e4b38441087626b24b3c9c1087e269a4a6c911124308ec0c98920929308a411f80d12c71251e270834a8b9b05e40bd8177048f587c76f40dd82fa05dc8038fd101ba17341234943804a3d3249fc5290c22539a46fc14511bd228617a88a0927b0aac43743418c120d02051c315014524ee3718b6692631264b83492b8caa57fa489c161250523860ae96b89177038cb4a48b9813a4db213ac2751d9d21f6013887c914713a4b1e405b81d2016a43dc60d2d0521b63768c1a90d70e3c5e7478d802a07fc11d93408a6b056c99744d588ee566a160c2a72bd90afe248878c84eb06ecb1b420585ca29d2064c15d0e561cbc95387a110ba1aa419140a1847607fc050897b019208aa050c4d526f60282064c4d527aa02860be817b09aa4cac0508205019225ec050817d02f61354995894711760bac48940c984ea24c406442758dd208ec2c1886d01920c54050855918f614d4455811f2565032606480a1114e05f40bd84d5265624f41758900840b251449d88b6819305ec26a80a102fa4cac0648943114503260bd84d5014205f499582e712d50286102892112ce135411d817d02ee05e40bd892b209208bc05085831172244a050c17d02f224ac824822f01920b0415f823b10f621b4246830b014221ac105827511c2089c48042758ee61dc409a82750d7121ae11d809b0a6b25441128882838b005c2a540a182fa05e449590490472032411d81c510f605dc00b817b0a6a026c050894d02f205dc7d5816d03f23d64011886b2a1114d629a92a9041524ae11d819311a521b60b0815f02b6229c112886c91c31ba4489487b840a24b411d817d02f61354995894502f223740c99049045e243a2d1c613141908164c3820502fa05ec26a932b127e04244554205929225442d185350f361bb42468179019208ec100817d209208140bd84d526560c2c49f82c10e9a1814438c0eb0529168e246894902fa05e474384d504760c2c4a881610a6a1e7c3d1883f026a03841468295052e1af43628613278e11c434f85e312fe51644c840c98192089c06484d5047621ec44a88dd11c208942c186e910e24b343b992a7100e20849b192ab0b4611c446d85590caa4b5a43dc0c902fa05ec26a932b10f6251445b892b12770bac487492b82f205ec495903e90f703240be817b09aa4cac11d82251276251c43d85830dd24b3495388212e7a261249dc23b02fa05e40bd8749129208fc49d8989032608bc81d498982f642c444f82eb11f126160648931844a05dc0bd8930819325444b380c905ce250e172889a819305ec0bb8fbf02fa42440bc903f047607fc26384cf12f608ac4698943036a3b6484c90b1019214b49478f610c4242cc011898384ba528a4bdc17b02ee22e426a496b85e223fa4b3c17d02f61354995893e92ab191c324864b2b8d24de172893690b324e44aa8859113d255644f8919114217b449449378532379226ac177002e05ec4aa8937047607fc0bb84c709aa05ec1158579019e07f24aac5b7129b152c0fe494b8452131c267894a91db05f40bc831d0a6a0a5c47688dc92970fa42974937844a24da49dc8730476244c49d8b8c929305f40bc95e49287) (ReplayFast.packedGroup 6 0xc1c24d8c430916161c4bf822718020b940ae82a70dce213418f40a5892a125c62a864d0936310c24c8c4d029a1b3c114821d044a317459f8c0115f6160405282e50dd60a94a179507177a1e6c9538791041650f493c490d892a126c05c8985121a2cfa4c2c4950936310c5c4858712fe089c6008afb05ca0a94a46819103262e645de497f8172125424d83f292f7087c59f48af8bfa22ba4bbce6904ba36c24b8ca7114d525b66f98d3f04ca39f24b5c4151c8e113472d4969855228ba4b3c495092e25964b18c6118aa11dc544496392c22a3c2398a8692c311d423c8c5a92bf125424b840a92bb257424a849b07d925762dd800492b725245d049598b8617147078b091b59255ea8b950092ab54dc6a3495180f60404b36494da56a50d22f8c5c509be19c429e85f1105e48743bb8b5291f302bc47c470f89ca19bc387834e929758ac6ac4949949a11dc5ce49458f42209c36e928c92733cfc7bd825d1ec524d6308863e92671ba42d2492d813623ba427c477109d24a60ab95b6924b1ba42c1929c9243101421948d380be234a48ec58309ad24660a68151008d245e021953c9223149c29081c4921f1ba49c749098bf2102420e490184a23d9247fd30d0a1e001247cc0b30035213e0859351233a213a479c10b02b6338a477c15f2665185621894350c2a093a476c21f29a52306267850f0a1a22fe023801a916f051c6e948b3859e0c02106c587041922c624084b10272512a444c50f111118a6288967a8beb0a9c3149488802b00542fa48a7802a57d2450c0151d51227e00a8d7291370054b8c4659802a1962449c0152e39220e00a969090ff0054b3c4879802a5a8243bc015277521ce00a96bc90b300545004857802a5ada3cec0152c351e2600a95468f0b0054a04477b802a549a3b8c0152a811db600a946e8ecf005497b4723802a4fe236fc01525bd17b600a920a8ae300542b845cd802a4ca2298c0152585136e00a929a881f005490043c9802a47fa100c0152405006e00a801a838b005426d416d802a48cc2a98ea882d319bc2b2405f8142017c0b68297064a05a413881c50bc60adc31786370bfa08042f180a105c60c042f6853112c6256c23b83c90b9a2574a31840f2d8e25622e6c95501420b8c11d87850f1220cc3b892eb0cf237444af86df12ae0f8c4ae45318bc60284171815906361e7c3ce87871066518c29888a1132d14c643c89a2840302841718301114e226c46085ed1166541432488b710ae11c4b5f41c582d209c40b680a1064a0adc310816902da02840fa81f700be08ec0be817702f205ec0e282011eaa41547d3903b0046137c07f904f1d8614c48258413082e413482885c3051d14c6034853d071620b4181930119110806310817702f205ec2e282011f4a3cec7dc80ff1f663aac00e828f1f6a105c7d68707071608bc950428fa9d253e4746420182f2260c011801f01fe3a6a0e2c169014207d40fb805f02fa05dc0bc817b1f76415c7af908d208a21fc973907921160e6c06e4169814205b4192829703ee05a415981c50402247405082e3113e056418d87a30e7e0a3c377972f125624b4b0a8928851f227c48e80a105c624e414783010cde17b44838928851f247405082e306020ae442c420182d205b431b82b302ee05e407f84192cc217f4b5f889f040224e20e2c16902da0acc47c80a103ee017c0be817702f23ee482a825d211a03fc31b964e82d3071449a823b00be05b414b80a1064a2584147879b254e37444d0817902fa3a1c0b482290a620f944b5453187ca0f844b3428f81420b8ca83831b139205741148892838b02840b68325056e07140b4c0a102da0c9414b805f02d20284171823b110625444bb8587291908e620d869a82d302840b68325047607fc11583df014205b419282970476220c04d8168838b05e40be8e87014205b4192829703ea07dc02f8177045208fc0e280eb052a1af406885cd11de593c147823907c2259c4b58950851f05e4050832502fa131c1f4937d06a65cbc20c8301057235d4383876720f2412c3bd96e0847308a4050816d064a017c171823b182a08e4476879b254e37444bb4239814205b4192805f0476257c4ab8dd10eda4dca0e2c229047e017c0bb81791f6d05b60b6817700be05e40e28fa90a6208e448888f8847305b40bb805f02f207147d485310552244449a41c582da02840fa81f700be05f40bc817b051e08e42989047207a3d5c833887f038a02840fb805f02f205b414782390a62419c27181f51eae497c3a988170e4608fc832472382f205ec1fe903c8a630a6c1518b8c851f05b40bb8179129108e6488816d00be028426c817d098e05e449a8239044e0bfc11f88f90c06414c12e82a922b108e611d887702da24d4050805f05c605f40bc891d0556057418d86e7208e52343cf88f90d6620fc12e862682db05f40bc828f02da08e443985310e4521ce11288728e4721dc3918873923a0a9447c47238476026c0bb817902fa017c7d38d0f0616028411382f9126623e448c889f0b06095c084815710ba3eec3b98415026a5b1c7d88fb3084a2492298c05f02fa004c0bc81bb11f209541528ec320a624741129242847305b40bc817d051e08e447c43fd8b3a495211cc05f02f205f4147816d208e05dc7d4825d20d217f420c889f1272418cb5f820188f2)) (q (ReplayFast.packedGroup 6 0x188c06d94271ad9036e3d787e70f521f543da814705c61cdc052849908420d7c20083ff0886036c988951b1f0e2a5c1138a6c863f05440528055082e24644d18355078605344df8699091636f468b8c851b6226946d6831f0b86007c018954b0f521ecc3d787b50faa1c843f3836306be10041ff805325ea110c2818505013a035c06d815f0c460f2c22892ba923305440528055082e0f0c4df869912da25ac4ce8919134a36b42af8d5a933b389c663855f1a0525ae1c18005133a32ac1c58e029233139c0528055082e24646538d7712af007c0db92c09233139c09f891912ae157c00289ad19be35aa4abccab135a001248cc027069a1ea490e89a7123225ac65549198abe334400289af12ae24624d7c147027e126424d934304fa092c98182b9058e07fc97c8d8c934f07d40a3496d82a2029402a8417078605344df8d551a7234a46498e512a960e2c3d487b5132600121e1c1511a7e32d40528055082e384c1e18d4b1c5e157c1c1899d00090f0e0528055082e384c65a801f0d3236d40a3813f092e126c4d194610f521ecc90e8721132235bc002827d19be092c127930300220b1c26881ff1b260f0c4248e4682a303fc09f4147937e25b44578d55000a39f434c8dbd02a204fc05280550936105c71380271382051c663955d1c7e0e14a3087a90f6a262c4d98d80828f25b44578d55000a1a646de813f0d92051c0db89a71b0125b64b68df3027e03fc4d749b38072337a4d7c96d014a01544d784171bd126be4b6800519420e2caa587b30e4222bc69186991b4e04fc36481471322269c6b14991803e00bc0db805692db0014457826507ea34a434c8d17027e34fc4d787a90f6a2644688850f04fa4c3c4b649af827e552c07f8c92935700941a64991915e099469f815107ea34a424d896d2aba34bc1c2898a92db09944578c9302a20fd469486991a2e04fc364814712da552c3d487b5132234444d3c27d26064cec125499199260e2c4c9497f9926552c3d787e70f661c843d487d50f6a0e2c010899312ef320c2e180a5091639444e2803125ea10041af844300a6188c06b80db013a057ca094151915e053469c8e6904ca37ba0a6c0a50822015209fc737137e378c09f8dc304ca22bc68e413f8e6e50a439b80a500aa1b3c34c8da3029a04fc149824b0572105c6e481e31b061c1c0fa8cdc827f1cdc0f18d83137e0014287897703fe087c0fa81f719ba377caa787690f6206446af8151029a1b0409f81470d9e18fc6e7932119a613bc6e44977829a04fc9d281028d331a6412d8259137e25dc002473d871226aa34cc22d0e7a1cdc34c897f03de34724bfc0a500aa1064002869912ee4bfc69f92ff014a01542088d3901fe324c1fa8d292a961ea43ea94c9132125de97f8d548d330974052805508321cdc6f18e7d045a10444bb80ff134a07d468589a7014a015420c86991d2e105c713838b25ce157c3d489af1a051cf64df897f115e348a39bc8af137e26cc154829b052e0534360849509321b3c24b849b0c7e2724171873d137a31a46368c73178e2a64149961503221cdc9538dd104362d3a4dec29713660aa40528055137a105c20889cb1a7234a44e289c70009272e13181b51cd21084681473d93920b8c4e1829713660a9415486cf0d8218fc4de8049092a126424b849b14e6303c6058c13182e056cb0a843b0e7a2fdc3978b07250228224e4c6cf052e1b0405280550c7e26f420889b305520a940a68499027e0cc45678c0f052606444e2826304be37fa4e2cd39084239424e1c297136126ce4df80a500aa270c6aa89b31ca2104469c82970d82126436789bd0c7e10843128b0a938726fc05280551366098c68189bd082e389c1c2961093670a5c36789bf0d8226f431f82970d9e05340c88293137e26cc00289c31aaa345c130824b138a348a4e3c14d027e126c081955d1a5e0e144c596d325e9271617c8ace9387098c4e0c0a500aa105c713961107060e144ce8e3e937f029420c8054937b39f41318d3e93774d140d849b996de2dc42398b749293252423c8473149526de13194a0935b126424d89ac9367095c12a8d549363053409f8102935f1f54a6449ad8a1a0e024d5c4211316533466649a3934632d41c38e1293530ad4180497f92fe37fc12c8dbc934f1b240a383250e871d0c18049a5998e097464d49a387120e1465349a18a1e14ba4cfc5b32579267624c849b2e3d266e2398a32932f08641154993931626464ab8d2e931b32d464b8cb1131710849354989804620da4c3cce908392616040801a92ff09741328da692d7255c002496789ce0974b16495f986611d454049578932126c286839506f124362df85c3197e34e2457d2ff000921360f182188d2f1a5c27493c32b1517d60b0843d0c0e17d218fcdb1084236ba052c471063e259c36487fd109a029424a849712ae10f46fc484d892e02944b386c9063e1b0423886a10aea257c24d94ff0d3e12546f983f3044a25c4178896b150d19360c88b98863f0c7c23886c90d8222bc4b3431f85c6029424a849712ce0bfc4b88df9014a257c4ab843d2c5102962388495014a2f8c4b386c90d82051c17e946b03ce1a82052c4951712126c62180a5142a243462f831f167e086c10f8afb180231741549510863f126424a8c4d1712029450a890d18be181c24b8c550c9a) (q (ReplayFast.packedGroup 6 0x13942749617207131e6170865b19a101d603a83da906f143c41b4a9f9d4a3e2c7c9447398f211e42398a9e9ad71b3435f863e9ad31434b594d5f8d8a357a6b1c8790c75357e2ab8cb49ab71984aba4d558df625fa6a5c861289134fe5fc8b690bd22fda69cc5e9157534be49583c0992f0d9c64b4d29800a0dfa691c99d0355347636282cb052932fe3438cbe9a2f32d424a4d119f1e3e547534d0f81d2011a685c8ff0361340e14284948c2b49b430a4cf39b8a18640e24ce388f2291a66fd00d070a40621b6c36d0a3533761ef934299a3197c0e24ccd862618a49584cc7a8b6478a65fc69109290df6314837c996b186c30b81c4996317a46324cab890a119a653c89308d932862a88494993718bc31a8494992f4fcc1f94c939dea445c1c5911c991744848ca8625230d32168b2838522e1320e85d90bf070e3b7a63dc8790c791316262917098e71a7c362851b09b531b628b974098d31bbc34e4c5b8d8a1aec31e4c3995ca10f456f4c3390f2147a618c68910c1306e1ed83f28203139481c40f9820203e40384c13a9ce1904279887898174bbca6d4bcf89b61a6a5e3c581259d2e5603e815296ff224c2354b7b8cb2119a5b3c7d518ed2d4e9348168961308042194b07804633e2567c53b1c2d07260e48b8c953322841ff4a978a7655fa549c07d00f21b7a53dc2c905a207f253ac6c9049d29c636186d10c7d299e2d695be9497118c46f4a498cea1592520c227056d28ce29e8a40944b119433140c9819222e2511c11f046d282632a8116940f008ca5d473b861e1cec24a43c380d60f0a500d2710b4e33a20e4c1c9139f110421f8b96939b125434d830f0601272e23c847314f527260c982be938f044400d49c58c7e183412749c388762db24e0cf0d070e45b24dfc0f501f6269a4dec07d078126ce275949a936350fca2340c9853e064c06449af862203ac0a9446f822648ec23749ad87661974b7f83da858f0b1c93849a780e2024a4d2c48128961af425844838de6120c25846698db61ab43348626934713a4ac5499f8f1a08624cec041007a054a4c9d515011505361898311029a063a41dc6e3054650ac41d8626931b01ec0a9498b813a16049f8497f8c22190a48bc397086d001600289168c5300143144951800a25420b6c00502d925de002941492db0014a72496b800a5a122e3c0050b8d257600296b092b300146cb4919800a54ca486c005238501c60028070915f0014b574861800a4e7241ec0052cf920de00291ee8fdf00149ba477f800a596a39bc0052d751b7e002923c8daf0014aa446cf800a4b82322c0050c891b2600293e08d83001436f4699800a4fd2311c00510c1167e00292668a63001495f451f800a14c2280c0052465126e0029276893300149174497800a48b224ac0050dad054e0028152891705641739701266d0ffe43c863e80ab001448b837c800b122c00283ff00a9122e02a80ff0d821b3c4df863e87ff16eca2a43f580724e8a1e5c1932a750f0e92f802329310c7e26584c30a5d07265bf843d16f505365da8193166d036e283874a80ab270c02a895d01b65c9c70940db839232d44578d3f003e036c3ab87b128c1036e06d8bea814b12fc1a94055829a22bc64980db00aa0fd4b1d8ca680ab029402a831f082e329a18fc345070a25aa0a6c1c9029a22bc06d80a500aa106420b83ff1aa905460858f86829b029402a841713620c7c24d8005039222bc0a8814d079634a4aa587a90f6a264c688414d81b6139c0a6848a82a30b8c06d83c3171a029402a84110c4607244578191092a125c0a889c4892f383c2108d76892b036c05284950932125c5ca8b970fde292224dc9b10392036c0028499092a1404273814d014a126c5cb848b0a1e47b45b682af043606b2245c0db0915126e06d89b1063e0f0c24a8b8d087a293400285e3014a015436486c1092e126c34e84888a03029402a8411115e0f2c4bf8d288937267c2ac849501b6126c5c8851f173e16042cf83f3044a2dc2245d63b1ad1114610781fc8803130c29643cb814a01542088d38878718840e480db078618dc1e5801f073610040a88959106d100606d83ffac76389a1e5c1c9115e036c6aa890d2c5e0fd469443c38d821b3c4df863a863f072405280550d821b3c18f83c3083218ea1e1c0db092a12645bd8b7f06c710f45c6431f892a126ca5a41c9892a126c1c194b50009054606d963a829b007c0db9248828f0e0cb1d413f8b764c8206dc14703de0f0c0a8814d137e029402a84171232268c18f80db1aaa34e46948c9309ca00841a687a90f661ebc3da87d50e421f9c4c5897681b7029402a8417134626fc09f80db1c4e329c70780310842170c1e592f50fc648743da87d513160d8c2008d690a02002c13e81ad049607fc10782b90392362a1e5c147027e18841ff87bb0e4226441e543ff8c42051c09f898b0797509c6b440db814a015420b89a3137e051c17186990e6e009c274834d0f521ebc3da87e701b639a41358cc708424bd43bf803108861b9441e83630a0a189a06dc4e9004e029402a841713460d343d787e70f521ed40a3813f01b632c44c692f504fa18849e040db89d2009c1a687af0fce1ecc39087a9243a051c09f80310abe014c00280db25ea35b413e824b2606078c15c81ff03ea363c97c8cf281b7051c09f86210bca) (ReplayFast.packedGroup 6 0x186c1494cdd99ba0e828a7c4950c52187a89ec011022e2672839c1b907120e2c839513bab6a4c0a89ac4e122ad44a6276852ca24f24442a785530a014356a1a90d4a20b050c10c50fb822e0012879c2d1022d41660db9058a1df06ec79550e7a6860e826f9d15b1fde097412790dc923737cc48d50d7ac823fc286acbaf2afa5a02869d239175e10c421985172af9432e1c583851df1431e30994e6a18306740d592b5035a03c4b5950bf9e0219bc7824eb78a1a14ba48dc91b1d6d42cea718ff904c240ba84ecfe9223a09948a75099a9f64a225f6c2eb05ee2fb2848d6130646305463e506798562fbc17a8a76a0cb46c4a509030a0c746aca50902aa07740ec1bf4bdd9ab6078cb894b81a90a2f745c0505fa32645ec7c083c31ff941764b684cca01357848045047a08e402a82ac8931cf94146802801a8ec306fc3b088430c55413e31d88af12214136264930f112d411e8d9825d21e540fe81f8b6b148e0bd45c744538fda114a7d1d5811f4517be2f78fd0a027404c0a95045a08a099412c90f8a08b404412d8fd09f6315bc7d8503f8f56301c17b8a6a8f570bc43d5503ba5b618a2229c10b08a5409e3668d5ea04b12fc9aa501f84a256e448c436d86da136a80ec58b0a35406e8ac825d21b5337e66f902a96471be459150178da21b0c31e50159f86452a809c29502224dfa7ecc96d19413f562a683ba9fa72adcb068ac09f9b1bac4824e3f8dea38fa650c5fd2e3515362a68ca0981714f46054fc9a9025c6a7e3c6831f293a6e39b8d0a90f721ec3b38e9a9eff12fca5546358c6a3dfa7e1d12f070a44e263dc57718f53eee7cb84cc9f6f1bbc34f4d178622345a7dacfed2c7644ba7d9c87b114d3ec62bb8e9a9f5f1be41f94fa785a253841264f998c364e927cbc4c9098214ba7c8d00f237243dc7c889829f2b1b1435d863a8aab1554a694f9387da0f6c7c5cd132e26534a7c4c6cd0d8e17843bd4555ae261552200c4cb08013e1e2048b7a9d371bbc74d4f85a6be10726d4c4d11b513dfe317896d114111ce24e8472906f0fd441b473b8dee1cea41dc60b10753df61c494dc91e711d44794f7b81d649d22f8c25b0be13dce2718d449213121448441fb804a07ea74bc5dd1d2d26b62c889ac9bbf17746ef4f7187325c327b3c39d2d5923fe0c888fe9ec7145c24a480f82ae203a644c021191120b629e882c8eff1b8c9b945e78dc6179a2a2c5450efd1e160be87849a732cbc56d819317513076a7d8ce88b9b234c2e64c19a7be30124a8c07712a12fce03b807b0dbd2a9657f8d39160129365528c1905e60bd45264bf184ca096c7ec4ba7974e0bc417b8bf11839258e1718301022a258c5f895d517e53d864958485082a119a7afcc0708f229aa69fcd3f1eaf3d5c7acc2a71ca22bfa7abcadb0552301269fcabb1ca22daa5fcd5dd14e52fce69f8bf314d24ce45fc420da54e1f2c10693e303860e8c2ab4f5587760ef42648f4d80224a5a60ccb7105ee29ba552caa518320bc45d04f49851a0a4c0be8cb490ef56c443b4f45854e47e22b0d24b0ac13cee1c4912694e330cc00a8a709e4f2becaaf8ada9e1b26f40a949b1955e2bec5808af5136228ba774cde515de4c4456c4edf980a17a46034ed599f24fa492e496392c64c42579ca2d15e60bd456c4e9382223a4a767cabb05e62c026c3cc5f2612557c6024a6194c2598c5b882eb17a12986537952d14c135be5bb8c2917ae30ac0968bb295970564af895730c0e2b2a5ecca7d186e2fd45ec86e709152f5636d85e90c4d05360a68aee96bb122420886590bc1117e22f84888cf719ec5ae4205840a2f525d3cba708822d945394ba794f210f453f45cd8b9a35ba596cad9165a064c5d34c3d951a319c39c8be697b730f453f8d8717b53b2e03d81de9d8f592c573c0a315cd3b0e48580ed2aba040a760c5cd092933ce67984949d5721fc2984ea98de21a82752c0a900353a6e43c8d630cfe125274bc2cb049939f603e83bc9cd30b2c48c4e6782b20c8a72dc9af196a2562728c2a505562e32723d2b52c7115c643d85fd141a1b1430785711b0538fe32a84949c731b1c3504e2f9e56420c0db902a9c4f389c0dd81b91f55389e75881b51d8d384e8908ffd03763c42707cffd224206d48364c9f831e327c0db8d1e9c1326bcab793269c074ae477b4dffa56a58026f9c1bb036a3b326f7c61d0c8937a6ae78de89bd706440d688ff831e23fa6f4d3ab0b99257eaa192b528d20de24a6c94d1d0d1c8e16e81dd0e45219643289cb12bd37965798aef08f228b26f1c89308d1377e16a824c9bb329d416d49bd912626f26e9c1931ba1373e23a8c249b5f2ba46d78b329b8b30846e28c288c33009c79f436d8c320db26e4c1b52115371621e8c249b87028400a869c9b7b17f4b474043808603b41c04db58062251a6d8c4e9036e556a6d7c193176536b65748bef053e2e645d94da78622071465a86c92b69368e5c48e3916d5260656d8afb15ea26045574d9795722b6414c8ac69b272becb058ada9b232dacb058b88814b02940d64d8f984a30ac53b84791b1b30949e38bee9b1730a42f48c2a9b071bc434e45f5984230ac5bb8bef185217d46124d8197de58346124d77aa6a0f6a6b9ccb5276520de0b2830d24f64b8c41b4d6f8aae071232dc65f0cb624426b6c6d7251d18ae371862a99a3)))) (q (q (ReplayFast.packedGroup 6 0x2841d093e5256a30744385381861a1b5a6abc24509ce06346ab8966983b3074938537da942351a832c8b520c94dee5f782f114ed0eae35e83aaa6f3317459f93b115114dd6115821510e321c415b5373ac8a53fa654d0fb2b4a3bac122898294cf07dc05085770ade1a3c6b1887914ce14bc4b5850d19514db60068187071632ea9b2d0fb04ca56929a7d34f26aa0e2cac95355ac4e0b6481b4da1aa423682596c18f029b05348f68b2ca69f4c74966825b1fa136c625d84e5269d35460c78cc31b6235429a9c4eb1d6d4d4618880ff03ee02842bb856f0d0a1a3c65a84952c9a56bc1d0504b91fe166a7e8cee5209606dc7e8534d8a1625aa654c00d030e0e2c1c28ca8a6830e84999933aa67f0034b088d1ea0bb41740a58047872a011a99dc22b22d60fca99ac36b07ae0f3c4c25333975e4abc68b532f8dae4af2994cda9049d4c767f990e104ba45a216ac15305aa0942207c40f05294c3645184e7236d4be6800961122d10db6363836c85b309641329112826f0b6c16c86bb026e12c297bd16b04554bbe4cf822aa5834b04b094cf3ad8e48e415b443581da10d435e8cf2a5c346147878ffb2966458a96fc65524624d1c2338893028658d402352cba9b24b2a96ac22b25420fca966d0111e3a06dc83c4bf197e20e82679c6c50d9a33ca5f8c36907e522d65f888b4a59706b46918ddf11fd3ab675f825b1d594b0e4fa8b8f15762e2c58f8b570dba026c9fb52c1a7021682126d2c1049a56e44ae52c19bb256e412749ab914626aa7dfcff5299e3efa95fc5f90cfe18a445352b38a9254827e2c025023e3f122a2cb1f16ae27d455d968d171513362a284cc9f8b35f4047806b1f89443e3178fd897e32fc48198259221d462e8c592b304b65c92959d10b04b240ba8c5d18b21ca09747fc52a98d8a1b343688cf2a54345ac5d786a49e1b15241e98f0ca537419c6c74ecf9d9e158a941c1ad11fe195c9415289897e132426582511ae54a0e0c8818f035a06ac69188ff0022282293cc1bb2061094e129825f1a2943ee79b9647236d3ba65798ee8a07740ec00890faa15b14f429d90aca4ef317c21f8c4ca4eb136c34e4077800a054c03b801aa4d30f240235267996a4e9a924c4711b45490eab68564a47b34646df498d80ee2632919c2c9051948be1bf8d2911cb004408b43c791ca0f1a916c37906f61de62648778a4173e74753838b1f1d129689784a51e054806783838b226546ce79d83739dfe0dcc8954da187a6054a68ccd1904b2368239dc2d32365173630785cc81e31bdc469873b123102ce07880b280eb01bc03a51f984ca44ca1b9c387226d02ce0598372a3970094a7850c1804a14f4a784ecfa4960d32766cecf15b5185e2db86169d0b58344b84d978042009c757499b88f2266a609c5b30ada304a30bcd970c2e16ec10f8227256a3a148608ecd237e4662766d0c10b76185c10f8e85044e365c0c8818f25c6468476691caa18316ec8a585bb0c2e087c95a90151d0a43046cb8191031e4b8c8d08dc51d9b059c4d78d229d8f00447214e858dee508497687371bd5365e30b85bb0742357e10f92b494eb17e430081c48c2f16ec46982270c2e1bdc320942125da190c39b860f14ea4b8c9ad96391abe0f9c8f988a10bfa3a146cb83011d8d357e2dd94210dee4bb439b864123e64b8c321860f11a622842fe8e85219529d630b85bb25da1904113859d14ea4b8c8de92008c2f089c30b8d5f25c646840b389af1875357e30b85bb07ce16746af4a759d9a58e453a81e123f1185e30b9205844e34fa30bc5bb0b3a185c6afcd5f03c2452c53a91f9a25e429c89a83470f5a205c92a91569abf58e48a58ae914eb44bc1c58f0293632bbc56c8a2d23f22bb230bc2270b760e0c30b81e103de4d6c908914b09ba167489790a722420d1c81f87ad0762205c984925528b5185e97185bb07be16bc113821f11a658e453a93a7264e1b1430b8251240213fc1d88cb503b2357c1d189b0a403106420a846b23fd29d62dd9639027a4b8c2de85af044e29d490091ff1256480a900c5bd0b5e089c4308419082a48043009203a1962f748ff5201844e180c91891ff95f62b6c5178af923f311d48f651f7a92629d28f7c079016d2e9e0e48ba71499475e7e88257202147468e8826304ae3ab28e8cef304aa3afa8b0d0d11fc2097489950cb95762b545178b010e722bea79dd0cb1e763bda4e0c9c122c147366ad84888ac313842b0834ca333466456c8ab9054e2bc28e5cc3b033a072457582a9054a575c8cc4b5389c62d4c7c148bf81021e2445f503d9f7a40f40db8ed6a387059c20b84b0a38319048dec4192d7d46ee202842f1fa946ce2a986629e575ad479551b1890e1a8a8d7ccb5034a4e9a859d2f1235d4276859909ca35f453c1d04f618caa3d82021c043074146ae0b286ff066146a657b8aff087a2bea8d3c0ed286a5acc0d8416d82f605b209ec13d0296040a2e6c6c50c1a173214ecaf1158e0a7455c51a182764d3255ecabd171a10f4560519f8a1a34a28ccce5117ee0aa45b45183836a3b228bfc4950dae166a8bccfe92c7644aa8bbc0b3274545b636b81c49237246ca81508389de4c82795d58306f2550c28a82929d9b452c79590831d9945ae2cc916a9e5706e479550838372420a877d14b21de40aa8b5c0b50431457eac181492562) (ReplayFast.packedGroup 6 0xb5446f81529013066c00d45cb83ee0dd407f8287099a081481f964a899b3eec26683e929a90816102828706ea202437c85cb221e2266186830f014520261ba8fc90b9703fc1ba8287040a172c2ac903f16ee2e2c10d83dd0742168458f8b8306aa2504415471996ca2fe22e5c375040a172c342ca2f05ee2c022e5c28706ea08146d48f7f01fe172a317c2651e6e06dc84545cb83e607dc81f821b28021a1412782d8840b07dc0f980ff06060dd426682048607327c99f4205850e081407f81f303ee0c0c31786f90b964cfc7ec45cb8c5e1be464f8fd8860708147ca82870df2565c39b949703ce07dc6ec895d0c4207cc0fc85cb093a4c748c58f4113561ebc3f38448840b0dd41c883751b525124143837501fe07cc0fb83030436172c7bf82050d0b50040d6430383e607dc18185cb9ffa58ec8b2430386ea0a1c07f81f303ee07e424e820525ba4c748c58f41004a26ac18187af0fce110c20f82370e3230aa11bc3dd21cd0816b1385cb15fe17a458040a38cf608dc05182048b97226497c4287850e07dc3a485cb07060dd47dd83751b523dfc0fb81f303ce03fc14385cb07060fdc10e868501422024127936d2c9618d47ca82db0cf62b9c9a7918a90130acc14346859efe1a122e5c28703ee1d242e5403da56a06acb2f803d07b5172e2e583751f76172c143837501fe07cc0fb83f7043a3dfc14b86851dd2419cb134685856606b22e5c28706ea03fc0fb80a103ce07e43428809018e3dfc6d485cb09d618e431884cd20ba526c0a289848b9708940fb80a103ce07cc14b88b70c6a52542e548fba3da2ada33dc0a30cf608da2e5c5cb240522de7ca82b3049e0b6c81f88b690130a1c0fb8749101122deb1390ca90131a140f3933a8ffb06ac98193448d0b0a1c1ba80ff0322063c26685db87420acc5d7446391f20f6a1b8c37128690a1e143837501fe07dc14b8f7f07ee4af411284631dd23b34aef8d9288c70a1c1fb83751b5251247bf92bd01fe07cc0fb8225043a118c2e5d03f2c4d118e15b829725ba25342318ba72c96363a231d18b1712117eb068b6a850f0a1c10e8375072203fc1d092b508be11c41f088fb1b52089438180c701a6079c0f981f70ab20a5ca2482b7135e12244ac88b729f60a04484445f850e0dd410e83e111f60e44112870301fe0e8410e92b5018e034c11281e703e607dc0fc8297056e26bc4ac86c505020b6c90196612c4e288c475428786ea0e44143436ba0961252143c0ff07420a1c197830d06ea118c1f983d706d60d9c2e580f708bd172e6d4830d055e42ca231c0ff07420a1c10d832f061a0dd423185cb0d8e352a2e5c30d0b961b346a5446381fe0e84143832d083a1a142ed830d07e6325c1eb935f08c6125a342c21b065e0c3431485cb0bae10bc157861e8b9725b4b268494850f03fc1d0837503ce1c0c1158313050e4cec7bf9345255e084cab58c6d092a117e22f80fd02a50a1e1ba8703050e512411583130b9e17549ba8860850f03fc1d0841d050e176c0fb80a103ce07e41f9836726be118c99a428784560c4c1ba870301fe0e840f385cb0d9a175c217914f199a0a041428287279d172e07f83a104560c4c1ba8703092a0f541f94375ae5e20241fb83ed01a6031c34281f7014215bc2bb83750dde17f407f8d6314ce5c0c9a987fd07b61b2c32a85cb00fa125a342c1f706ea20241f683f7043a08942b7857701421bbc2fe8d632e064d4c18f89cf0d0a195420e890b26bd273e37782970ffa14c439b8471165926265b58a6b05d62f32404c37503ee028437785fd10123ecc2b7857703ce273c05082b30e92262499d49cf83ee02841ba86ef0bfa202445385bf10ea3ecc1c186210ade199407f81f303f202e410e83e10b3614c40068ca31b6235424c4d4c126060854619454585ca296a21ac24926550dd6b9783750d1219fc0fb80a10ade29d447f80ff03ce151499d938108691516344867f03ee02842b78a7511fe15dc11280d3018e0adc1888cb501d6404c95f8ea4886b2fc41fb43758ade15dc07f81f70142079c0f981f92e5e15141c183f707da087411282b70a660c4465a964b24160dd44b584112c9a1dec21a90fb2b4a46fc9b285bf139e26221bac225056e028465a972f083a100c1ba490992122dac60c918a921347b453093788a8b2424347868503ce2f642a29293257a1b5c299916b061a0f841154bd987da0fcc10e822526a20ada2a2c9090d1e1a1424284710ade15dc07f81f7014207cc14b8545043a08941f082b7136232d468b964d0ef61044b9885e125ba09247178bd923da58922a2c9090d1e1a142b7857701fe07dc05081e703e60fdc9a083a117e20c3410d83d506ce4ccc45393510d923f142a28b8c9f8b462c60e91a89f7f10f457b4c1dac4e0b669aa82d904b63f6a484c0ff03ee02840f3841d0756100c4849293257a14342008533183a0fcc11280d3018e0adc43889af2636574c4498ce8983b0f8499d830d1c7e50749af490983ee100c1d5841d0ade15dc07f80a103ce07cc0fc837507ee0fcc1d08bf1078a0f3c45395a71212419420582d9201a228c1a387a90f66487c3948fbf1f8a3d3a16cc2d9232a097487443758142087411280d3018e0adc60e89af07da4e34438895924e2569c8fd851b06ea006a9c6c27d256a4cacb3283da88071afc2014c1d856e)) (q (ReplayFast.packedGroup 6 0x47341804c13a26609748684bf39d723ccc12e8eec97c33e7c7b4825d1e9501b60fb806c96db1bec9484ab5a74a4a24a454a99a88a319a538ca15087a284239ccc3d087a2f84542873918a526ce23c8a1a926318dc9ab48a7a23e3fac12c90d88b6b06b4b2f92db1ec516ae9888c388aef0c4444c8c3b1b7d04ee5b59311171104de5f9801a80db04dc09d8227040a106c09b82270e9201b209bc5b7026e04ec20d8204826f04ec2db81368adb1524538949a886b49e4798439190f2190c2908a98827704ec1c882270e9222347e44391827613cc0f988d3072216d410f85750ada16ac2d983e7182651dc81294491a96369c498818712aa30ec91e8abc872304ec0f388d3086a3f2433f868912ba0e4445388ff26750e46344822b06260e4221ac13b0bfa04ecb8d854709e657e4a4d8da903f2079c55a439190c2085499d413b8b6e04ea130cea50722098412f90328277234c03689b30df604ec2b7857707fd04ee03689b30df60cc409d92d91b521904293949b086926ce03688d3136615bc2bb86ef07fd26ce6d4806d03f2079c46986411ad6281448889b3156b08ac469878d133e1e2455a904d26924b5255ac61327661cdc0d18b6d04a10ba655a8ac305d22ada63dc255222d258612f91f88d1f15bc3478c7a833b0674ad0471992c21c62129c2531a3138fe03d8fa698e71aec639497f8df225fa6e1c30d1c7d336617d8cd899d305f400d434386760d0a504c65714111c8e39182de913f028444f4c738d8e39a24c3c6ef1b8515c605085708e9715f42bf874a90cf098c88b469f849e3d9227bc6f518e510d6469877110cd100e1b386a487233fec1319190833b1af4954406d80da067427b869e833b10d4201888c80db079c21a821b09ee08146748da90722432c03694fb049e12240ce8986872333a41c8820503e610d410d830d09ee234c0b292910d7e21ec07a805d07e60e5c786846299d3081444684348d3f13d434f487b9c8e0e82433c3f30bbf0e541ed443583e610d2266c1d1220a51aa21ac22b0bbe13dc7d6856f0bbe104c266923909ee21ec27a84171a7e079c4698fb324ce35cc20084350346219c9a38ce9213a0e748ff82871c2541061329158899b13dc43d85df09ea105c69f81e70826234c82e83ab1bb241044cf8f65099a4c840d3801b268e33a620591508bbf08ac82584f710f6234c2ef839119d24c9c4719345003533a66d482512a8a122420e8ce92cd60fca2efc3110ade15dc7d98cb524ce35cc10a85df12d61072832c1d104a1412e11584f72096417643d8da90722093c7b28b8d207e322a825c38309ee21ec61d81e711a615dc8208f6520961d9c4cf93211f69412e2008fb4a083092c71a9013a5c6401e088805d00353f167ef963b222d3ece2b78577235e229a4eac15f13a93a96875911e9c6b093c12592fd1b512e6e35e95fa9283489c05144f789ee100c96c44f7ae5e0e446d48f7f11a604dc27b8167020603ac074888b09ea006c908824f11c5222e0b383dd008513de02e84f711a6006c47182511c6a044444548e39eca066c0518c8b1719222e36f878d0455010e0218102880704dc19284028e3357446304403840a04dc20b93f309ea0cb419780f708061a7ea9495f91d49100e20b93f3061a234c2b783ab080638fc34f8ea50782222c0088f0c826f081409b96ac8af31c645c6413790f6081409b84172d7d04de1028b9b10f6079c0f981f7045613d42bc95f90ab2105c20996f7133e0f7496e81370146250445a8fb31f8a3f640ae88e318c6315c63295b715153fd6871917d04ba3fd27edd2b1268608627ecd5c514d53f166248a8308ee31027d9ca1b13ae11dc5094b9bae5e21ee43d83f6929325245cd487b840a21eca94838f07e61a941154fad89ea57e4a948ee991a60fcc47c8a3690f708ac189856f03ce07dc469820509ea0e6c99d887b082e0eac96e82b7034a104c2664c1b971210f45c24195832a0c0251bcc1b07ed28c651a8a37087a28c201ecbaf0d4a00f2204c4cb0ca217842048bec96db47ec00d4b6396c654ac5b64ee5871e50d2752c8d3071e118c1f94e5b96f611a40d4889298370e3c60d4dd9880657e22e5c5cb056d363e16483009ae30c446b84c85990a461a6a8c6d307b5228e98688a32019345e5808af915ee2b2456a88111575333690e875b109242d40d0904099530a041658494992f00ec1cb953e96cb0c041878b64864f0c9c3814c6d9dd643c41c390fc97f3557c4b84bf19e4a0e2c8d14beda27a4a5a5ecc4ad09562d960a988b309292d7e743895e965b396c15b4aa9ad6a1312533c2d31231299675990031f5a1cf48034a299e3a0974772430391320c0a486c67f0d122432511d57718b9273e934801a85db2fb455482ed14c926ae0ad84a8930b3f6c7fe825b206d2576349931492832e0c5c589f511c62daa484cb5f16d20b9c522463585ca28a22e5ccb510e1133645384db0bc10dd69d785830b022ce216cc14105920a52143ca612612306421e952b17c108161ba82870b964fcc7bf8481065e0cb40fb81e701fe1334102936d070602840f981f905b2188431a82b12d323e54acb8dd912ba40ecad291bf21f632a412289830d0b0e2c1c490ec85b303fc1ba8287099a08142e582251b523dfc10d81f703e61564a249401049e06b4961964b05b21a1245bc27f0502) (q (ReplayFast.packedGroup 6 0x51d406780a1043a07f49148ecb09922dea160c4b3087a3ae2106c4730826105c20d82c1041a07d41f0832519e607dc10e83e90f6e03fc14b8163018e0e6c94a84970a6a102c5ee8301263e1954a8e846710e20e8c0c8893d1836117a38dcabd1fa514d667982e3052e02e48ee8f4b2cc2064429a830128ea1c6a29ac10505c608a498f951d171a305438e865508ce0e8c49e91ed0a6a29b249ecb212a762e4238ec0b90e3739f438e42c188e60f84192841319e60874171841707d21edc07f80f7052e058c114817d292612843b6824b1d46407c24b839b071e0acc05486d911260b048ff8e2f183237e4511831d127a16ae3d0882713250b068ee96610b5628c4571848b15ad08362398325082e0fa43db841308360834180947512ca0e6c551420d882e07dc20d931f2a3e0bf423981f507c20c942098cf3043a0b8c1f483830f6e03fc14b81630452031c1cd838f252a547424b887103220b0438d93470caa24ac23386d9077e46a460c8a23063a1e6c3d08827132624f45a1820d188d24f621e893d187d264e62f877f18850dd660c837514451c6e08b80630e363e8c7a7471b81722b9c56592070062014e4c9805285834c7ca8e8665045202e48ee8be10582112c9a386551256119c36c83bf0a6e478cb0e8d870ace206c39387f9011a11ec4d5960d100a300c5fd88270efd0b066fc8bf91512313430382c118011286187817d05921db424c44738f6e104c20b80ff0836058c11480b92d5a031c06784a101421a8c23993f32d7e0f941a98cf30a660adc25f89af06f207f438d922900f6281c00d8029139240fc82f49c9817222d44c28ae71596007c1c4805320ce1c5c7fa918116ce43a2239c4a1019e031cb5687b70826105c07f841b02c608a4112821d03fa33cc38d8b37169a1a8c14b8473169e072415989c315822c845d08b97173e2e745ac85830dba19244e449c3a3da270a5a7d1071e52477c8f08f9b230a40a42e2801d29dd1c6ea49871b15ca125a59bc7b709425ab406781fd043a104c20b8b37169b2f74a69846908ce154c7654b3789421edc20d8417116a5ab4351896495ef40c48f4826523192b9603d90f28e3751d412884c306a5128606780c72d5a1edc209841701fe106c0b18229064a33cc10e81e3094212749e996bf07ca12c41a983010a660adc35e84bf0982130ca3a89af05b24a5c1bc959f2ade00a4503871b171a2ddc21f8b848e3b2b947d0471b81722a8c5658ae7240e0e24029871d0e361f9c40b84430842476c8ec94e921892b9eac98f36959740648e4825d21fd2ac6773825d1e45281e8ee8a9523c640ac7ce91e5140e473a54ad02b123b479412e910889435ab40f1821d064a33cc17180cf0f6e03fc1148a95056614cc55881c915d614cc3db829712b630bc2508aa325ba5982250c4a11b8a110421d8b4f123a303a558c0b91f3a40ac86491e523c6477401184e30cde586254ac163018e08741928cf305c61edc07f829704520adc54a8301061e51d424b95cb11662b2c55884731e960294b304ae5a062479c1e191d2959713bcadf853095632594551d03123d209748864a95864a0adcb568a949387270c5b44a99946a2ac45718c7116212a5698f951d09de0d4a028d0811e5201448144a7d8d4629ec051424d919a377c12649b993725924aaf8adf000e2b924dccb13146a2b2c57148db95ce3c9c46d8a9911cf3efc57d48db8b562bea466ce3f02a5225657f843f15ed213e02f8895119a236c42788e692b729f461a4949a06206d484343c98392452a170c14106020b840bd81d707912196788838922e111ce4ad8865129226e4239843b2d4529f654a8a7d087e305c5518c7116a129f653e8b3718e22fd254acc0d152a2d34638c583259d30d661a8c71087e31f219ec40b12e212cc19e8eb890772e2462e8afb18be2ef46268be3045e20ea75cc49d1bf112cea898a84859b12cc37885bb059a16bc78742cd81fe089c03684b311a60f7c1d085af0de224ac6b88f3103de13fc166869b263e3f1ca988870859b03f437884110d0e32fc67986290702004400283bd022e0b3475c4f319b061a8c2b886c50822080c4384f0fa92624648fb82810c8912ce2598f0f29263cc418085bd0b5e32a48fb4f31864a12ca787c4b3052e0c9407f830103de087c5ee83e707be16ec37f896507424ad4734d66123fd1bfe2088c3924520652259c06d07060f9c07f84b30dfe524c2ce85bd0b5e24648fb8ea5050212244b2849505a640fc857918f22c620b478746ff8dfe0abc66ec5af23ed12ce11384b3083a03fc2dd83a119ba5c442178d5f10e1337607b80fd044e16ec6b889a7096610742de85af115e03fc1d083df07ce1674036935f19ba5c4c05185f11cd2599479845f18be2432a259c41109653cc624c800523dd12ce1f384892e2603dc07e80ff044e028c23883df0b3a01b414b8cf30b7635c41d08cdd134e3ccc2598f3128193d2e55b93c715813cce6b88471052e0adca3483811e63001422e96510be33e04b13919303c242b48e585f09e1b306c6d14eb98b9a409c15b4ea5a4e60a04b894c1b98362e32734c3a107be48a48dd8cdd133d391e5bd89648be345948db90f5217617c48da4615a86a18526d3d0452639352e03d849694e716641f94a6d94e629bc21e8a6c9a330cd419b919681034b8c8d080809873) (ReplayFast.packedGroup 6 0x361c2048b6117162dac523867714a111ce5118c19063a1e844138993251a21bc59c440997c2402416c834b00d23b721dbc229062e100411f82970152172c00d889309ba13b40318f8508e20eda1e1c25d1aad0ede11480b91e1a0b645118c190dd60c748f685aa85b32f84a0b9008829b12247c240ab90ea31a2053c01307c203dc14b814b02c608a41d080c72686029c0e19229040a08740f1814d049a02ac15982d91132028c4668bdc85b3589c4c040ab852e0adc05589af14f62f72126c96509124634b308ecc829b071c0e482b710e226bc23982d124e2121446540ab91b6028cb1340a780260f840a583a12686031c14b8163045208140fe80a701560bf42fe86ef141a35c4495940d11ca125a053c229029608140fe801307c20e849a18297014e02ae18084a105b1029e114814b040a07f417185fb00260f841d093430172199403b82472c9e23acb0c8023004a403203bcaff11ce364a009c163043a08a407b80130a663e5c1599303014e05ec3b680770152006c1e183ec80ef05ec686964d0022077c187807705ae14c2053c013045214cc159831f049e18dc0a5820503fa029c1808bdd18723e12053c0f70452052c10280130a6618c431c863705660c7c12781fd076e0b8c0b1821d260618847cb82970cca24ac7c284710156029ca908497031e00340c38ca303520e2c0a640ab845214cc310814b01720fb41e280ab07b65c0c26e84091b1a559412291ff027612cc1c2838b049912ce7e88983259910266c08da3153e55947908f2f048a12d412e961921250ede11485330c423e5c0b1821d029602e4686971f0a1a59340638029079e53b45b28f6109ba0bf4917800d030e328c0d4838b069506a664c8cc31306323a009c163043a03dc11480c7002605ec0f181a905660edc1f683c3003602a40c8965f031e23347c943c383ae01fc6a843b78452052c102801303c606a40e4939b076d07260e38a0c8353004c0f1817b02c6052c063821d0452081407b8297056e26bc03d801b039202a496e81a907863e4c43195db174e5c4cb2589651b190f0e0bd822907da3e4c35f86c70b2229d434e41c98452052c102939b03920ede81f84f68393058c15b89af04520fb4a5683d5038e21c44ac847305a249c435d8caa838f1af4362938727d9004e0a580c70452081407b816303fa072400984970da21b0c36a88ce80270724159814b0026031c2598229040a07f410e80f72b960fb41db830117ba044400d80a9035a071c01e43b785fa17f4377959709fe24ac6b183db076e045a110d20b0442559479083c317e107260638163056e26bc0098229029608140fe82e302c6087407b829708120c042508bdd187207244b291dd12c6256a204c22907da0f14259820503fa17ec14b80b90cca1024ab792dd09a202a44de886315d6091cb2788eb096a3d1cb0c4409856e0c44114820503fa10242fc86010d061a343bd8d0311b11026114820503fa0bf40a182b70622087427f88d9050a10243bd83db197e231246cc2b7052e02a414a85cb00360edc47140138452052c10281fd01ee058c0638013092e26bc36886c30daa0adc467ca0d16c9004e0b1939b0452052c10281fd052e051400982b32b960b6417e85fd0dde3e544958629245d0b660fe830118722f7446c4013a73608a40a5820503fa087414b82b7119e0f3c1ea82d90c36238c009837e85b30adc16c887112b20c049bf92710d221072471c6c5204e13fc20a86010832237623388d992ca39a2467d39b16be0de4265956e918b599420e4863a37e360242fd39b043245acaec4615898a18523d3d2350f4e13848d147a7896a5864861471da19a217c8ea4615a32645947888db522e114d66418d11181646b227bd6272c962ba2259c05f01ba237446788d9087646fa239cae5135d0eae61d89b8841b25248a8414b81a20eac1a89211041a058c08183ab0826106c1cd8641082e0fa407580ed0296050410e82251a4630ecb1c871b08e61a7c94391fe88e747fc22fd4750f4d0eae106841b02c6035420b835300b64c1495184bf0986131c277822501d6484c127801b0c8258e461d871315d64f4c25888e30d760b821bac17d00be233c46280dd0443088454a4363856a3e54b478300858340d426f9036850f3bc475e825d1e71072620581c8849b2ac475a422195ce0e2456541c983924772106c20d01421db40b182c12926125c20b847307d20d443db841301fe03dc20d80cf07360f841c78221049a0a1c205923b10c656cc22f42878c2a0284114918d14fa47746ec828705663ec49944287a5ba598455e424d81ee02843b6949302c6125c11086150f6e03fc14b8229049a12cc6ec83751f6215bc96e80a9165a4b7c67491fb23fe589c1438e2e849b1edc57b422182c608a41578221065e0932160c20d082e11cc1a88413083602843b683e90f6e03dc0b1822907360f841c782c1252a125c1b1840b10c6117c1ba8d311a810d8eb9882290756079c6ec91dd044a46341b189412ca90d8e050932b1f622d8c1b18a6087571a8c112903f23190b06b9880a10eda1edc0b18229116a4a5424b85351bb20dd416082af04420cbc94184f6858308a40f3821d05810dd67bf95291c8d0b0614b8dd90ab222d48c580a107564dcc9958fb110e20adc72d83750582298229ac7b7116a12ce351896508bf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3712053c1fd03ae514a021c4bf008501ee06880a90002052c0b182292546029cb9783e500b604f408180eb07d20dec10e822503c607bc691830100f65afc110841911a60c7c5028e93003501ee299963900f5029e0fb8225039200040b1821d05c6052c11481a9027a040c0f1822101ba0f842938521050e11c411f805f0f120e8c05393c717f634e4a9d8b2e850f0b8c143805f0f1220a494c85012d1e107493682e0850f2a6455d8ac915b62bd457e829910dd037600080a9039206a40b181030442078c10e805b035604f40f792a305c6052c11483ed063e03748cf824f00361e241da814508e2106411f891b1b1a029c79d9073087647445c2423f95324f1c56d41459f0a17f44b2823f028a363211fca9910da4f1c515815115c1088632092ed0bfa47cc17041c98002058c8f841a983de00040b1821d254602a4171814b045230ec0be83e100b6040c0d581e3035208fc20083170f12093c1dd8bdd06021214918841500ee24ac48d86d908e506a695182e310f601da0bec16300024a8c11485330002016c0d5963915d60eaa0a2c91b2aca3cec83981b51dd63b2409dc255294104062998c3b2c7240544d840c7836a41d2054c0d125c6000606882250001014617587928027117473e40018002004c1f483e502c64f4c90884fb03c207bc0f992ff029602a46798411207e0142054c4bf06f202e481f8614802700040bb876d02c61d4424b821d242213ec26184c103c207bc0f992ff0452004c6798411080a1a8c05482b31f2a093c16d80a312ca4632054c2b70e062534a1a861d25ba59344ac4013800205dc3b681630ea2125c90884fb098613740f081ef03e64bfc0a580b900260acc0e48f95049e0b6c051964b00a212244498f1122ca00a41a540519f02464c8c690b122ca005e7409194802700040bb876d02c61d4424b821d2422130c26084dd097e07840f781f325fe05fc07b829704520adc009952100a206bc2388f0d002e122481f94fb230e1ce405340179e1a19940e38f7b052a0ae411680a9018e005c60c40c7a39e478c51990c88153461c1338a2318321e043cf950680a311c40a5822907da0f14028903f0296058c33281c7090a02a415c8bed1ef502a605c871d0152482c6e28f9c81531e9c25a802523450146b258d8c802713ec261814b04523e14351841d29f6118450080a32c9617d41f081af230e17c460c86eb08e5000607b82970296058c114800127a60f94102821d00260144469876d07d237c47cb971f05665afc981848101520eec00d90050602028c0fe8ecb1a2e327c24b40138452052c10280f702c633cc00984112d7e0ada028c0010452052c102805107d2058c10e93d3017240fc30a92b509ed014600083e9018e058c10e83e527a603dc180830f092e22cc088805105665afc37c8deb083220f40548375003501460a5816300024f4c18084a117ba078c10e8229040a03dc15b816327a60c0418782b905c6052c1f280c707d226bc4af8e7d00a2106427f8375204e2f642bd82290172040453b8bef259e309a028c0b909621b6402885e3020229dc6118bef1856056426a4101aaca091429a407b95d222548df40518172281c1108b7714ee308c6158477154500060a580f7052e058c1148001080e081410e8cf3082a1044202807b00260adc981824f0c42242c308863900a21a8c4b288b5207e4b82028cd6902c608740288229018e0e545b28f972c9901460f182e3043a199417e869b0d9610140a58163045202e40638395243214bcb3283ed078a47fc05380b300a2102c09d40b39b1a29dc6e78c2280a313740288e85093e25c418e879f0ebe02cc1c581c11d3a0a1c12284b52c323b6a059cfd1259a3e441e185c5051e3f02053ca8918ba30046388b3e80a30144823838b17e5004e188801280f7052c0008cf3080a10541fc8163043a08a410280f7080e0a5c6b884ff00260adcb4c890b0c221bbc42785c7014e07f403d8117003607641bb81c4814f08a414b814b000233cc1fc840502c603dc102821d082a35c400982b72d321bbc427890b080e4ad47ca841103c60d8c749801b01660dbc1f64013929a276430e817d14f6171a000c013070603dc0a581630452029c102821d072a031c000817b03c6040415986370a4e18e4290930324ea02a41818d4b0035040600081e300260f840b180a7072a05ec0a580c7043a08a410280f7052e0adc2008317062226bc7658115022229ec16b88c100364a3c0548f85050a0dac23886d91e1a462c60c8473002f0bc48f68a888003004c053821d0452052c10283e103fa00041808931061e128437f8bdd1f0a107420095b90c7222ba000c229029608140fe82e30026058c0538395018e08741f08383052e0bf41db8621056618dc37785270c621484981824b0002125c36a86cb031e00340c38ca3139a06a4208855f1a5634d439e8d1480031bbc49586210cca0e0c11480b9028a045c031801710ea147cb47859b08e2104429b91ff027600040c192b72c2e0402000c2d90812000433b924f096616aa33bd07d050d102620485ab068e0d2c3d7870924fe3afa2d5ca651fa1102612284b30696493c14343b78452052c10281fd05fa0b8c0098163014e0e54063821d07c20e0c07b829701720adc2008311135e55bc1db93212746143c5f684dd09da00a449586d908e6) (ReplayFast.packedGroup 6 0x271c97e43e18d8a1af447f83e085631af414091f680671bec158803290771b9c1558a1e85cf00044eb42e593120b9c52e82e5148d0b9e17382f116c120a610f8b2e8f4f026c3c4c6e50882013c6cd475ba5da508474d473b86a610720eec1dd133d1c9630b85328317139c00f82630376062a27bc1f71ec910be2d9935287fb087c6d741a189ee415c3928fdd034206d40db90df01fe3bca0d0c75b21f21c947ee81a1222a138c21787570e4e1c7c1fe80b901a2033c7798f6d0f12440439d8d65295a425a1fec7251fba1d6c87c961107fa44041c2910a87fb10bc3a7921f0f4e3db43928fdd0eb643e401387570e4e1d4c40b81a1222a138cb0883831a0a440ca5683cf212e0ff41f847a78eb643e43928fdd03424454271842f0ea6205c3ab87b10e9e487c0f29097244a440c92e8d59299e16741c18793878a0fc23add20d222506860d096ad0736444a0d0d0f90b6e068410290de834313dc82b87251fba444c0d08ef3004e10bc3ab871f22160e2c73a41a18b6e10bc3a7875b09ee415c1cf80d101fe51549a99101034207fc29a822a885f444c3928fdd241a21f487c4045808a10ba3c4c031070e5b0239dcf6d0e4a3f7458391028c2b00e4a7544f78e4a3f7439d91130a1e087c10e876d222a138c3c48ef3003e13dc3c9861521f23584885479389ee444c287873b043e08743b691150f123bcc3928fdd09c60e0c425920d21f113de39d821d0f123bcc27b8f6d041e425c0ff87a9243a212491291028f131cec889821f26d60e7c9ae85328edb01b4b1044f789ee444a3b2c7632a9d1cee39d911280c30e74030473b8e4a3f7439d8f6d0a1e06b49ae85bb210614cc87c838303ea58ec7b28001055e08aa39dc3f51de613de3928fdd003e1d9488a873b256a13dc88090df0376568c3ab871f1efa442a39dc7251fba1d9488a801f041e1cec84b8769243a01a439387b10e9e022cad185bb009e356487c85698736185227bc4f7293e143c15781ac89ef15a43928fdd0eca44542718179043a4e8c95a910122160e2427b806b00d2440c84b81e31f1513de00880b9191213dc87c473b83fe083c39d47658a1e1c947ee85b309d614bc3b281bb21be0e6c102476587061c947ee9611073643e23a8c34d011e1eb239ec50d24111ceeaa790968e4b4bfc889408f80d21d9439288171aea023c1778d448e733cdc8db838b23c91c7638e82f705ea2ada38eca2705e628aa38dc3cf07411c2632993bc8dff59dc9dc46ad800201b2349c1e5132d1a3e35e9742896b028425a468b83c24bba340c68b0d0221848b646778dce189a314c85f0d49185627789a08beb12442478c4a8be3599c92b45d7804652c4aab45c790ae3e522d5d0711f56097482445a9ace61c4a2cdcfed0c4a40da2b6c8b7049d15ae2618cd68abf1bc4276867f0ad616a4618916c8017034451040038b86002c001969b24ad15269369475049515161cb83f6859b08a4166453582ca2db227dc4b10dfa0fc227bc76d0452034446084ef073614ba267c4cf0dd22c5a267cb110dc62c4a263c54d22fd12d64418c68839f14f40e744b3804a38749ed44a191ea4e8224fd12b08e7067c7f444659fd6067c89644358d7e38e2217c50d072a33d2204c481080a22c425886c52b21101e06783f6816f00d405b43ed87160e1478f43e1850a06b21e4c5b704090dfe1bf8eba877747241c48f36876f1af4a5740918d6602421d5c4f504090dfe1c4901886ef1844a8e43758d921cec24a436b885e14542eb861e82fb14cc7cb817d09d6588c7dd887912d50d8e9e38b6a867b1afc363869c86071ab431342db851a3e649d942d989fe358a16bc4e32726568a147c6570de61a72143c62906fd09361c58eba847f3a1ca3483808153242405482f10a89088627182c083b74c9431541d783763c62080c3d1020107261ed810180fa040446f41a98d261a3a0cdd37b16ed05f626784c70a5d058e66892b6829705e4022801a828b01f41df413d886a4542080c465078103761579327274e1af42ec8e09066102a65e58a68814f1b0ca074001819e000203dcead04b20994779405b971e338c5c4400180f602843b680d10002016c03d80a10296058c11492e3254604f408189af0036029c10e822503e6079c69187890a9238d405483e107d253fc06e8419082a4d1cb8d40dd81423d9406e86411ad613ac290856c8153152473580a908321054b8d8ca127a648c408040a981423d940548c3b0a6640547da40a98c8213ac7dd887928e5029e03d80a10002016c00d816325c626bc09e92a3029608a410e82251a4602a41f083e9008607f40eb807f03b6092c05385e3083210546f181450bfa17dc488824c828b30ec06e883b067a229a053c1fd03ae092c0ed80a1014e03743208a050a4224442938c690c1a2d7494380a312ca4b8206ecc3b0e36306c48d4043a5fe010c90840a980024b8c0b189af027a0874691822500f6028402d801b2546052c11480a908324d6c20a91f303fa066c03f8de301ba028c27b8533063e467cb5f814481bb00049ad92e302c604f4691822927a617f40be85332c7259ba054c225014208a405480dd25fe484432084bf098630ec1bf824f202a20245c0912081bb0874691822503fa029c0eb80a316ee2aec7138c9281534f4c0e39473187614cc1e480a7242212fc389837f1f86)) (q (ReplayFast.packedGroup 6 0x3489e416d801a05b22a6c00d0a9929b60068fd494d300348274a67801a3aaa532c00d197d29460068d2886fb00341be4a33801a342a518c00d1935287e0068d2294070034619499d801a267202ac00d00a90016006800492a300344a84919801a2462038c00d00e122be00688ae90c3003443047ef801a1fba466c00d24311b7e00686de8daf003436b46cf801a1b3a364c00d0d911b0600686c08c4700343114531801a14c228fc00d0a3d140600685008933003424c4497801a125a24ac00d0929054e00681528da701b40fe45b9a8961014b344509801a05ec89343d9801a407a1bac00d131a077a168c2b301e3184c37c83492d7d034e16882b101e218e450f8375065a034c1154375801a078c1688375056203c44368639143e0f6428480f711990dd600686390a62246432b83748a1309fc13e95890da50dd600682b123ee2464752837485a3003415880fd140609fc2dc8a1f1462100418b825105a60b4424a815307b21422518c00d0b5a299c36745b9800216e4197840120ca08aa501ca03065e0ada078c00d0b5a03c250fc00d03a2084448c4a03849e47dc2d6840093e300346b686831261024604889f0939b055c0ac89c18002280a4d3cb0115922b540968aba92ab3d7c6004809a45253ea3bbc6fd09611b566de85fd0caa19447c246d1879e48b2365cb6b17162e0c7e689f48d87003435e86c50d9a0b7c48c43c98ad6484219cc9c106720e241c28f08867345741c58f0a862716ec2b4431189c2532c424430f8f524b9a186c38724a10aee0a09232851f0bf414742738b5e5932129c59b2055090e00689a6808f0e7c02342419732093a0c7c1fd019e08aa0c2d09903f904ee050880880e7163c539400d80e6063c0c2813b06260034365830f0daa1b0c18886d1061a106ca618b8d28a607dc4e6418f8276094a0c2c7b7001904ee09d841b001904ee189929480e7105c0064009867201ac004400d862601cc0c28cbb03de351c006949301fe36e409d8dd4830b01cc0f7800d0626063c6a381b7033d01ce03981e7062606141e48dd4830b090c189829712aa38640068df71a8e009c7c1874f0eee524c12f8d99052e063c6dc818504e60aec25c824084a70c4c6ae424383e601ce189800d1462090c6fb8e89197601cc0f881e1292a33fc6cc8e1f1b7101ce0068e89031e01cc50f8d46848728c49ad8a310626003407f830f26fe090c6df8d1f02763692121c30f26fe03fc129937c80e701cc1214a31862628c40398cfe946328c40f083131d124a5418783130622514c6758d471d1e37dc338939694630c4c188830d14624a5480b8c3b1bb528c66cc8ceb1d1e37dc9318815243a35e4a6f4a1f836e283627480271f06281e3ab87b125cd276629e88da86270c3418989d58b76029a4e4c50f2275271636b8642937f1bac73349bd8dea0cb4107928293734bfc8da470d80d21c324d8c43d2ce126ae1f782cd07e5265e73c822a93270564a5e498981a226061c18a21190925b6278873c872700ec1c9924481b70cdc06d42838506348a055c5fd01551e0e95387832481082e2c1820a84db09bc1368297283525ae188861d0c450c0e353830292c708d465c495fa63e5472350c1c509b625b435047dd89c61f724adc07911f20efa49ec03107120d82065c0cb1279256606794b8929b03b4038854a929316bc1fb483d814220f2146c33b0519175e27185d690db153c436400389ca000a4a0c4e124b918a605a862881bb059406e45dd8996177216ac6cb05a924f603989be921b0004b4448cf8de6233a158c6cd0561018606880608a6b0ad429a490985f6325247fc0af2d2515ce3658c72875715cc1d548f586723462473c8d30322063c3788ec086b7058400089d486870d6c1a148e5a6c24242471caab2605237e0bc8e5a91b7138476745dd89863e1a16ac5dd05a90fa61f4806c802b0054b4748d98902581a467c6552be512c60b3848109611ae618486db0c121ae244ece272cb915d635688d9119e2fbc2ba8c270dd629dc0ac889d064123660cd88cf844e08940fb82e9040a0eac1a948cb9e5650d2462c5ff0a4e1902063c0c72019230646086eb0dc23192460cc030dba301a45bc6bb0e8522ce97694210aad22c627889a091374a1c44d45d780d6568c54b853b0bae11dc16b400f846a003a42fc1bb29ad1c2627e8a9c8d3b09540d04577a4da4edc125452b89d656b4295934d1efd00fe9cd916b007e217a174d2d907ed0a360ba8e5e81df03bc14641878b261c220a7c6f70c7d029e000822a80e7033ca6a85bb0d861b2c0fc807303ea1a7418681f1061e0c44368863b1ae230ec4aa945305d236fa039c1f1014e053c0c78083083601cc70c936d12ae32ea053c00101fe029a0a7c00106260c340a78637030e08ac20d8616830f053c31b80a6829f053c0c380a783ea029a0a7c1870836053a0c3c31123e6063c0c886d1061a21c20a7c18f03221b540a7830d0c2e1a4a053c1f9061a0c4c11586d1030e39bcb4b8419014e15da0c3c00129aa1b4407d80a126b6006c02e803b286610640c386c30da212c42dd895529ce2baa386c0250e19229e279855f12192266270921a912b0004b82436386c62e22437d1f3138921b6108850890c73c1c12e8ee08adb1b242b6484f84b258ea144c17905124144128428982f20a245ca801a907b) (q (ReplayFast.packedGroup 6 0xa427280251cee06247458e53097638ec7198445198239941c596dc897700a4248848d070a25f425d44458926123c719850d079e33041bc838b080a30b21aec17d06ba1114710802509fa38ec1c1817d005212ec74587a9073e1ed4295444582fa0e6c745435d87060d741c7839b073a124c2488e37197a00c41af87b90fce19f21aec38309261244386839f072a0d747088ca51c0200c41af87b90fce16c21aec70d072a00a426f8383091e12340128445057a5bc43d787f706ba38a428396d707ba38c422c8c5486bb0e0c01282bd0f5a205c3d487b50052137cb7884450e1a0e7c249849106ba2c8425b8cad249e47d43328cb70a0e0f749fd470d8052137c1c18493091e12442468e1b004a111427e82bd2de238dc3d487ad1c9e1ed440b835d096e47d473f84590a0e0f7462a467d9ce216c6248848d088514ae5908cc08a0f124c24784912dea30fa27ec445070600a427296f1004a05f4249848f072a12ec3d78e8b1c9e1fdcb6b83cf1cfe11646204445870600a401296dd02fa399415e87a90f6a111471583951cc111165908e61073e32ba1b2c0d11919062633e96ce82fb07cc000806d03f200a40f381f72d5a05f466a8ce52de633842db826506ca0fc467b874f243e58ecb75838519da0f3c673417d80520004036817d2d5a07dc0c484451bce16dc10284fc888b00a4000817d00da5ab40c496ed0e9e1f5422296db2dbd1116b7687570fd21ec43a787d500da124424696db08fa552c22286210c4a14ac65e80ff1bad11f62088e0c8313124424685b7040a34f468d8625088a1f8c3ea96db082234da0bec06d03f200a42d896ad03ee079c0be8d2719ca008c0c4417d83ce07dc2db820502fa11f4283811f2dde5bca0beccfb02fa350a2d8c1f700da07e401496ad0b6e0fc410283cf0b62350c1308e151c6258ec1c28e6c8b6316dc10281f703ce11f4283811f19ca5bcc67382652c760e1467b45079bce348427ec9b71b8111f623e8de719c23614272870c88fb123c246867308fa1fec3fb87590f5e0d9466596fb1a4d0d9613296ed17d633920bec02302fa06266c48e071bce0d94420417dadf61ea4a50921f04ca5b3c6f640458df224d2014c0291d2a5b2c0be80451aa505f60be8d9f0052079c74a417d8a0e39540be8cc500523a5459b8e2509fa38f459087bb0eb216dc0c482050376378227ec4fd00523a54b1a83cf0022485c748450789fa00a474a85072d5a3892283c17d198a13f40148e952d9e1f042db870b164238f49a98e9082fb00a474a84fd1d2203442d889311be205f4b5f44fd9d2201146a9838300523a541cf839b072a16c46628e251c7a0814274803110be37821b2d23f2dd50116b68802986ca00a427e8e5510d638940228d5303e2342401282bd0f5a1384a568d9f011e141a4a5c03b072e491227ec365008a354c27e8e2509c25bc4b6244fd805201146a984fd071e0d4a283c1ef1bf90d9601480451aa60e0c4b68e90861f33bc90a894080533a440228d532d8a38f44a58029162e3312014ce3d12960e0c2498491241a03449228e251b9600a46bf850706ca1ed41874b4d804a0af24a5c94b198a01146a98b4d0f6a1ea43db8e7b1c4a07c46698d08969b124c248835f00523a441cf92449297124c248803106be1ee43f3848d088639ea15ec4e10699011615e8b371c4a011471e838724ca2c82022c94b1a122cdc71282bd09c62d34b0896f1036e39546bf80451d212d3615e8b371c4a0e2c73d4b2189261244018838706bd252e59b8e25057a123c06781e51b3e39ec1c5894b16412c5e1c48e7a857b33140688cc50196342459b8e25169a37f415e96cf1caa3a447198b16969b331459b8e251d220e7c2dd8df112620fc437c96bf02ce2c5c64b83d71ee254d4076890d14ca2d9258bc39f1be2124471e890b162e308259bd20d1d212c869128e54962f0e1473d42bd8f921d6415e80ff1bc10b5636282d5052111563e587ed079a1abc22a49f1891e2ffc2488bfd091a30044d2c16701da2692498c39f07ed21ce498868d13e11c4696e82150a61193e33789668a833bdcb088eae8a73559c808452b8b6614aa1f6c9032b82548a1bdd2d9045509e68df823387da466c1c48f18838300141bd419981da245c951413190e6125204bc7a1104e1e7c3c3875f009e1bac2d093890b4a07040df84e30262025c3598539030209e445d82330331053e18f860d029d113e2f1931e824f1824184815f091a1b8c2c081270efe5a74a8d9223003a2094415804b0f0e20fc3e888bb0c4e2f549c285eb0bca01ac227854103321c44a3e864e96272a4c00d483b82ba20ea536c4950caa29b24c9c5e922b1229e373970b13251a8634a80a1114d146e9f6851b0d4111367f28fe7089a3faa572c4e315c92c4640a921d2a9e429a57bc3830a652b9626f8ff085d316dc1f881f703ce0ba497b4ab1929a3dda063c0c7225d2aae81a81b521110ba611382e8929b3d3c0da8f5c801b00344a64283801a0a0a4e2c00d13891a8600686a08513003414448a7801a229a295c00d0a5503e600680f895270034549498d801a2632340c00d0d01157e006855e8eb700343ad44c7801a131a143c00d050d15b6006856c82fb00340be4a9f801a32a209bc00d026d16d600685b4953300349974a97801a2fb254ac00d1b4129f6006903a94e7) (ReplayFast.packedGroup 6 0x2744829281110a1aa43958a8d0f964fbc48545f595120f9c53b427183a209c48b58191175e518c4858a848ae30b8c2b887aa8be316cc03680548ba3078c8b545cf872a14ca162c7ff100a1e4439793cd0589170e00088d3254600ec737801a8b7339bc04945b187b61a948bb455f8c7a316c3098dea8a8f4dbc9dc452b8b5e1252283d1b507163cd2126c24d201913f601a83da8473105c11c44bd9b8a49dc21d844118a112ee775868518d9128620492f288671924219449393ae26cc50a40b787a602da248c167135d123e2e885cf0d9d1236178863488fb492c7b9447b8baa0bf4128445989da1b5c297444587aa0de211dc1ff04761d9a21cc67f0d12157c54c402980521ae2219c029257510c60149222881300a4a43440580521cd21f2c0290e8d04d60148134875300a438a436580521d3219dc68d0d061252163c99d036108f662d8fb6840345547f5825d21b107b627688610389062e469801a80ab015434a818901421dc202ac23d1efe01520c4c6a10cfe140202ac77109da5a9c02a81c482fb00041fb41778002276a066c5bd092900a60be8177019a00a4248848d0832105423384690d8a0504a258c4c82fb05dc247848d18a905de066802902fa106420a817682fb059c01484150bea4ba435e949c82ef119c0bb86bb031503360668029082a05f40c484a1019a00a420a817d031207b4249848d188507b6249848f03da0f3c620817788121af40bb41ed88622e6c21941898d6a12440c493f3189e17d45fe94752e2a0b94967418b896217d20c4c491091a31320bec491091a05f4249848f03120f8c37e8409188106260148415092612342508c4282fb3134249849107c630fa0bbc6bb0b7104ae276873c819b106401440558a8e1402014c12b005201549068d008053033c02a80cb241a00a40668cbd06765b6c3ef87590316375c099c09301ee03f403840cd80aa4834730841300ab08040c48055058e00840998177244a03320bbc055058e08040108133031205f40bb8e82819b00a427292570f5e1fdc3d4921f02fa123c24680cd08f6394c33996eb1bf607b46ce42c7805205f471080551c2a5b34703812b19ca0624912420183120154095817d005208046728e211c2a5b349128e06840308040c4805502fa0b1c74181f11a86009c0bbc177244a3922163c201058e0d940f88d3c86cb05f40148027019a39da163c17d00520b1c66081f11a9e3a2c1cf861501fe35ec6ee81b506bb098c34b42c780521394b6b80cd0fe61fdc013921f0f5e0ea41a3838506760b1c0f88d331c6634b219dc1f11a91080601484e503120154095817d1a0e33ec64696d70fe61fdc3da921f0f5e0ea41a38ced0706372c66784bb19ce38cc68041898312033c09583648313015409581890401033627280cc831300840c44201819e33920c4c0cf026700a4272812b02fa341c67d80cd8be25b5a02ac411005205f402a8e21026638342e196db0faa20bc0668de723fa07c469340cd826601540148e0d2db61f643e181e31b125bac7258e0680ab04cc1008189196600840be8e7706760e0c1c38e2d1ce214340bb8e45244a0f3c0668054867700a4b6e96de831300040c44055802601520c4c20102660cec0c49225195906260c48028867700a40c4817d198205dc01382c783e23242100c0cb026704ac0998ce483131244246954b071625f20bbcaa1075104ce0958133199604ac6788027025605f468380292db61f743ed82630f5e336c67b954b01fe3232099c12b25fe3402095c02906ba111426f812b004a5b5492b81890f5e1fdcb6b81331c8239742468e591cc216ec0bb8481184a0fdc1c580d1195d05de249848f184631041c283cf1c5504ce0958029088a104401284df24ae1ebc3fb96d70f661d643d4921d0266497cb76825d1bea36dc93882c7057235d46ca41339a864bfc73f412b8256104c0bb412b82ee11f4222802902563904b6d87d90fea5b5c20b8e48825705dc248848d10d608040959731189904ae435812b28ae1af4204412b82fa233c1ae84450052124c2488c3f01aa12441f183e51842284435a812b02661aac2488c53189e19bc24093f11cba350cb6c95a2840317d4435973082ef11f4014844509be0d742478491091a381c2028e0d0676170cb6d87df0fae1f6c3b5870b09fa0fbc1e78e010976359c0bb8d13136a31ac6c484390a7a553c25e81ff1c9905de23e8e0709fa0d740148445080a38341f783cf07a65b6c3ec87f52dae385422c845d076a12442468c4d2d9205dc100815289fb111401484051c1a5b6c23e8e070fb21fd4b6b8e150926123c2408c410bea12861e79730880b11f4703844502fa00a424884111c2a19bcb6b87f7103253a46c4852b1a26233c2028c5288b300a4693835d088a11f4703802309be116470696db0fbe1f643b587290eb2205c92f96ed04ba098c6f38dc7064a27c40f18d891a8a35d42508d7c88b3116470a866f2dae1fec3fb87f90eb2206441a96ed29d2259c6f38d89058e36aa22cc6b5091e04ac09986ab091a11642838c5518460f941f18a1318ae4fc457c447d805211142498cef0f8a1fdcb6b84fd1c2a1f6cb6d847c8a57123c248848d2dfa313227ec417092633bc3e287f72dae1f6cb6d84131cb912ee24984912b0911160be84451c420d740be835309de3a2a222c35d02fa)))) (q (q (ReplayFast.packedGroup 6 0xce04b8a8b012a024454286070c5621144238843100e1e9441380f314d603244eb8589151200cc34440c99516025404b8091150a181c31588470f4a0324079c09512060b9a04ac659012d02460488a6b054e025c04a8a7701e62a2404893dd14d503ce04b80910cfe29aa048c697012e196404a8a77012e03cc544815f0122174c54540f382d6049c52b861d01e6025404b82af28661a2495182231bfd049e04a8a77012e00044eb8127026229ac51782230682013c1518a3d1512064c1f181bf15061d7495396a88263025453b80970cfe0a849ee8a88824f025404b860914ee1a24535867f0542277c5444095812a089c0988a890002275c04b8621115222b454580ed0d2a0594517927b2546295c14b9301148e28f40938a8306ce02d43529731119a25dc209846107420c5c1e04131812a0f9c54580292e5e2a3a064c22514d5025e14f829702622a2c064849d151a000415982b5145e295c5238a6b1072025c3cf8a850f0e04a463a8391147a09c452e429f819204c4545800113ae12745468a2f057e29ac04b8a8505aa0f6452b860b053e20e4489879f0f36126c3c392a714ee518ca15927d032208b451e916b03c2078c0e88a5d05ca24dc707839b1f890f6615f8a6b145e19345468b9905aa04c454580c9093a0afc535800113ae22ac9b0891323da126c2388a77118a52445478965128a28f40d281a31126226a1c8c13115162a0c2c080c913ae057c33442d580020324098849d07e50afe10d813115160e445418581151a0b5431a8a850e921bec51780c90dd228f444682f9151e291c52e83d90c964d7452b819305360afa1c8c2d5151a1d2437d80c902622a2c00089d70dd21274455821b147a4b4c446853503c64d8c4b288c50722164432e83b30aad0b5651780c90002275c0af813115161ba42918a768263089c0988a7705aa29ac11489d70192087c5178a3d009e0faa098c13107be2a0a16ac131150629ac16a849b07be29da24dc0c9151a10ec24d8a8485ab04c4541858d14d60324546829707be29dc21d867d150904c611489d7019229ac24e8a8d145e04c453b852905aa012430a936123da1e6c9538a470ae21a841598a572d521a12350c4710c824b8c461935b082a117e4b2845f1c25185614b829f2d2e184c52b42d5813a032432687ce82630274376804f1b761f3c21d82a7150903265468a8902ce0324545813114d600a49e98a8e8263032451781310c2a2a0c32682d48c2b0324545800113ae057451783c50b020fc430a8a570cd30a7c26b4615856622441cf8b22819328bc00089d707ce0f8c53b8a83009e032451e822314d622e4395872f0f961e8430a864d854a291a30ac00113ae057404e83230c2a1aa49c18a8481930f8c54183e714ee28bc064822714d503262c3800113ae013c064842b0c9a295a2c4c43d28c900ce1ee877f150500a60198a8d0b3a1a241ee8a830b02291c51782a90efe20944138589107e0b8c33494010052295a2c4c70100662a349898471148e17a4411883325d6192435040338e920b8c51782f9148e29749f9864b08e2162497585e30066295c240829b150e20444868a848b131b7442a88270b111a862408a868d2f08944eb4523acfe148a344c65914ee2a2c000821b13ae28f404d95ef2a1a20940c8883f12762a14ad48a572d1a28ba32cc969148d174e0af8223145e1e9c51e4589a51a148e10d8a3c854f0a5c24d82a71519126e18a809511a603b4308890b2d8e04c437b863f29ce174c42b8d690a461624311849b0b86125417281670cb22a244b293c6812b29ac04a8a6b0d122a34b638131082a5c42344ca6b054e1b9c310800113ae057419187a30fa21a5c1aa83670d122a0ca918a8a8d2f1b9c00089d702ba0c8c3d088270f46201c3cf883f0cfe2a24076943312421a5c545936308e2259430285a10c4e15642274697ae62104c2dd83a08d2b089c02e8695072e469a34aca8b0c6a2a3451780492b52295c10d82a3147a1e0c0c986738eba06fa31ac16501da0ad49428ec31aa902565178095052e0aac546893f0261025600089d700ba012430a8a83283a0d9c36691a70002275c0ae8615150618d419187a30e6203b433987f1012a28f41ed916b1242344a344ca8d0dce00044eb815d06461e8c3e8835506ce2a0c9dc8685843e28f233fc00113ae19fc1f183e7150629dc3428615009e28ba342c2970542232c52b467f8cfe0a9e1538a468cff2a2c373800113ae240c3cf87a1107e209cab886b30c4e5cbc54785e9148d04c6545845b012f242c1aa800113ae03b44568a8919922a0c9428a7702620a5c1598903145e291c04b8a5682632a2433f880b0f4a00044eb890b06aa332454188ab0c221bac18a957905ca1a143778657026224d2342c3150dd640fcabc467f8002275c544861126c64f14a39896488b75afc20896c685ab0f7453b8a8b0002275c16a8a3d11c228ba16ac00113ae2a2c481879b0f221e7c3c386f9150a0c542cc82d50e6e295ca31819122d6070c0e88a5d05ca4eb42588a8685ab02d40b3845b14ae0acc07582d488b702d42cc800113ae240c3cf878707ba5afc5429463032245ac33f83db08b6344a33fc6f902ce5cbc25881d114f919f630888ab07c61bdc544849523da4f144b2887f143919ce30a8a83271218d637586ed15160f8c544461582ba) (ReplayFast.packedGroup 6 0x24841e04225a5c6104c20b87b7207e117c09e40d78b7a16bc11484f501ae0e7454e806107de39bc26084f91a5e0eba06bc665241a16f406c8229093613d420d8413082e08e4014892b07625cc4351931f0f6e34fc32889cd05ca09440fa81e321de04f49d98f7706fa306460d8df902360894af1837b1be6166c89c87a301760cdc09a9145214e035c13840d98936036411482271abe5b942de838f10d60354b1c92e3082e104c69f931308d247fa24dd20d093513d627a85898ae20fa41a945718d5a15a62db817c86fb29c450c4013879e0fbc0098e05095a12ac002837c8ac750ec993455383fa1b4c99842bf86424e2c15f4151980205445ff454f88d2119c0a094408a8b153c2a985308a6b2aec56d82991591118e12b8f3c88c30b8c05181d103f903462dd80d108c61be418f8f9708c1118e06885350b763e5c73788d309620fc41e085450bfe56fcb3a84628a8b14d406884b10b763e5c73783c107e2234c07f8d6b0c7e23e46bb45358b760c7c7cb80d108c11476307851d2039140637b8fae80db481c03685011d4e01b4280801d00463aea280d20d004300841228eb3003a3d0a036c0ff11a601b41f183dd0a0235ac32080451ee25afc47c86df07b63e5ca904501a37a01b607f806d0c820e7c068814f08c216ec7cb446191a6215c1fb406d80da034446988f901fe1b7c2fe84190bee10542ff841b0ef65b1c29a84610a023dc416783db0aa22892230c8d30bfe17dc3bd968707b62c4c01c846111420ecc4b2406d81a201b41cf85bb07ed01b606888d311f201b407f8641284217fc2fb96870a8a0f6c01c8b128a8b5084b4383db08c24c5c0fe45358a6a3e34011900a8a6b009c4a1406d81a203fc2db88d311f21b7c03686f907d25afc29a841925660ebc5028935050e0f6a036c06d07ed14d646986cd0d7e16442ca88a12c4618f2297d5970b22165445042bd8b1e162c2c68f4d2b99080615e82008a4707c475745058d5a0352281c6e12e1e23f227ec64b0e820b0a24fce0b26b111ce07f920d08e6126e20d864088e70e743db8f67082e106c3518473241a322c20980a1248a004401d80391612383c5828b1916162bc41ab917522e619bc8b74473873a028423980d5241a0d4c26084c309f223e436f80ff0c82322c5c68901022204544e383c1075d11ce35f80d123862522230d42110b510be068854487d71b341b583da87b34b648d5817c875f00ec27e439181da170c21b438d95722b64563893715a50c4e2b59320805b00b409a414782fe389c0dd82971c260c4c28780a1075e13b40a382551dc617549bf91f305160e340e2865f0d9e0e420a3c5bb1e1213b40a389a0875f06ec0bf8e27052e384c1898f1504c6528478443918a1e13b405085d5038a44a4280865f26fd0e3628784ed014217540e282970d9a08ec2a788e325c64f621c3c17f1c4e416477a4361870a53249b38d5886930d6c2f98a6e857b0a5c14f9736847b17f411e4127a4264d22086c03900c1007e00f8eff01a2452c2dd80b981720e0c389810d024e059c29785332c0e142c37c8348824f1c4c1c18353202a007c4a58efe81730af4895810d003e3bfc1c383dd017213a47f48127229502e61ee83c501720d343d487b30f5a1ed490f8729102e0d8489f94cf2146079c0f2914d1a0a3dd21c3c01f1dfe0fc41cf914a86c31c4c1e283cf07ba44dc04490611342452a186c3dd245102e601280270171043600f8eff1262452a05ccf7503e23fa200fd14b241a007c389914b225602e40f880490b76268448d8472803f02e40f88383021a45340f281f5214614f415e912b223a3fa400f9179249e427433a841922910af6906914a821b07e405cc10d0d5a452c08685b30e26268483080490722246c7f4920d225613a443e874f0f6a10bc89b8387061a022405c8792821b452c906914d07223fa4024912b07d6246c0db838d22f23dd400e8049071a0af43d688170f661ca43d487b5243a452c1c88fe909c605bc3898dcd0b7626841ca9137006204341d78361096e141428186b10ac6483c36e8821086210243358d7507b244721d7d13f078a54ecaa792292145043690f8335003a14ec0358cf91282554c67794a5075e1c1405e8581241e0bdc0868477284620aa1f5c49f07230e447ba801d229601240f081ef071a4834851911d225613843a843d983c6428a1c6d14b241a0e0c77f912b0c2e0e321c8c1f322990e363898387226e3adc8a5437386e60e0c6868f3a86f7218c75743418a1e484a173cf3f041e3ef40ff850f043a087c3b68fef2a9e1da43d892e70ad23f8216bc0ed27ad0b56377892a857f1b9c3708c80854f12541658918853f098c34e42718a7a138c011856705ae586440a804b197108961848305060e2e8a111ca73036107b60ea822a824f07bc06884f1024d04c667e9254824f2224adf94550e921a2a079d6f903f9015602a85f91b5103263d889a2812f0854b18409583de0dea048c33b204900ce316854d03d900860128021004e3a62014c033005229ac0488a89012a5832014c2270051024601980290452275c517809701222a1430383e714ee013c41d8a6b044628f40648a8306ae0e32064c3e3005100ce0148091150a025c21f843d0be900a604a8091150a025c5458033087e10f453b8a8900025cbc4eb8a8f005229aca8883dd1505)) (q (ReplayFast.packedGroup 6 0x5b439241d38066197a0c7c0330b76127c00084192d7e0fda0b6c62d28e500ce0c78033039222340b6418f8066063c147800111a613b421c841905ce0b3c990852d045614343c681d30ac6273a173c18f051e00044698033087207242768419086a0e7c8d081fd059e4c8434942cf90b23aa20c7c28f0d1a1a0c36b8033031d076630481d8851f00cc0b6c4ed26ae123c30140338002234c0e485210a5218cc1cf91a1051e00cc0b685df059e086409383f285a7007c88d90cf222e44641b08fde859f000446981c9051e14840b68633006614a41ca839f045620dc00c82ce851f072429486330c5a0e541cf80010d8e0a3c11588370e9200640f182cf07a2131a167d1a125c6234c45f428f839208764698592839316ec31b84ed2b5e18dc2dd9357039218dc2dd88d3062e117a0e4c6370b764d5c31b85bb09da56bc4399321000208140e492d70456133431b85bb09da4c84469831710e608140e492d726fe172a0e4c0010b765cbc35d83f301fa16ec31b84ed0a5a143428595af062e234c0e488f9092d077e37e931283b319dc58e94bc831f13b448a418582ba05644ee412b813a02262c0929d273d017e469879c80ab483402a83831dee017c9ad854080bf01541c186ad1e0a02243d6881700be3a7c0fa81e51dea3b5c29e889908323c0202fc05507064d6c757802700be1ab478280890f661ca43d487d5243a1eb427084ed02563b5c0f18ef5109e3b842ea91f326fe14240ec82d326b232d42cb93a68257205c2f194db1afa49546a2808f1aea055c36e82b909aa4dfc770841517623bf206bc1fb1dad02265a68d590a463a7a02acc9d09da483477b801f00aa3c1427085bb13423b140c286330256116477c91b30c8e309c1a385fd0f5230ac3da86dd24d6022421380d6830b4834392417983ca3b5a067c0132365010602080cf05fe2752067c04101720bfc26184c102f2033c48882b701fa0b3a067c0b9019e087c1598532819f010405c82ff09de13ac15b8baf0c62242c10a8a650da902e602082ff031e149405380cf09860104128818f0a4a0e0c0c2866503ea02e427784f105ce58ec86891330ac60f0a05cc1df0986033c0208251030a063c0bc84c112220854532828f248e11c410e852505fe0b8c24380b9183200a451186eb2622122c5f1428f8a1e2ebc30f84112e61077e27780cf0986010412884f1030a45840fa8337004a078c0c78383068213ac26e8665263e0804148834d1be61ebc927881f0a7a0b9c855864f211d063e2dd85330d5608741fb853309d6121c0ef418580820bfc27584c10a1e16ec0c28df10d56087410a818f03be1bbc34384ad0e6e1a741f841dfa63e51c20c7c04105fe16ec0c28df10d5608741fb4185898613040bc89111a7d0106275868f067a033c27884c3098201041478185274600442dd81df031d0a3e26180cf04a213c4275868f1392087410781fd276652e4b55418589e213ac10781fd043a04ca020c50f0436370c9d19303152e01041969424819f143c32b84eb09820bf44c383b10a660cf466c828f09e20e5406780010aa5033e27884eb0982033c0f283f3030a16c2355c4c30a1e1bbc981934b04a2195c17e889e8d5349c443846a781da4a1217dc90905f6081498346a18d4e1abc2d2433b86760c022c4c22b064a07f21d5ca9f23ed0d660178358840b16dc10283ab0b1108f64e889eb08f227b20d4c04b12c5062637781a92c42588c30781890c7d06a646981f7035208f234ec03d2afa2a5234bc1d122d51a569e580288d13084c4d782c68bff52a49718a508b671bec2ff43ff8df60ffa02ac5b300a9165e27688e7264103361fb8949019911be674923b194e10442374563873e158a0ccc1990721164e2c98d6b0b2e2282342c2f90e910c0e18192fa8d0318342f0467f97ee0bd453f467d8022068c43b466b80ba062a334c2db2915197632e91eb0cbf16ec2b1465d873e47aa32cc64115fd193627191ea8aa7143c115820f0aa5192e7a781bb1d4d18f63208b8c8c570c947c042cf843e14cc1ca94352106085420081a3050a18ac28785ed02f226bc167830114ca224c7c242cf842a05e408882cf0a620adc0d1801a8c57143c10f928e8c2b07bc96c45ff90f2190a155c2ab11ee0c8c359970a8bf3040c02e8b1289234b8c8d084908bef4e848ce93988beb074c2eec0710da5174e1fc96c68b530fccb3583f68b2b5a3410d8b1e8ac7031429942938ac60a4a2c7c58f133d164698d896b033a29d41a882cc8b17057c3c440d1853e235a062c39f01a102de06280b68a23138c92a428382820a0a06dc60f138902ae0b880da8143028405542d58bfa0b52222c511088915be2d6886c830f15bc0c344d989b21772144c289049d010e3db80428a9b03fc55a41c98286072227ac31511c911a614f8c1288c72aac8ab445f89da1a02080c54d02010b6e07582da87770eec8f2417b849a40aa09bc17b026d0fee8fb828b054d09c61389158836305e426581b109a217546b94343864a0cde49c829f08c63d4a138cdc9206d08e69b793fc844b08b45ee40098132002206cc3fb0685035e2c08430806f00dc030c6fd238500de113803701b2126c56d841300525cc455d82f100ed00de9068037044e035c1124037a41a16bc06c822909360e743848a9d00c20fbc6e58e6f098216a401b83af097a) (q (ReplayFast.packedGroup 6 0x12dc89082052326005c8c6802322ca009419a80010406103402592e7017a1ea43d987ad243e1ca440b80cd22f601aca7a8cef294a554c38285810a5a4ed2066c20503fa01fc1078d131c860f8424080cc884306a40fd802308424592262c1a903f6008c8b296270843592c2a9440d89ca008c8b28025081a10848bd95690f9110860d48f1109ca12dc89082052326008c8b284e1081a45ec0358cef19120f14554440d8352008c00084e31415080e011916509ca12dc890820523260e0c5a687ad102e1ecc39487a9243e07ec7fe961103523c440b78017004a0cd4101917b00d653d467794a519f2554c2c081570096483c382882b0e7e4ed2101c02322ca07ec7fe83832c22005c8c681a92c4e0e8438d8411040507ee25b912101fe008cb258f1109ca07ec034854483f7008c8b284e5096e44841029193081a41b40178017231a009427084b31912055c9ad8411232a07ec8c0440d896e448400b820523261394011916509c20cd41e490e902ea078485880690a7a06a4788935b232a17148c3964b2a961ac441684d509661ea4383866d0e9602f4161945f0b4906a625b840c802f008c8b284b7224208148c984e50352465474090b103c2005a0d4d35b002f008c8b28ffd002e1084b1381a921625be426284e923291316011916509ca12dc89082052326005c7fe84212c4e06a485896f9098a2d343d688172c76083c000816904ba16748748439045513a68b8802322ca12dc8908b93230e43a41b08415230106a600b84e5096e448410291930046459421096271e223ff401284e1066a01a47408a07232a497c5c9964b21d22d34644870703521ea200bc023002e4592011c47309ca020c25b9121040a1edc291802289cb3e0425b81332241138e1c18e23098912de25b829709c6384c7fe84e522ca3c443be918689cb106c1af44e389c61edc8b244e3896e138c8c984e503e23e040f090b100d24d6c8ca8f111d0246342748411230113a600e9405017a012c0fd44e5852e15ba0fdd2e70f5a205c3d484e503c242c403494e903f61c1c6a2828d283d138e25b829703e6384c35681f91ffa5ab48b284e91f02555c3ab87b10a6912de23991650a0a4d6c8ca84b709c514167fe8473129632148b2963b04c6005c8ca8419231912de23991650a4a009414b84e50bc6461c645925708221ebc8c087e7129612dc97a917089cb139426f91650a0a464a2b7d35b06bd154eb088ffc8a8b078485845359ffa13a4aaa8f808a5f322c31e44e3802e463225bc4731311005e00b8ffd096e465407f89b7224112de25b80171ffa000407f80f501f6448470794a10072095492290e926fe33a43c285dc896f005c210c19f1ff9005e0f981f103c24d6c8c98f81002e42c2206c0ff22410d7e645865880473e047fe91932b461d3c3a987b5102e008c29790b109c611cc43592291e2245c48c383c5083600c4432835f127a465421084b723ea4604206918c8a5f568c3a98817141a459420d919529d2105c8c644e3941a4592011d5a30ea6205c3ab87270e9e487c271802322f6175c035853b19f25294677925d0ace5b0c0ab810b0b020494296d45f241d14960f88f8088fb11f41a745239c2608148c996270836104c20b9187232a4604869918d0d4619bc291838f2735148e8b8842118a513e65778ad91bca2bcc9e3433398be0ccc50a442b82be500c940424397ee090c61b4333968e2212114c5bb04522a7427c864084530ccca73861300c21bdc97680db0c8208a44a483ef11a6167c9ad9245075e17f445083b312ca083423282270a690186030842b044e14949ad85231a7d14961f38e5707ce14942dd842b044e34fc5918dad19be14d406381b520f60e14491442b80c214942dd9015043e08a41f383e3044e01242158c2914162fbc3738885120a026c59a442b80c2149480a822907ce0f8c11380491646282c60f8bef166636bc2c3842a8a4b0f9c0b383e30b8653f2291c5bb0c81043e571810f15c1142e4f293c713d50fde3c68996848719fc9d48a7e834f105cb5f800107ee106c00d80fd0a45006e20b96bf0002234c2858525040a0ad43db80ff01ee104c296852f071e090c20d8f952b2e5a3c34083f306a223e4774849900fa006c4e78895034e07144d6896508c22a8c1b143f380020fca297c39b0a591496292852d882e5afc0be450b882e5afc00083f70a16149620d852387361902285c4172d7e000446982b3049e152412584d10a160fcc1cd88f90a5e126477481110781142e159824f098649b48f984170e75142634d8e970d45139e273864c89e323ec56044058f0e1012277c109026913ae0da8ed289ab009463f44cd9752582c5de44c7ac9e07bc8c9429582a6363c14a44ada2c20e2c1bd40138706004c13c449f969a212c74f40d79e0a3bdc06b8e9e891f18e4318854514d1112e2258b15133611d451c448b8a3217b222fc1c9040a1b1c2d68f890ade178411d858888b3105c351443984fa0cb419792ca884f0c943a4440780d25044aa743f197b630da1e8c301014632121e1c64b1eed0ec60e88d5a868300041f842f591a62c4a173c0fb00024f4c1fb42cf8fde39bc08b4093ac7e435a03ac5bb0126101c1f9839500e904ce0008132851f3f5c12b902e83a70bd4281418f8b06026c399416d816a177a019d35b031e074c019841b0392) (ReplayFast.packedGroup 6 0x1564110405583920152141c39f0cbd02de03c80b6827304e4141437b840a26e2050c6ad01410dce113957a86b706a4ab043498cba3ce2177c37304f10ba617784fc8363130c0d842a7a3a20dea0a7c14f29e50a3e05a80a6851316f429541778be60d6c0bb834883e70cac15341e7842a0fea0d4c6ad0ad2079c0d485b7040a0fa40f994710c1e58820f9c1e70b6e0fa429941e78d5a079a068c0d1003d079e0fb820507b2079c37040d181a20a3a0f3c1a90512081435681f3045613dc0f381a9040a190435681f30ad20ba42db84f3184e2da48cc85ad02ba0124b09879f0f461d7c398928116f245ac0c881bf157113ce10286ad03e65ab4279894b202913ce0d482050c821ab40f9856905d20a2469d8c3b264e12b601c818a83f30a7c25680d083e71ab40f981a92d5a228c10286410512086c0f381f903ee00847b2852f171a094c0c687570f6213cc2ba906689e7190439c8279007e491c61d801f225e552c78141a983ee08140d484f312ba15c2279c5b71f9213cc2db82050ae236a4a4d947b0d5a17c44bf86e10c520d02370c5b7014d0a262b886e10512093c265820502ce0b1a370c289049615c42db83e905d2029c34b8340858f4c3c97182c685d305ac17442898d5a15c40b3828885d308143809290851315c4102849105d215c42db803901964f4c6d482890c5a0d02174c20505d106960d280a68c4b09845c6812fa2a247a431291dc8247048c09792368daf0c940a3402380463fca36ac1a707411a7634e84988da70aa4ab886b317a91b3e10a80a682ef05740bb451b886a146a281c0b3148100060008502817f000405f433380020cca247c8d3091d142e000850a830b00040c242cf80020b3a03ac00100e9117e469800108bd16ce46985b287ff234c1ff446f91a611ba365c8d3202516260008588847b000411e45f5800217d22fcc8d30bf1164646985908d83234c4e745a9800216a216cc8d305b10df6000837c8a030004280434980020d2204ac00101291ae6469900683db00040f645b9800216e22f8c0010be11ad600086d285d30004174451b91a6146a039c00100e51aae00086ca8d3b234c4ad401591a60052349c001132d1a3e00089aa8d1b234c4e3468b80021a4a27dc00109f5103e469840e8b8f234c2e3468380021a2a340c8d3179d124e00084928cff234c653467791a62dfa2a6c8d30a9919c64698b2c8cdb000451b45cb91a6172a1b6c8d306d9196e46993348cb3234c53a464f91a631e2326c8d324cd192e46990548c8b234c533463d91a6409a31bc8d30cb518ce4698a028c5b234c47c461f91a62442308c8d310e917ce00085f28c07234c45045e191a6224a2efc0011019177646988828baf00043f7419d91a606722e4c00113a5170e46986c08a3f234c28f44db91a6136a2d8c001110116b600089f28b4700044f3459f800227822cbc00113a1164e00089e2838b234c0e2456f800227ba2a9c001141515160008a0e8a6b00044fd452d80022852292c0011431148e00089f48a0b00044f644ef8002285a275c00113fd13a60008a1a89c700044fb444b800227a215fc159057d103610282d487ef112c587899b16190fc64d08041806601021e8c4e1093d0eb618384ee812758e401980931e0e13ac75f4093ac82024a022c40d00890e6ea2e846c86bb11cc642422b83de03fc00083d906ba4bfc9ad81f3045628843db80610736419c00b439b8c8200044c090151d9a15e45268e510552331c2208b750ce24792115d2ff06ba03fc1ec80fb1cae00049ad81e10456190451092450f6e48441fb84c30d9a1afc363867d2b56028c16783d1191612c41f8435d81f600049ad81f305ce39bc3f78a091b05051e00b814702660eb20a3c35d07360e5497f81471d610eb61ae839b072a4bfc75883ad028f3bd40a3850509c50eb61d68ea106ba0e6c784838325fe3ac410281c90b763c4c78a8b4d2c761ea412e8401243a13a477143ad86ba0e6c784838325fe3ac400087490a521b4c115820f2c220eb444e435d86ba483478443ad80663c5497f8eb1004e1884102898303fa034c771435d80663c5497f8eb1004e37c42dd862106ba3bd418f8983075a3b8a1aec14706b914167848339110d140e0f092f689d3094415c8d7501a63b62272c33526162d32271c0331e29131620a894b2e6112de8ad825d21b9121637883df14d910f620b8616817f0df460c815d06361e8c39893d1264602fa121c5b705fa195c75440b3844e2fbc0008a0b01665cbc05983150486419c1598c2918562ddc2f4815d0dfa4c4c3bb84710a06308a059c0b31849090e059824307c63092121c0eb07de059c03081028167090c05985bb0b4502ce21e91ed08e2090c18a85b711a612146f486f1093a191424a80a90caa02ca242c43d2c1a127430e84bc887b0c5414b91990b76431a121c48518564f2c24e83152332090c8f6960d087a272ca0c8a78890b0c5424e84f918564f2c0b082a51489058637b86ed1856058424e8315064647b43c5879f08e21e1c24285c909f229e425b861305665c8a25bca4514aa1524a41812914b60ec451d4485939647b2210c5b705a91036019897e87230594308839084070abc8f941fb85fe195424292d7040a249a0d4c6ad07b1033667c853b27d5008e9068017884213140d48f1103f63ff40b784e50106))))) (q (q (q (ReplayFast.packedGroup 6 0x3640a88bfe83d72dac56d80c31a7e0a6c1688ba882a301345f78adb0b3a270402780c3005227340918bfd03d600241688c0711822ea41a0967f01ce2cbc34b81d10322054433941eb809a2fbc56d859d1382013c01489cd02462ff46028607087e5a743b08bfb0472029a06cc0c32e5e04540268bef15b616740618029139a059c4e088c1131659fc5fd8b2f016a1a5c0a988510761013606183e7180608c4602812317fa181c0f588c1180e2704026848107ba2fec04e858101121dfc1d188210b4e10245e6404d81860f740f58c0717fe19240618fd915b60f9c6018231180a230401489cd02462ff44a789c117f60274b4e8581011255c402683a5074e20ac41187990fa220ccb0183cd0bce0362118c0c307ce07ac4608c07180600a44e6812317fa270437c82d107ba2ea45fd830901ce182c04e858109622ffc085843283d75cbc0614193890215246ad830d0b4d037e36d864908ee19e406f8852831f1794930415182162ea418489c10fda0ea49cc809d07464a845fd4123818626945ff972f0052301c4e6845b180a56dc5b540c39802054460286e5046a030c1ef8bfb1382057c0918049072e4a046dd872f1832201407684a7124225c2091c151180a08d409181eb0325048e0a880291a7e300460289c102be048c0038bfc8247030c0a88a4116d6300411a85912832048a0a8c0c3043e030c11a852907be2fec4e08c0102be2cbc0a88dd10ede1dcc3c387310fa24a049dc804906aa0e84485803717fa0a5c1599463175105460c88b991a71048e6038edf26722ffa061c3f3046a030c60286a717fa30044e08c030dd2057c11784a910061e1c1188b2f02460acc5b58ba901ce09ea091c02904622cbc0a886a50746030c60285991802270411a8c030dd2057c11784a9100a209c40092a5031e0e0c4a7895309361b54293852115661684350857d0afe23cc5ff83b30c66071460389550b7e0b0c2ae8123179a139440981d12171054611a80c3180a1a9c5fe8c011382300c374815f045e12a440187e106aa10b40a88ba8818718841178c03138230040af8d3f018508be11a8231165e300460186e91382057c1628c1901da00a41f98367045e5cc43528921094e0fe41d18bff08a61ffa162c3f3046a08c45978c0118061ba44e0815f0d4e2ff45b581511752039c16284a710061e1c13d42c5845e08d20a8c231165e300460186e917324d7419f81a3207e00a40c58151076a11ba13dcadb0c160a6c63a827b179a08e60c88696846b05f45f789c1046a00246038c0102be00a4a2388050e5e2b6c0278239018108d660089c117de301456d82350b1508e604d8828846b026c597821f02f908c660189c118022c6c6018583138230041f9817d2a1608be60081a912aa25c416a8c1901da0d9c490418f80922704600815f01fe08bc60186e902fa19ac0c78a931b7656345fd92d3165e10bc352422f81ea03ec02489c11802057c1178bfd046201741ef8bfb15b6245c1cb92810c3a469c3958ba903164a9c6e9898d0b1e2cba118c0ff17de08a460284411296007ca1a8c3a845f03fc60089c1045e2fbc1148c0515b6087c2c5809b165d08be0148c01138201240af83df17f64a043978805288e301c378839f01fe19ac54989c11802057c0d488c31ec230144b889b0831f00a46008c030ac61ba40be805d031e306497686410bfa106420a903f0cee05420c7c56318060124600866b1526063c60296c7082a19020c7c9c102be5a740c78bfb08062cba0f5c621183203b460086e5035200a40ed81eb17f60d9ca0e973112421af43628411082a054434d903e83d70f141f941db806e185a0c9c6211a7e007a0c4c6ad01425a3c2ee8fc682eb18446de40c39566563435981da813308e4a914009ae5e108c1b1800914de28ac027840d056608144b88099082e0b641c185bb02f902665298a430bfa1bbc98f869b0a1218ec32b84e3045e2962004c423040a0b541b1817708460acc14b80a10bfa064c0048ac5156e2b8423a809915be0ddcb6385bb07f22bf463786af03d5026623a843b0946200c3c382fd18ea2b42004c36317fe013c0c986ef06c60e0c0bb84230566081414b80a105c617f423a8487263e1a6ca8f85090c76191c32b864509c600245b9818903d6174c4e1400982ea042c23a80c3010e00245d1891f175a08d4643892d121e23bc1628099080d00260ba808708ea08bc1188bd3190e546c37488ef001223ca271c2831dd9121e050842306c6064c23a8687090e16ec298857b2a16300a243c423082e0b662fe959701421a1c10286ef03de078c16c855701fe004a0c9c36308460acc14b8c1115c62eac0278b7102ee028417182fd17a250e43ca87970ebe1cc40df92810322064c60485d116610d8e1b1838302f90d8e0bb8423052e0284171831b0f3e1e1c15982050bfa16eca8e8377263e13cc2388c4d15f62ef41b18c7502520bf410f8b2a884717f432085bb070617f437781a9140a1a6c243817c831305dc32a818908ea042c99684a28313138c2118b6e814302842fe818918d2194432984fd0b8e05f227ec5fd2362062610285b7031113de42680a6850f0a1c642803b2c950a1e1c18287190913ce2fe81a9278e11c44af44ed81d60a4a1d5c3ab123102e627680b8896b1ab425a43e98b6e17321c8c2b5072105b62cc816c8443) (ReplayFast.packedGroup 6 0x5440e08baf0f5e0abc3f385ed03161264088972f05ca110c180918882a300ec07f80e502160e8435683830bf646d400e834d0f52487495a91d52df207fc42490cc821703fc01d80e50d5a0e0c0a8817f2c66593c0cb96110215065e356817f2c9e0e0cb088f1a82a33cd4844801d005e05443d98197038217eca68900e83830dec1a684dd2421065eb279211236a13741a64151805e00743b5872100ae593c8ea81e1098e43345f492e522220ae473940e5805204cc07f803b0d5a0f9c1c1849d03924bfc010816302a20cd41a687a90f661ebc39087590fce065c0e0902d1d7a40e48118d4d1f721124017806b02e20d2c3828443017a02ec08380e52e5e0f9441385a119622e2a0e0c03b07061ab407f81c901ee0f9c0b3849d03be2644796834908925bb431081c1028d077e0e480f700761ab41f3838302ce1274842908d08925bb4310906f0383100419281e32782029c4cf878d2bcd065e28785ed0932041497f81c9005204cc14b803b0d5a0f9c0bd80c3014e273422882e306361e8c39f812508e25afc98a840127824b741808395286a2f747c2415180761ab40e492ff02c604cc07f8021052e0f9c1c191b9234a3c6c807895720ee143c2f6849902a206343ab8727160e02f40bd80c325822e2a0bdc2af04361ff20a8c26504ba459c87b827d2b95042e4ab907681d3028c00b40e18aee2f7201dc17b00be03dc089816702a25cbc074810b207e120425889a509f61aec01d819701c2045490681ea821757f4074d72f02a205ec074802900be0a5c0898167021607041b993f30e02105c20c834101c218b439c83d5064a15b4552964b05ee096c274804f1ddd070601480c3139a230481f83230f461cfc0ec81c118ae56dc63241d998b2229463341c19182273406183230f42209c3cf883f2ae24b04359857d0afe2f544538999132a064e2f5818e821700a42918b8b171a2e3c5c386e3021611dc0c980c3207e203a0c9cb8b0a460abc55d859516ad054602f817b01d200a46138553185205441578ae917660d04b468b33016a1264b978b77044604546b7415196ee30a46138029052e059c06189bf0f3e1e8441f882703260544238931518561b4c574419782a60f4c23641938052030c4df879f0f022ddc614810902162f5c6118483185608940cb417b81d2017c07b8167056a0d040bd8105051e054a0bdc02900be0ad44e680c32d7e11c407482972e5e230481f94b7064505460618029184e154c0cd86eb101d03a602f80f703be03a40a8841126e1054602f80e905a200a411389cd01860a5c0a88c211766066c18d879f0f0e0ff4a31415180be077c20b84710052089c4e680c302ce0f8c14b81132e5e40fc18d87a30e7e049408281c102a103a602f81df044e03a42088cf281d3044c02f81df082e140c070816707c6089c37e939b06f211140e084bf0992050c33840e19be209e202fc05f0dfa044c21e931280bf0d04089955102ce468408192e3092203a4014972f00be483468685330df25afc437847101c205ec5d98c2b0aa6055caf48bd7006628143a2417b85de12ec019829f04ae4bfc29c40e18df221bc3108d0d005206a42918b8b16ee2e3c5ab815705de3c84019855d1ad651c450283db0c1e392cb2c80212aca06343aa878f02f640fc070417b8a460c5410d82ad03262c7a02fd72f0052044c248955100be05fc06a86152382030c81f82bf0f3e1e0441f823102f607bcb25417b9b162edc137405fae5e00a40b38113020603a424892e3068255440c591c102f64c4c9f986bb0d7e030c4e6903f057e1e7c3c3883f046208d40ec822300be23fa11ac029139a030c6288bc118ce520c14c8be7285608b417082dc83b3030c7a2801f087e314c5dd85e903b108c65c58b77170a2e345ab82a1127505ee20b84ab090210640bd8b77170a2e3421f906282f7088c13c817b03f211148fb42239856154c61489291845064e0dd8b5482a316ec13c411382ce175c07f806102ce044c989834102a2491401c8481059e1a5c053415181fe044c98992d902ce120417c82ce8227050c07f80610d7e1bcc380811312960f6c17a80390286158c81f84f7002d044e030834081c31d0c19c403b81c20f7401d84b10d76017e24086d10cfd00ee9cd84b10df21bf435d86bd0db200a44e681670906030c008803b000a017c0828115052e0b9419187a30e7e049423886d108ce104c26c83011ef635bc299964a81c3059c070848109f503869a184b10df21af40b38481072e0e3c0708011000a017c08a88710d524dfc20e40e189024d0c25886f90d7e1aec36c8381099613241ca8029139a059c24180c30316044c33f903f204a52b403c869d0642496c0a989af0f460384127819305c2322c2928be716920eb2091c88f000903662ff850d0a2a190a061c0c3046a1204061823105a201345f789c100121be411a847101b200a44e6816715b6048c5ff8a7d02a22fec1f18c03118259fc59786a51a2645ac539822325b628ca118c0c32e5e08d423880c309022ffc11883e302a22fea118c04d01b20b94118423581860364172804d2d7e077c98a82318a6607ae180801681b3036460180c303be0f8c2388bfb02a21ddc5ff4151809a2fbc0918bfd06ae270404e8adb009e00a44e692810e561f2c1e686b70e5a1ef40858455075210949bb40d983d6)) (q (ReplayFast.packedGroup 6 0x6a4782401980323c1c9ad809e8033023c74f802500323c041a787ad102e1ebc3fb881f0f661ca404f834500aa13842ac90bf23ea05a491584b90b3a07a477d870f1d1a051c03f825b0c42033408f8ee10706023423f8f0313f222c4705860510ee093a04fc345011e0154757809f01c60324a50408f80323c040f88eaf1b2e07d40a3867508fa05e200cc08f1df6033c0f884191d5e365c78389a30f521ecc3d6921d0eb2205c92c814703ca3b5c288847d25ca52842ce866505720a9c12883011e06006420040cf811e3bec29d8e9f08324b9c78387ad102e498c0708146811f0d147258e9f00aa009497387b30eb2106478380cf1d5e496404740cf868a392c02a81e9028e03341c180ce81c73a7c7578093141903362708345093e1ecc3ac8e9f004a03347578541013e496404940cd868a0332070c34503c6015206bce23236503360f0805481930994047c1e3028d01560648f0700aa3b5c74f8ef7004a138497387ad011e051c0f78eaf013e09d40cf40c99dae3bdc74f8e8100d20094270855925ce1c1c06b94050f521eb4084921d011e553c04d8e62813f064477b84e11d3e03342ce8f0300663c1c0708ed7141a06fc3ae92a7019207fc2c180a72606217404f838309a90326aa780c90ed1038610781e3014e051c3a48af70231033674f8ef7019a3abc8608ed72df2078c0a380e11492494c78084191e0d038677b881b0f6246cc6ac40cd9dee009427081e11dae14f492a88db102a0e0c90e954f03fe4ad425285bb116102ae113803b02f9027e0b2927b07b234ec92285d71cae21dc07785d92add022e31a83908113086c5a2408588320be40f7824b054d019617b84712b6e0ba40258c5701c22f92025c6db00961acc357958f0c4d014e4d38af905f215dcb89404b8db616944128823107e20cc181402b805200ac4e680c3003a012c02982972c261e8c39f802900765afc1ee847110d2135c99b857b17be18dc29840538056030c01489cd052e0074025803b0d5a4bfc0e4816301ca014cb09879f107e23d41ee886909ae25d46238b830d6615f42bf88a717aa063a029c3950075012e01d8395018600a44e6829700760f9c5c582f106361e7c41f83dd188a2bf402582d1286a318c627860717aa5cbc632404b818600a44e6829700760f9c5c582f106361e6c95387a30e7e0adc5df96bf1ba611c45a08907266e315c1d88be4805704cc07f801d25fe00840e480e500760f9c1c182af056a10042e783dd049e00ac6228b8b0112236c29e853b1536086c5a0402b87ba0ad415786ad02c60a5c015804b00f61b5a025cabb0a462e0c0298b8c805723d41ee82b5055e00ac08e854480570ad415786ad02c60a5c1c1802b00962b2457f8abb0c121b8c3bf80890256209429d883f17aa1ac2025c2970d5a058c15782b5005602ec0148085017a0e0c0258053131e2e345e0830900ca02245a687a90e0a041c0718405117502261928da680cb1814305943318a1014e2c086e30efe04ac412882b0a761d7c3c3883f0fa2548c0298b5700ca18143039433177501965ea972f1785014e37183090c1210c431386670b82159c40a881d01561d64b0781bd04ba497a015c5b10a6a149429186e30c121dfc4128787107e22ec5ea809f019a022200ec0ff052e00ec1f383a107ba0d54045810b0a8a13bc00e89c1055e0ad42d185350a4a1dfc4108783043615ba00ec03b07ce13bc2c0801d00520e0c0ac96130f461f441e680650056014a085c08b003a03fc01d83a106aa039401482970d5a0f9c1c18167017a02ec085815101860fb4053812305a2318c5c594bd05e21e7c3d1883f0e7e1f441e686b30b0a236c0cb85190d1204140928471262a2f546324197a2ca07bc2fd900d12ae41d2091c0c306aa00ec1ee8029052e0f9c0b382b717161be4b5f82f108e20c6c3d1873f0fa24cdc4838123079a2f9462b940d0af649ca0a8c0bb0052021400e8297055e0ad40a888d115fa23545648aff1576086ca918609155e1f343e987870eea22ec1ac820a82a305445df821b16821bfc6e94151aa461f4c3e5877510421dfc5e0821b25162d0a085c03b07ba0f9c622810b009a0abc15a811d84362bd45dc8c472d1a2ce2085c03b01fe0f744bc897507ce311404580bd07420394099829712061bac3cf87a1107e209c57a810b05a2311c5c188f705561b4c2be857f0325042e18a80a703fe0a5c1ee8c4512061e7c3c380bd003a0e0c5d78bb90216518c61f811d032e589c0f1907520fe0c44b0f411da6b65b9c15b410b862a0a5c0db84d70af6042c90881e126b60adc25f96e71fb5042e810900d19de1efc5a6408b80760f9c01480ff07ba0e841aa80e50216054414b811d0382030c0ef808701160bc4355408b828e07bc04541df81860a5c01d83e70a8a21a427741c1805204740a882af0436070429a95bd0add07060e08c4517722d5459c41c19a4a4a042a38b40832f0b8c05382e503a21ad2045c2970706051c19280c3014e0c6c0ff81e30f46091c39880692a9e1da439387b10f8e022c5a6928119de3c5a08ec11d0dae27320a8caf515fa168c0ab8d24821700ec07f8237083e0e840728383093a4ad40ff810b169a1ea44be921d2a9e5be476e410b81fe3c62072c0ff00761ab40728f35007603fc072810b046e107c1d08519268a1ab41c1849d003a) (q (ReplayFast.packedGroup 6 0x38400b8037056600a42de822701aa16ec14b80130602087c03f8deb2cc25942030c029002a0fbc01b8227018601e42dd80130b6e29040308ee518360bc41a88017017e078c31e40bf806e089c061829702ee00a403c8a41002a0fbc0308ee518360bc418d87a3100e035407185bb002e0d441be838f0b5e16f418280130512104c06783ab043e21c405f88df15962b9c55180bb023637e409a86e7085231349558c4a819f1a1c0ca4061806e018400ac03707be16bc2de80e3044e035403c85bb0b6e03f407b801509fe03945208503097a08cc06795df19e60dc430e83d716ca22bc4b581c481cb03542db85bb09fe00dc1ef80e3044e004c1598f952dd201b431d803d07d2078cb13828715d1005601b83df0b5e038c11380d500f216ec14b80130b6e105c20983530c5a33cc25f84c107b612f49cd8f95002a2372071c035073a00d4166803681ab00dc3db80d501c600d206ac0370f6e0354071d35b059903561138037052e030c08583e303de03542818c250142058206ac5bb021607bc2d787b72c96033e01b80cf00da2902067c3e300f200dc159903f05ca37bc25e4079814a00dc03c82b3044e030c14b801301aa033c57d80e3006a0fbc612806d007a00240278c61028e06cc2e8809b167d038e01b8079019e03541ef80e30bfa038420b868e81c700dc11380c317120acc5de83df18862bec0ae829718c252243cd92a72d5225ea06ac037044e030c14b960d0a5901e611380c300f21bb43738a5f2e5e317a03cc079014b0f9c01d4079806e089c061829702ee0c8c3cd92a7014a033c296821f167e026c57d8037044e030c2dd829701fe0394027807907be310c6e88191230e07bc71740cf806e089c06182972c1902960148037044e030c14b82e5207e0bc4924824280ff0bf42d3871880f3582c612406d85c6028481f4061859a0fba01bc1db00c2089c0bb8035073e004c061802900da190446192ed0bc6017401b867f12ca01e481f93c680f331840e98c5480db00a411380c3043e00d41ef8061009201b4902833323da1e2c249842b189101b61138d3f044e0124030803507be087c036847104860b94332802901860e0c1cf80130b6e1674199808f08ea44d41a387a90f5a487c40b85652286448ca5381e3215101b60618d3f23da0cca01bc64111864bb407184888027004c03c83df006a185c01b801382020acc009806d043e03bc2db807f0f6e07f468985491f1501fe03c83df0b76089c080806d01420f3c1f1803504f24a6a009c10100da028403c821f07a60f3c37b83e307be00d400981071a1e12241da818a8027040403c85bb0b1a1bdc1ef803501de16dc39b80b31c8601fc0fe80d5002501b62dd80790b1a040437b81e303de0b8c113821f079e0f8c1ef80350b6e02942fd80cf00da0f8424a82791f8e4a6a036c0c3060a01e408080ef00da16ec1e7829707be00d42db859d11d6593c12380690262134c92a89cd102a206c18d921d0e4e1e8c3cd81cf29b61cc408487f10176013c1d482b312162ecc0738c20819f2ba41198d92814b01e411380c305c6040410f83cf07c60a5c1ef8115014a242c20b817706361e7c3c380cf2c1a36442668f27167e04a462640cf82020b8c03c85bb044e030c14b83e302ee0c6c3d187310b1a0f3c28e80ef03de01b40f1821f07be00d42db859d022e28c4b47929b02320dfc1dd8389019e41ec8e281b716a50466061803501de16dc2ce809f11d6593c12396610442134c3f88492822f15443018f94822b0acc080411382861d0a080ca4100f20f7c05983cf07c650d425e8079044e0f8c14b80c32c1a2bec296804f020101e603c810b80760fba05bc517274901e603c821f016e017432586de80f301e401b861700f301e408a8a41022e1954144861b0c3a16ec11380ef2452042c2db81fd02320f9c1c186f10cca044c49586590a6e0ee433582e301de16dc2ce841b004201dc2638561032e3c6208cc6f109620fba08bc227022a29040779229021616dc0fe830117ba19841408288822b089c0779229021616dc0fe82b300f204541808bdd0dee337208ac42100f30ef473e8079093101ee03d81468227042c91480ef0b6e07f4113821f1eaa0f84089827d1ab604543118300822b087c7aa9229022609f46ad813907c2089c077810b0b6e07f415e83bf028a01e40a98167060212141f7410b821601e408a410b8216045618c83be8217042c03e8498822706b43bc81aa82171edc30b803500ba0bd2083cdeb1d8e06aa080c0c30a5a039404d897a81cb317c442852c813f030c57485a3155e026c44281b315fe002458040358b76089c922811307de041c01a809f01ca1b7a04fd245006a1b7c11592450072042c07f822902260fbc0838d3b01de16dc04f82fd022a29ec15d8c390782259461d9481041a0804278409fa48a044c1f781070b7a0404115803902160b8c07f82291a76012407785b70b3a045c22e971709da199498f8c3b011e131404f80772486118a072c0e511d9042e077853e820f16341d740ef819604cc0ed40e5822a344a071c5e1073503862fe8188819f16dc1c4886b238d03360ff821b28fe072a064cfeb041a584204fc0250c31023e00c828300aa44ba046c1ff0572153202ac019241a0e7420d8641003e0e4c209805f2e6212f200cc0191dee483478140198032) (ReplayFast.packedGroup 6 0x4d8c40587a5052e240c0624065843601945c480e916b62dac98c91ed05c6028461d40e980ca2e2451f93cb018901965c480cb26c6202c3d2821b16d64c648f68839054201941718b8d01422b0a068c0e1148903261b39730818b086c5b5409585c602845264085806e006202fc2b50c2a1c0415a816b00be03c443792d927e607d435683830c425cbc24e821b05f2021455d88d9082e10642da864102c603140108093123611243f587e70fca1d643d78831031a0d342f74085856a1c04078886f02d61c0415a92d905f2086c02f80f127e607d435683830c425cbc24e88d9082e10642da864102c6034406283950042021422487eb0fce1c843d7834d257211a4a6e900280bf0ad402f408d812a08aa031cb8d05d62f9a01bc049011e0254356838300ba03d407d80371fde3564b08963b0f524874064915b04ba437467485f90146018c0389143073e42a47bc84630a86232404681cc81930e0c024808f0d5a025401b8fef1ab21ea490f80f501f610548a385f9014610648a190a92e8a454a01bc049011e0e0c2708095006e0d1c3d4921f00ba032407d80f5031617e420c841500c63f9422696c281930324024808f070613841a387ad102e00dc04a805d2aa60bd47f240c9806e025400f80c9073e19042cd8b8c8193025401b8ff10cde3fac024808f070613841a387af0fce007c2f48fed07323f8c97a84111fcd00de024808f01f603d41a2801f012a0e0c0138d590f5e1f9c2fc80a32cae58ec01b80c9073e19044c984470892107c074841d1402510c10040e9893a19942088489276e30f2064c0fb01ea01740c58049011e17e401380950146595c01b838300c635643d787e70f521f5490f921d082a10641418029019206c407481530d7209442a681ff2a9a427c852908f18ee4282074c6650bda03a481240c98192450423b96c281d303ec07a86ad0bf200a414184190146007c1c18621118a581c45984490b661e2c0c44095a6b60252057d54f0ec62d32056c3b30079013e31080a1009d028e02e8136809f028c3a4804e812b1c2407f81ef03c2065c90884bf00ba04ec14186410d5a03ec04a86bd0d9a071c19880a70146047c6458689171a301401481291a7e1784add93ff03b1025607d80f500ba062c0f781e1032e484426184bf02760a0c35682911376025436f85e1033202b401e91b125b203a2056c3dd000222340a64095815a02bc04a803c832f07c43358a93242239cc25f84c30d96401412786c30bda4e9a04cc355013106560ea8896821f07fc05340db85662e640758e570205013609c819502ee2bec374804d0bfa038405086870d22230c6b5847105c6036c29386330a164c64a8d950b15ba1abc2c18aad030e0bf41d183b3021e2b42026c04d160106560268b0105a25afc37c81670bfa028434388c31ad6036c1cf82c723422134053404d809a065c515404d832a4f2c0264195832a2b8c0cbc1950d2a2bea0cac3dd15ea04e42c0871d009a04e4967802880cb4f2c5134013802601920c7c0130d9d0626009822e830b004c0d2417d80260fc20bcc013184d0006009800082d3004c0d3401b8026006a0b0c01317910576009818482a3004c17341458026162209cc01315f904d600985a8812b004c04a4131802607b2095c0130d2504a600988c08247004c345411f80261a0a08ec013099d046e009866c8233004c511411780260c9a08ac01309e9042e009831e8213004c553410780261002080c013062d03be0098a4e81cf004c60a40a78026029a072c0130e05038e0098bbe81ab004c5a040cf8026318a065c013171502fe0098be4817b004c62240b980263192059cb4d0f5a205c3d987290f52487426f8e8109aa35d46be8d45017a507a052c0130625027e009889480ff07d40374079802605f2037c013035202840f881e5019601e44ac854b107a01bc099892708320cf4345807f01724c8203fc07f05ca384a03fd66f06bd01e6099801303521a8c01993ed086a032c0f280a103e2249c053841b082a4b8c4cf946b26fe4ecc5d78c3b074209e405482d280c3136c2ab81c4809f0bb45c6403d80260fca01bc4e1249a0d3a01ac2590341005676680168027005420d803701fe087c07780610b76035401e88eb009e00d401b822701860a5c01489cd00f20f9c1d083550026047c17891ed1711004e07785bb11d600842db85fb006e0a5c009859d2c4e0c6c0f187a3048e1f44269925513b24ee440a921f19de468a03cc037044e018406a8035002a140c2fe803b253500f606a8061006a00dc11380c300f216ec14b801303220f8409c92b5086e0e842a9819b166652342c38c1f07c600f415984bc809f03540308035044e16ec2db964f009e078cb7c83a10336005a027c5bb0b6e0354030964f032203bc01a8037044e030c14b8013043e357c0fe83a105c6154c599948d0166161c01e8c1e806b16ec2db85fb00f2004c077859d070600d4010920b0a0e013c78c8f25061e0f14085404f8716013c76a91a280c300dc11380d500f216ec14b801301de16dc2ce80c31576018401a8ae90052482c126850705e2385c56795df043e14f40f1809f071642da030c5a3006e089c06185bb052e0f7c1f38af515f64d8421587a300921f441d0821f06aa4ee45574015814a00541f780e30b7600dc0308f95059a089c03685bb082e)))) (q (q (ReplayFast.packedGroup 6 0x22c00685fb018e004c61581790966135436e815725a62d54a238bb480731bec01c875a80b71bec10d81ef2c72157c593807f0359015e3158ab080a3029c025c029009601440328afb000e015c34290ca80af2bfc2d1809d02b604e42c1838301362c0423c944700b65cfca92892d0ffe156c043802f00ae4a9c38b9587041102760ad81390b06027442e92a7104224ca04ec1390dd2160c1858505047a167c304809d0ffe4a9c2048365040e164c32481c305f253ec2254065855e0032028c04b000e22341578065146a01440fd8b0c80a323c457f8acd0c12002408e81390b0606a40288ad71212106466c4065911a0abc02588f1023a2bfc17f80070272160c18580650b2e167c0ad80a30c121bd409c81a925921ffc1b28647270e4b5a051c47108ea05d204ed2c9027101960b286f5111a0abc9418297000e04e40d48065027224940af88f115fe0bfc37a835b2e72194c32885e30c0200cc32c851b2ab20db41aa836927722c0a025c3dd0052017cb978aff1602012c96c800d05f2269a03ac1a908361162038d09d001101168538fcb036a410a009c9230036031c1c1838501b241ec89c81b520310036075816524f60b6c463800d274e0a4c35e82f90661003604681651cae02dc25680a303e601c435a40078ade004c59f802902ae029c003874905fe0be45a2805b1651001e003816b1665001e55780a70ade00a40ab8013167e2d0c0b281a9025a001c59d80ed001a011459c966b00ea0234335803712a2051203acaaf1686029c0b28013167e15bc0148157164a0a8c0038b3b263603b40d6804516720d9ca0e80c90c5a1b041f5807d119901162b780d5013a546c94f847506aa248459e40138ade00a40ab80d5014e2abc02f8b43008a2ccc1ee8b392d3a012493d8b2500120a6c00940458156029a008c0750066148429386ad241a03146b581e3008a0e5405680a700225a0486a81491099004690686ad0a4e00cc03a80c503c601140568011014d02b66b582ff0df60ffc49a84d10aae02b40a6404580be029c0228075002307d4008407582460e7c2908127025600cc6b5807482571d2409180a70d5a4bfc2284123806635ac3a480a701420e7c35691a1009a04ac09184611139034605380e302865132008c01101a200cc97f809081a3004410d920d073e07bc01080c3006635ac06285210a4e1ab41c18009017a4cf4971804d0e860a94332851f0c66183429b924f1be50046906839f0436030c0198d6b018a148429380d102620b8c0a085d107ba079c0bb86d90dde0c843cf87810f0e004418082490c3e0ecc0a6401182ee064490686ad006607bc0b1800905c608b406186210706093c125926d2d5616fc268801107820134a3a82a508e2007c13391ed089205bc0b087e309ae1acc3a58277125d050601e850101e221ba068c6ad02da034428086c88263028410d80c3018a1ab4004921108a207f409881d12452344cad3945307ba3d240a0846b08e2118444e93c715f504fe09f81010b9506962a489648343086c50f419ba136067c7de4199a8ea1524a69854e832f04f423241939be2042c120418d8526092a055c383015505ae0b583830075062607f83d882eb177c1ad416b870601e20a9c1d7225d0106020813e825b0aa400440e981d21682094ca61002d03a615485a50da61acc2be857f0326189a071d2d1014d037e96390ba81a3149c30f823b2779033e22880a6800b00141c040cb95560234b2940bda2c211a48eb40919eca0022044c29f096d01fe25f84c90a1e144c28b85b3012101b6459860280b7511c40092a508f20b0a029c2af00be5cbc14b803b07ba004c57f8b0100970abc0048ac9025a0abc0048ac90c1217a417b829715aa0be406f8af91012014a009c05b00da00249f9847100b6004c004804b2e5e2f0cb46808880274fcc02d81572e5e038c05c80bd0bd2086c06a83cb0746004a036d72f00120bdc05c800905ee01b43bf882117861e0c044406d978a5a3410d8b4a80b7017cb978c6700be033c02f86dd188e2f0404e858104362d0c910928a809717a40254009819600240368b6b00be2e3406886db0a46016c1ee93f3090200a40ab8b83170e160432480e916c20c1cb4e84310092182403f40e98012148c0368b6b00be2e3410d82f9163e4b6455d968d055e2d5a068c0092e5e2e3a03fd27b16ad01b6065807f171a016c004831507ba01b45c18bc7005101fe004972f171e00a4004805b01964e843d0882707ba1dfc5c1405b80760026291800900b6029a032c6e908e24f9a02dc009163e032c2c18b890dd24e440658b89100e016c9b140098436002202dc47100b6102c32a835a801301942388b89035203a403f847500b60b54004817516f901fe074806508e201fc00480d081d32e240af806516d601fc238840b01d20b8cb058b8d1712032c37481a91576306c155844f278903a65c4815f00ca2dac0658b8d00fe11c437481a90d464fb42f182ab144e11d455f9545278a59bc55e960a80ff016c032c0cb17124d8c40587a500fe086c5b59319120601947288ecc80cb2e24065821b16d64c64171936310161e94032807f12060a5c33d86130cfa0314346944c818b4bb40198a0480ff2e24065936310161e940d4807f018a086c5b5931912060b8c0508e512cde07449b481fd011a4b8a062cb890196) (q (ReplayFast.packedGroup 6 0x53a202ac055241a535c5758031071e44e2036c641001609d44cf8aff0d7e1b1ca8f92e3025e4c4c23583f6809b49ec50f403f801202040198071007e002c0bf804d00f2041c036820f014a143c48094fb0082049c244896504c101b6040804d00f2041c6f8800900e200fc0bf806d01fa093c13f85f519d21e340234079810201c401f874900f2023c040803f00e205fc004803300160044062814f049e2404971872280f300fc04081a9001205fc03680d3010d01b6005817f070e0994049404d80120204019803f009a05ac03680a500f101b6040804d006600fc6f8817f00da034c09986b4809b0204038803f0e92013403f808f8ad63a8c38886371b6501fe01f8081006602843a48ecd0016051c0bf81a902c6023c1c1807e811f064c040404d8e920024019800b02fe013406292e3029e513448040818012023c038803f0016086c0618081255a4b74050801705e20bcc1d0827915010206047807101020024102803f001605fcb13862f0baa4194043c13303f90206038821b011e00fc04082b701420052040c03f00e2086c0bf808f040a17ec13e816b010e175483281fd00de3b340404087807e00240bf82050bf6021a047c071007e002c0bf821b018600240d4808d23e64dfc0e8954503fa106403792e309220b7c9768f5912ca065a046c0090186002c0bf86411eb202348208e12811b0d7c971966f26d23b32043c087010101c6038800b014e023404f810724f6093a046c071014e10e40048205007e05fc2fd816b0102080c043408b811606dc83a408b80163c62043c265001618bcb088f1d12ae41e2040c00b02fe051cb13807fac2201fa038c03f014e01c43a48107001a093a038c17f00160f6443d804a80db0024036802702fe06a40b1807100163e0c3ab808104be099400c90692402255a040c7b10e3e051caa5838b20e239d4892407f92ae41aa03cd61100db2584433916880cb1e3424c405f820e0044085403f801600fc1588573064a029c02f824f24da572c15b84cb25d2126495880b5042e0eac29886f907420fba02fc03f052e0024171822d064a030c02d879f0f0209ac2f180a704fa174413f82b101fa1e3414a972f0d1d00fe01f804985f2086c006824a807f0024061803f23e6093c26584c300ba0124008891480930e0c0d4817f02c6002c32089bb1eb258e402f403f814e030c0f181f5001206a4171822d02fe00fc019816300920e0c00881071eb20944ab7805b05fa1e7c3c0826b008a084c10a807903cd01160058019048a05fc02f804511d23b44059903c80bf002c00c961112ae416a024c03f0066029c061800b03c607d400482e3021637c412880f10c26524410e82b902ee18fc33e86d906421e8441383c70316020402482a501ae4a6a024c1a902fe058c0ff800b048a04e47c185a50e9e15f490e81cb033e066c13190bc807f029c00581e30352017c23d8415247200fc1d080650346079c0c2823700920392032d15f109a1b349d3403f80be105491c85d52ade4dfc165841908d6002c23d85e3001206a40bf85fb014e07fc06181f5048a078c171822d007e09e40bc8c2b0dd6019410982150d320554190879f0f0209ac152919905a213e2032c00b02fe58e47c19611145a2bb43a78ccd0bed017e053800b03c606a40bf864109fe01941d0806d042608540d181e70516017c16482fd00f31a6425780e480db457c0ca864c80cb002c00480c30c823d6400f80a700ca08540f3828b00da0bf424880e480db49c41808a6508390196005817f2c72560c2488aea80bf49c44fe8301083a4bc453240498c8201b420a923924dd0116005817f1c064ae48c1403982a6002e07f800b0092021400480450072002c022801b8036013201cc0511eb2086c061400b81fe0114005803880bb00ec03c400b8506395c07d80ff1186508497680db0c8247cc02f805d00163b34068835d0719017e02f807880bb1d0c18080578286038a01cc045009205acb08808f053a00e48cc40458506011401d81a9008a34ec02e80a701fe015c0bf8151095a118470785d107dd011602e80a701fe030c022805700920e0c04286ad054a0a0cb1d81ff02fe0194063405d81fe017469d800902ca170c256800b07b2050c06e95cb050601fc0da808a80ff0124047801f21b644e412e836122b210548a2405d82fe015c022800901fe012404281b504be01fc12a805d035203d4043808b031a04dc1cf82b9018e42247ae87072085022e12a829f0066414a043c32b070606a404b81e3010e0fec334909521ea3dac88881ff015d021e10d83f480ff0a0c00b4065841e46d406f8f8e808b0024022806500920434906834502fe0c940478263083609c2022c0651ece48341a280570092030c1ce8e57014e078c0ff804501fe023a022c17f052e0a944a680cb258e0112032c065073a0622032c4731ece015c0bf80a703fa07440b5839d0151015e2dc80570092021407c866a80b70c6ca83815c80af0a0c0fa801704be002201cc21b0019009610d80068037086c025401380b6004c1ce86fb0026190c3028383011a07d4171821b0072015c0f1804500d206a4231853d000e01242fd80c7004a12cc26a8b4d13b2493c0ab809b01821ea42c186dd0e5648742504013811a07d4171821b0072015c0f1804500d2001c194804911e2017c0d486fb0036) (ReplayFast.packedGroup 6 0x4da4438822d04d203bc53180b52cdd006600580a701860054004829705c6078c02d879f0f0209bc13385e3045a007407b8018803b0384acb8f950226086200cc1e3014e0adc438931f00c9005600a847100321edc14b9211035e086c06191ed268a07bc1e4813b0822434c11b8128803300540998019064a105c07983a08033005409980cf0032029c109818f056e03f44d78285034629940584015802a1edc1d092b5043600543db83a1175e0acc06180150f6e0e849a2848b175e07bc004829726b6484407e84970d46130c0a581050bc2297c7c2807d026a00a400e8120802b04cc00a80cf0012015493d8baf0742106c0058984802b005400cc1690bb50056005829705c60c94061805b0f3e1e043af87a3014e084c182818f0706002496e82b701d60a1424c826d020a178c1608019007e05dc00f80151e9e403402c94d1017600b200fc00b032206f200cc0a70346084c01f818b00fa046a00acebb001706a40048031002a002c0bf8019241a00cc0fc8f65011202f40fa81e3004e020419b80a9008a2d3429e87a9249e487433280cd009900660048031002a05fc01a803903ea024400c801f08361df404e4039806200540bf80390122106c0554039806a078c01c841b02d60024018961115d2006c02881ff0436021c0614039806201e40044035801200c400a803503ea006403f8016806b00c40048079083602ac0f18031001605fc1e1800900f2106c01c963902d601340ff821b01860a948ab809b214d00c60048031002a002c0bf803b026607f402481c9006a01ec0db85ab041e033c93d93028093005c01a825902fe04cc0fe8183002a002c0b5804904361d2415780a28093005c12c817f0306005400580a708a2029201dc049064a029c0f18015001603f407b806100da01c4b97803b1352149c29083950c9e04440a186c080db18e431883250426063c2988b650c2205f2030c0f701fa0c9405381e3002a0adc09f84bf00c25cbc180806503461a34344406586024f3c68e811280c30c9415b80a700e2084c0c78041050a02b2024c06100920c9405381ff0186078c0fa82e300620a5c0b5805b0f3e1e1c032816b064a029c0ff81f50302060c15b808b0426063c14281a309321a3419d4061809200c419280a703fe030c0f181f505c60a5c0b5805b0f3e1e1c0308065802a4d740c08183052e002c0458191175e0e844858c2128c62eca030c325056e0a5c06182e300b61e8441387a30e7e1e7c41f804902d600c40478335011a05fc27f80a703fe078c0fa8181030600540b7802901160564109818503461264082812508e2107434685e1007e59941808df9030e039c0ce80e90231012619280a70186078c1718297002a05a402d82b70f461cfc024817700c1012620b803fae5e0c049898049007e068c34640618052017407b80fd0826106c19282e3082e0d44032878d020a4f3c092818f030a068c036818b0d0225dc1db806080e3174401e4031801201c40e4920d02fe002c00a80311b4e01ec3be918a806301c40e4803502720a5c19280c30dd6541c3d08827006216942bd853100ba177405b403180e248340b58df12c2200c2038c0090266030403b80710436012c02e407182fe07f400580c3014e0744038848d028d01de00580c102d603f400a8325014e2ba41d0807726ba2ebc2e8803d012e1064b0340778182002c0b5832515d20e841aa80c305c604e414b82b700ee0f7457a83ed0b4501de09a807681830024209841b006a01740288297043633cc09c816900ba014410d80c300ee0f7457a95110b45026e3b283d0809b013405340458306002c0bf809304ba098c02240879eb2026c7b795a3258a021a05bc6370601022e005817f048e022cb2788bd11d502d637182aa81631a3418040afa79e02c411f40ad822e2d92018c383002a002c0bf81c902c628a4a6b8031072a54e2055c01502fe002c0048019013a007c3be8e1300ff06ec03f40a9802a0a7c855825d211d013600592e302ca0132051c0a3014b3bbc00a895720a5028e05389bd204a06b204fc1ff1f15027604e825918f5027600a90e104be434204dc0152262095487b409782fe002c00a808d15ce1df4047c01521ea09748db408d802a247200cc00b028e097c00c4087a136553c8984081802a002c0bf81f92c2202f203fc25921b501e600a829f2035007e00a801f04be095487240718012005400b825921ea1df48844049ae5e22dc9894035802a099401a403f8d7a1afc0ee840e802b00fc20d8049007e0054038821b03ea4b64004817f00ea105c00681a504c101c60998014809300fc20d803f002a483405381f50266023200ac03f0836005401f920d02fe012403892d90352104c3208075082e189410d81fd03322592038c049002a002401f920d00ea105c9f982af002e069413291e880ab0cbc13e8439042a47da024c015064a012200ac03f0836002401f920d001605fc02a820500e2029c2288075002a18bc00b4015a41a0052038c055040a00fc05381e300e20a0413f827d082e1e344cf951f01fa0a52038c03f02d20ada036c30128ea259202ac03f241a015404680a680ab002401f920d045a002c0bf82e303ee139c20b84130c8205ac05380c303c607fc7ac801f00da434c0f386d9063a1e7c3c0826b10a2040c0b38055078604f48ab90a71622))) (q (ReplayFast.packedGroup 5 0x78c9e080fd027e03dc25f800500c60182002c10f0082001c01a80b080031ab4002801500021d24009801a802b006400a8005006e0024012800d00960aa414d8bc08033005400c800502ca4b8c012804b2c7207c43db81e10086196c1d04019802a00140b292e324f6068200ac6ad0001001600a86ad000a19049ad80150d5a006200ac6ad0029012e0ff804a801b07fc00640078d12001a039c5f5000d01c6230800680df07fc1ba406d80e6001a032c1ff106d018e3c6800680c34f3c00340598422001a005c00b1fc1015e0058f3e80ab002c7ef405180163fba027c00b1f79013600582668093002c7d2404580163ea201fc00b1f5500f60058ff08077002c7a8403983a2001a01ac1a3000d00c60058ff6805b002c7e7402780164002011c00b1ff1007e0058ffe803b002c01140159a7e001401b92e3002a0e8400e81e103e2484425f888b0cb600f200ac00b000a00543db8fdf00ea106c1298578803b002c0028fec802b07bc00a80198012002c00280c300360a947f640178016030c0538f5903fe3fbc7de8f3f1fc2553c3b1849e802b0024005800501863d647f6400580ba000607f80050002002410d800726b60abc15a8051002a005c66c802905d6018c05f84eb2d1a2e9200bc02905ee2f0c63380b92d1a13a200ac325002d00060008419000a0abc197832500020054004821b00a2307412791f7082e134413983a0800b0054053800503c24d6c00c9597133d0016053801500120a5c00c80050142005c0998460800b002c05380c305c6174402d879f0f02099c137822d0bc6565c7ca884d028600143a14019814e030c000801500120a5c15b80f70032005c20c829700120054053801f2e5e000406182b701ee0064238833d23da298432b80d08033002c17181e30ba2016c3cf878104ce08b40328005ae5e00f2000c001064a0cb4197801903e21edc1d0935b2422086c0f086a3097e13042618273083a0abc15a824f06d6125400286631f0a0dbc09d400594960b5c32d8004803300049f9832d064a0abc07b821b00a2006496b82fb0ca60dd403781448033002c00a973b2c9e0e0c0048019083647cc2fd900d272a1eb440b922b1a8a4084123871b0aa90066b3081a51839000600c8015001203dc01387b700024d6c0f083a1003a565c08f401d8016029c0618297056e0074057805b045a25ca013c019014e030c00a8009002e0bcc178801d009e03840b496bf0d2e04242e48461074202545488083013100760538297003e5cbc35193ed086a178c438801d00ae4dfa00fc0c305e60bc408485c912de1a5ca888a90803b002c14b80c302ee04543cf878127da) (q (ReplayFast.packedGroup 4 0x78c0fa825106860a9c05e8001241a0084004800500061ab41c180650096024c76880070372095c0598048800b00141cf8000800b000497f8009000a000c00080330122004490686ad0706030c7ab805f021e014402a800b04a20bcc6cb8039249e14f402740078042058c1c1808500a2002c01e8057009e127c022833502e61c1c05980690f6600bc007400583de002400080030022483435683831eae014401981e303ea2b9400b400380020e7c001842700024bfc00480010006040419281c90d5a04cc0fe80d300f6000490686ad039204cc0018325004a07f4069809f1b4e0cb41c180f702f600a40378cd917ba00140158053072a00ec7ad8946800b12244b288b4800700041cf81330026002400081c9000a001c25a86210186043c97f8297241a1ab41c181fd004201c40698059028e007c013801d007e016c7a0802d0046123c298954b02e200bc3d185c50062191c3d487991b620a34033866f000601ac22b40138002001497f86ad0266033a003c001021e001407e82b725fe03dc03980070316018c0234007821e00d40c54005800a07d4000863105c60a5c00480c300b61e7c3c0804d045a149c97f800708be043c07e84112c0e01b2003c5270a4218c428f80b70a610016171829700120004061805b0f3e1e04026822d021e) (ReplayFast.packedGroup 1 0xba00041cf800100660024001800125fe017c0028025000e003434f4007800a0094004800300024bfc02f920d05f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35800 : (runProg 6 (evenMask 217) (s35800,get4 s35800 0) p35800).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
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
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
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
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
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
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h52 h74 h76 h84 h86 h88 h102 h104 h106 h108
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u106 (R u76 (R u74 Z489 74) 76) 106)
  have u78 := (R u106 (R u76 (R u74 Z498 74) 76) 106)
  have u66 := (R u106 (R u76 (R u74 Z500 74) 76) 106)
  have u90 := (R u106 (R u76 (R u74 Z501 74) 76) 106)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35800 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3759,Z7247,(R u1 Z3 1)⟩,⟨Z1141,Z4844,Z1141,Z1141⟩,⟨(R Z2107 u42 42),(R (R Z5721 u38 38) u102 102),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z3008 106),Z6535,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z244,(R (R Z4013 u38 38) u102 102),(R Z7388 u108 108),Z244⟩,⟨Z1371,(R Z5156 u78 78),Z1371,Z1371⟩,⟨(R u106 Z2375 106),Z5872,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3209,(R Z6692 u52 52),Z3209,Z3209⟩⟩,⟨⟨(R u76 Z608 76),(R Z4378 u90 90),Z7604,(R u76 Z608 76)⟩,⟨(R (R Z1549 u78 78) u90 90),(R (R (R Z5284 u38 38) u84 84) u102 102),(R (R Z1549 u78 78) u90 90),(R (R Z1549 u78 78) u90 90)⟩,⟨Z2594,(R Z6091 u52 52),Z2594,Z2594⟩,⟨(R u127 Z3300 127),Z6825,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z878,(R (R Z4599 u38 38) u102 102),(R Z7720 u52 52),Z878⟩,⟨Z1817,(R Z5550 u90 90),Z1817,Z1817⟩,⟨(R u63 Z2814 63),Z6292,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3566,(R Z6989 u52 52),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3826,(R Z7269 u52 52),(R u1 Z39 1)⟩,⟨(R u88 Z1216 88),Z4894,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2191,(R (R Z5755 u38 38) u102 102),Z2191,Z2191⟩,⟨Z3071,Z6563,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z317 15),(R Z4140 u78 78),Z7428,(R u15 Z317 15)⟩,⟨Z1401,(R Z5185 u78 78),Z1401,Z1401⟩,⟨Z2467,Z5988,Z2467,Z2467⟩,⟨Z3227,Z6720,Z3227,Z3227⟩⟩,⟨⟨(R Z692 u10 10),(R (R Z4434 u38 38) u102 102),(R Z7640 u52 52),(R Z692 u10 10)⟩,⟨(R Z1630 u24 24),(R Z5427 u90 90),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2681,Z6191,Z2681,Z2681⟩,⟨Z3359,Z6854,Z3359,Z3359⟩⟩,⟨⟨Z940,Z4642,Z7742,Z940⟩,⟨(R Z1868 u108 108),(R Z5583 u90 90),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R (R Z2882 u24 24) u40 40) u52 52),Z6402,(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R (R Z2882 u24 24) u40 40) u52 52)⟩,⟨Z3617,(R Z7031 u52 52),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,Z7297,(R u65 Z128 65)⟩,⟨Z1257,(R (R Z5103 u78 78) u90 90),Z1257,Z1257⟩,⟨Z2259,(R (R Z5791 u38 38) u102 102),Z2259,Z2259⟩,⟨(R Z3121 u108 108),Z6607,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4186 u78 78),Z7460,(R (R Z378 u24 24) u40 40)⟩,⟨Z1465,(R (R Z5231 u84 84) u90 90),Z1465,Z1465⟩,⟨(R u113 Z2526 113),Z6023,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3251 127),Z6764,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4480 u38 38) u102 102),(R Z7664 u52 52),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5478 u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2717 49),Z6218,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3458,Z6906,Z3458,Z3458⟩⟩,⟨⟨(R (R Z996 u24 24) u52 52),Z4714,(R Z7789 u108 108),(R (R Z996 u24 24) u52 52)⟩,⟨(R Z1922 u102 102),(R (R Z5623 u38 38) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2917 49),Z6451,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3663,Z7192,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z3883,(R Z7338 u108 108),(R (R Z190 u66 66) u84 84)⟩,⟨Z1301,(R Z5134 u78 78),Z1301,Z1301⟩,⟨Z2339,(R (R Z5813 u38 38) u102 102),Z2339,Z2339⟩,⟨(R u127 Z3166 127),(R Z6663 u52 52),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z512,(R Z4242 u84 84),Z7578,Z512⟩,⟨Z1499,(R Z5263 u84 84),Z1499,Z1499⟩,⟨(R u49 Z2547 49),Z6059,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3268 63),Z6806,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4546,(R Z7692 u108 108),(R u15 Z768 15)⟩,⟨Z1788,(R (R (R Z5523 u38 38) u90 90) u102 102),Z1788,Z1788⟩,⟨(R Z2775 u22 22),Z6250,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3512,Z6935,Z3512,Z3512⟩⟩,⟨⟨(R u88 (R u86 Z1103 86) 88),(R Z4771 u84 84),(R Z7845 u108 108),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R u104 Z2063 104),(R (R Z5674 u38 38) u102 102),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z2961,Z6491,Z2961,Z2961⟩,⟨Z3719,Z7228,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3763,(R Z7252 u108 108),(R u1 Z8 1)⟩,⟨(R Z1153 u24 24),Z4857,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2115 106),Z5728,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3025 63),Z6545,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z269 u38 38),Z4028,(R Z7395 u52 52),(R Z269 u38 38)⟩,⟨Z1381,(R (R (R Z5161 u38 38) u78 78) u102 102),Z1381,Z1381⟩,⟨(R (R Z2398 u78 78) u102 102),(R Z5942 u52 52),(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨Z3214,(R Z6702 u52 52),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z621 15),(R Z4398 u90 90),(R (R Z7624 u52 52) u108 108),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5299 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2621 113),Z6099,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3319,Z6829,Z3319,Z3319⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z4608 u38 38) u102 102),(R Z7725 u108 108),(R Z887 u22 22)⟩,⟨Z1827,(R (R (R Z5555 u38 38) u90 90) u102 102),Z1827,Z1827⟩,⟨(R u127 Z2834 127),Z6311,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3577,Z6995,Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z88,Z3830,(R Z7283 u108 108),Z88⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5061 u78 78) u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2198,(R (R Z5759 u38 38) u102 102),Z2198,Z2198⟩,⟨Z3094,Z6571,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4153 u38 38) u78 78) u102 102),Z7432,(R u79 Z331 79)⟩,⟨Z1409,(R Z5192 u78 78),Z1409,Z1409⟩,⟨(R Z2479 u40 40),Z5994,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3234 63),Z6730,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4450,Z7646,(R u15 Z728 15)⟩,⟨(R u88 Z1646 88),(R (R Z5445 u38 38) u102 102),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2690,Z6196,Z2690,Z2690⟩,⟨Z3380,(R Z6874 u108 108),Z3380,Z3380⟩⟩,⟨⟨Z963,Z4680,(R Z7759 u108 108),Z963⟩,⟨(R Z1892 u38 38),(R (R Z5599 u38 38) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2886,Z6410,Z2886,Z2886⟩,⟨Z3632,Z7176,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z141,Z3866,Z7321,Z141⟩,⟨Z1274,(R (R Z5109 u78 78) u90 90),Z1274,Z1274⟩,⟨(R (R Z2268 u12 12) u42 42),(R (R Z5795 u38 38) u102 102),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨(R u63 Z3127 63),Z6615,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4200 u84 84) u90 90),(R (R Z7480 u52 52) u108 108),(R u88 Z391 88)⟩,⟨Z1479,(R (R (R Z5238 u38 38) u84 84) u102 102),Z1479,Z1479⟩,⟨(R u113 Z2530 113),Z6034,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3255 127),Z6769,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4504,(R Z7678 u108 108),(R u79 Z751 79)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5486,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u113 Z2732 113),(R Z6223 u52 52),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3464,Z6911,Z3464,Z3464⟩⟩,⟨⟨(R Z1044 u22 22),Z4722,(R Z7795 u52 52),(R Z1044 u22 22)⟩,⟨Z1990,Z5647,Z1990,Z1990⟩,⟨(R u49 Z2929 49),Z6456,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3670,(R Z7197 u108 108),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z3918 u90 90),Z7342,(R u1 Z200 1)⟩,⟨Z1310,(R Z5138 u78 78),Z1310,Z1310⟩,⟨Z2343,Z5826,Z2343,Z2343⟩,⟨Z3184,Z6672,Z3184,Z3184⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4252 u84 84),(R Z7585 u52 52),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1504,(R (R (R Z5268 u38 38) u84 84) u102 102),Z1504,Z1504⟩,⟨(R u49 Z2551 49),Z6068,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3272 63),Z6812,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z793 79),Z4566,Z7696,(R u79 Z793 79)⟩,⟨Z1797,(R Z5532 u90 90),Z1797,Z1797⟩,⟨(R (R Z2779 u22 22) u38 38),Z6256,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3524,(R Z6966 u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u86 Z1107 86),(R Z4779 u84 84),(R Z7850 u52 52),(R u86 Z1107 86)⟩,⟨(R u104 Z2074 104),Z5701,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2978,Z6496,Z2978,Z2978⟩,⟨Z3730,(R Z7233 u108 108),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3773,Z7256,(R u65 Z24 65)⟩,⟨(R u88 Z1159 88),(R (R Z4870 u38 38) u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 (R u74 Z2169 74) 106),Z5743,(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R u127 Z3050 127),(R Z6551 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4036,Z7412,(R (R Z273 u22 22) u38 38)⟩,⟨Z1390,(R Z5171 u78 78),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5963,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3219,(R Z6707 u52 52),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z658 79),(R Z4408 u90 90),(R Z7630 u52 52),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5307 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2632 113),Z6172,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3325,(R Z6836 u52 52),Z3325,Z3325⟩⟩,⟨⟨Z917,(R (R Z4614 u38 38) u102 102),Z7729,Z917⟩,⟨Z1847,(R Z5562 u90 90),Z1847,Z1847⟩,⟨(R u127 Z2846 127),(R Z6330 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3589,Z6999,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3843,(R Z7287 u52 52),(R u1 Z92 1)⟩,⟨Z1238,(R (R Z5067 u78 78) u84 84),Z1238,Z1238⟩,⟨(R Z2236 u108 108),Z5779,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3106,Z6587,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z343 79),(R Z4168 u78 78),(R Z7441 u52 52),(R u79 Z343 79)⟩,⟨Z1427,(R Z5218 u84 84),Z1427,Z1427⟩,⟨(R Z2503 u108 108),Z6008,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3240 63),Z6753,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4456,Z7650,(R u15 Z735 15)⟩,⟨Z1655,Z5460,Z1655,Z1655⟩,⟨(R Z2697 u84 84),Z6202,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3397,(R Z6878 u52 52),Z3397,Z3397⟩⟩,⟨⟨(R Z967 u84 84),Z4690,(R Z7763 u52 52),(R Z967 u84 84)⟩,⟨Z1897,Z5607,Z1897,Z1897⟩,⟨(R u104 Z2897 104),Z6428,(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3639,Z7182,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3875,Z7328,(R Z162 u12 12)⟩,⟨(R (R Z1286 u73 73) u90 90),(R (R Z5114 u78 78) u90 90),(R (R Z1286 u73 73) u90 90),(R (R Z1286 u73 73) u90 90)⟩,⟨Z2312,(R (R Z5805 u38 38) u102 102),Z2312,Z2312⟩,⟨(R u127 Z3151 127),(R Z6620 u52 52),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R (R Z4217 u38 38) u84 84) u102 102),Z7568,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1490,(R Z5247 u84 84),Z1490,Z1490⟩,⟨(R u113 Z2534 113),Z6040,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3259 127),Z6777,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4518 u38 38) u102 102),(R Z7682 u52 52),(R u79 Z755 79)⟩,⟨(R u106 Z1752 106),Z5504,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2743 113),Z6230,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3489,Z6915,Z3489,Z3489⟩⟩,⟨⟨(R u86 Z1051 86),(R (R Z4751 u78 78) u84 84),(R Z7811 u108 108),(R u86 Z1051 86)⟩,⟨(R u104 Z2006 104),Z5659,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2943 113),(R Z6476 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3686,Z7217,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3982 u84 84),Z7352,(R u65 Z225 65)⟩,⟨Z1341,(R Z5145 u78 78),Z1341,Z1341⟩,⟨Z2348,Z5857,Z2348,Z2348⟩,⟨Z3195,(R (R Z6679 u52 52) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z556 79),Z4340,(R Z7592 u108 108),(R u79 Z556 79)⟩,⟨Z1512,(R Z5275 u84 84),Z1512,Z1512⟩,⟨(R u113 Z2571 113),Z6079,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3292 127),Z6816,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4582,(R Z7702 u52 52),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1808,(R Z5538 u90 90),Z1808,Z1808⟩,⟨Z2790,Z6278,Z2790,Z2790⟩,⟨Z3540,Z6973,Z3540,Z3540⟩⟩,⟨⟨(R u88 (R u86 Z1114 86) 88),Z4808,(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z5711,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R Z2990 u42 42),(R Z6514 u108 108),(R Z2990 u42 42),(R Z2990 u42 42)⟩,⟨Z3739,Z7237,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3814,(R Z7262 u52 52),(R u65 Z30 65)⟩,⟨Z1181,(R (R Z4874 u38 38) u102 102),Z1181,Z1181⟩,⟨(R u106 (R u74 Z2181 74) 106),Z5749,(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨(R u127 Z3061 127),(R Z6558 u52 52),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4132 u78 78),Z7423,(R u15 Z305 15)⟩,⟨Z1395,(R Z5181 u78 78),Z1395,Z1395⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5978,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3223,Z6714,Z3223,Z3223⟩⟩,⟨⟨Z679,Z4422,Z7634,Z679⟩,⟨Z1619,(R Z5312 u84 84),Z1619,Z1619⟩,⟨(R u113 Z2636 113),Z6186,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3352,(R Z6845 u52 52),Z3352,Z3352⟩⟩,⟨⟨Z925,(R (R Z4619 u38 38) u102 102),Z7735,Z925⟩,⟨Z1854,(R Z5575 u90 90),Z1854,Z1854⟩,⟨(R u127 Z2852 127),(R Z6338 u52 52),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3613,Z7026,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,Z7292,(R u65 Z117 65)⟩,⟨Z1247,(R (R Z5072 u78 78) u84 84),Z1247,Z1247⟩,⟨Z2241,Z5785,Z2241,Z2241⟩,⟨Z3115,(R Z6592 u52 52),Z3115,Z3115⟩⟩,⟨⟨Z353,(R Z4176 u78 78),(R Z7448 u108 108),Z353⟩,⟨Z1447,(R (R Z5225 u84 84) u90 90),Z1447,Z1447⟩,⟨(R u49 Z2518 49),Z6016,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3247 63),Z6760,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4466,(R Z7657 u52 52),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5473 u38 38) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2701 49),Z6212,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3452,Z6883,Z3452,Z3452⟩⟩,⟨⟨Z978,Z4704,Z7768,Z978⟩,⟨Z1917,(R (R Z5617 u38 38) u102 102),Z1917,Z1917⟩,⟨(R u88 Z2903 88),(R Z6438 u52 52),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3647,Z7186,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3879,Z7332,(R Z167 u12 12)⟩,⟨Z1293,(R Z5127 u78 78),Z1293,Z1293⟩,⟨Z2326,(R (R Z5809 u38 38) u102 102),Z2326,Z2326⟩,⟨(R u127 Z3162 127),(R Z6655 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4230 u84 84),Z7574,(R u1 Z423 1)⟩,⟨Z1494,(R Z5258 u84 84),Z1494,Z1494⟩,⟨(R u113 Z2538 113),Z6054,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3264,Z6782,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z761 15),Z4530,(R Z7686 u52 52),(R u15 Z761 15)⟩,⟨Z1782,(R Z5517 u90 90),Z1782,Z1782⟩,⟨Z2753,Z6242,Z2753,Z2753⟩,⟨Z3496,Z6921,Z3496,Z3496⟩⟩,⟨⟨(R u86 Z1058 86),(R Z4763 u78 78),(R Z7840 u52 52),(R u86 Z1058 86)⟩,⟨(R u104 Z2013 104),Z5668,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u113 Z2953 113),(R Z6484 u52 52),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3701,Z7223,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4000,Z7361,(R u65 Z233 65)⟩,⟨Z1364,(R Z5151 u78 78),Z1364,Z1364⟩,⟨Z2364,Z5867,Z2364,Z2364⟩,⟨Z3200,(R Z6686 u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u76 Z599 76),(R Z4370 u90 90),Z7596,(R u76 Z599 76)⟩,⟨(R u86 Z1528 86),(R (R (R Z5280 u38 38) u84 84) u102 102),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2575 113),Z6086,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3296 127),Z6820,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4591 u38 38) u102 102),(R Z7707 u108 108),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1812,(R Z5543 u90 90),Z1812,Z1812⟩,⟨(R Z2800 u102 102),Z6286,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3557,Z6980,Z3557,Z3557⟩⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),(R Z4825 u90 90),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2083,Z5716,Z2083,Z2083⟩,⟨(R u106 Z2997 106),(R Z6524 u52 52),(R u106 Z2997 106),(R u106 Z2997 106)⟩,⟨Z3747,(R Z7243 u108 108),Z3747,Z3747⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3760,Z7248,(R u1 Z4 1)⟩,⟨Z1142,(R (R Z4850 u38 38) u102 102),Z1142,Z1142⟩,⟨(R Z2108 u42 42),(R (R Z5722 u38 38) u102 102),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z3013 u90 90),Z6536,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z247,(R (R Z4014 u38 38) u102 102),(R (R Z7389 u52 52) u108 108),Z247⟩,⟨Z1375,(R (R (R Z5157 u38 38) u78 78) u102 102),Z1375,Z1375⟩,⟨Z2377,Z5886,Z2377,Z2377⟩,⟨Z3210,Z6695,Z3210,Z3210⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R Z4384 u90 90),Z7611,(R (R u76 Z616 76) u108 108)⟩,⟨Z1553,(R Z5286 u84 84),Z1553,Z1553⟩,⟨(R u49 Z2606 49),(R Z6092 u52 52),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3316,(R Z6826 u52 52),Z3316,Z3316⟩⟩,⟨⟨Z879,(R (R Z4600 u38 38) u102 102),Z7722,Z879⟩,⟨Z1818,(R (R (R Z5551 u38 38) u90 90) u102 102),Z1818,Z1818⟩,⟨(R u63 Z2815 63),Z6304,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3572,Z6991,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3827,Z7270,(R u1 Z41 1)⟩,⟨(R u88 Z1217 88),Z4895,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2192,(R (R Z5756 u38 38) u102 102),Z2192,Z2192⟩,⟨Z3083,Z6566,Z3083,Z3083⟩⟩,⟨⟨(R u15 Z318 15),(R Z4142 u78 78),(R Z7429 u108 108),(R u15 Z318 15)⟩,⟨Z1403,(R Z5188 u78 78),Z1403,Z1403⟩,⟨(R Z2476 u40 40),Z5990,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3228,Z6721,Z3228,Z3228⟩⟩,⟨⟨(R Z693 u10 10),(R (R Z4436 u38 38) u102 102),Z7641,(R Z693 u10 10)⟩,⟨(R Z1631 u24 24),Z5431,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2684,Z6192,Z2684,Z2684⟩,⟨Z3372,Z6855,Z3372,Z3372⟩⟩,⟨⟨Z960,Z4674,(R Z7745 u52 52),Z960⟩,⟨Z1871,Z5587,Z1871,Z1871⟩,⟨(R (R Z2883 u24 24) u40 40),Z6404,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3618,(R Z7035 u52 52),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3862,(R Z7304 u52 52),(R u65 Z129 65)⟩,⟨Z1259,(R (R Z5104 u78 78) u90 90),Z1259,Z1259⟩,⟨(R (R Z2264 u12 12) u42 42),(R (R Z5792 u38 38) u102 102),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R Z3122 u108 108),(R Z6610 u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4188 u78 78),(R Z7465 u52 52),(R (R Z379 u24 24) u40 40)⟩,⟨Z1470,(R (R Z5234 u84 84) u90 90),Z1470,Z1470⟩,⟨(R u113 Z2527 113),Z6026,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3252 127),Z6766,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4492,Z7665,(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5479 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2719 49),Z6219,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3460,Z6907,Z3460,Z3460⟩⟩,⟨⟨Z1023,Z4716,(R Z7790 u108 108),Z1023⟩,⟨Z1923,(R (R Z5624 u38 38) u102 102),Z1923,Z1923⟩,⟨(R u49 Z2920 49),Z6452,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3665,Z7193,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z194,Z3884,Z7339,Z194⟩,⟨Z1303,(R Z5135 u78 78),Z1303,Z1303⟩,⟨Z2340,(R (R Z5814 u38 38) u102 102),Z2340,Z2340⟩,⟨Z3175,(R Z6664 u52 52),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z524 15),(R Z4244 u84 84),Z7580,(R u15 Z524 15)⟩,⟨Z1500,(R Z5264 u84 84),Z1500,Z1500⟩,⟨(R u49 Z2548 49),Z6062,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3269 63),Z6807,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4550,Z7693,(R u79 (R u76 Z789 76) 79)⟩,⟨Z1789,(R Z5526 u90 90),Z1789,Z1789⟩,⟨(R (R Z2776 u22 22) u38 38),Z6252,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3517,Z6959,Z3517,Z3517⟩⟩,⟨⟨(R u88 (R u86 Z1104 86) 88),(R Z4772 u84 84),(R (R Z7846 u52 52) u108 108),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u104 Z2064 104),(R (R Z5676 u38 38) u102 102),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2965,Z6492,Z2965,Z2965⟩,⟨Z3725,Z7229,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3764,Z7253,(R u1 Z12 1)⟩,⟨(R Z1154 u24 24),(R (R Z4859 u38 38) u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2135 u73 73),Z5730,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R u63 Z3037 63),Z6546,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4030,(R Z7396 u52 52),(R (R Z270 u22 22) u38 38)⟩,⟨Z1382,(R (R (R Z5162 u38 38) u78 78) u102 102),Z1382,Z1382⟩,⟨Z2401,Z5954,Z2401,Z2401⟩,⟨Z3215,(R Z6703 u52 52),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z622 15),(R Z4400 u90 90),(R Z7626 u108 108),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5301 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2622 113),Z6100,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3320,Z6830,Z3320,Z3320⟩⟩,⟨⟨Z888,(R (R Z4610 u38 38) u102 102),(R Z7726 u108 108),Z888⟩,⟨Z1833,(R (R (R Z5556 u38 38) u90 90) u102 102),Z1833,Z1833⟩,⟨(R u127 Z2837 127),Z6312,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3578,(R Z6996 u108 108),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3831,(R (R Z7284 u52 52) u108 108),(R u1 Z89 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5062 u78 78) u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2199,(R (R Z5760 u38 38) u102 102),Z2199,Z2199⟩,⟨(R Z3096 u52 52),Z6579,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4154 u38 38) u78 78) u102 102),Z7433,(R u79 Z335 79)⟩,⟨Z1412,(R Z5210 u84 84),Z1412,Z1412⟩,⟨(R u104 Z2494 104),Z5996,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3235 63),Z6748,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4452,(R Z7647 u108 108),(R u15 Z730 15)⟩,⟨(R u88 Z1647 88),Z5450,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2694,Z6198,Z2694,Z2694⟩,⟨Z3392,(R (R Z6875 u52 52) u108 108),Z3392,Z3392⟩⟩,⟨⟨(R Z964 u84 84),Z4684,(R (R Z7760 u52 52) u108 108),(R Z964 u84 84)⟩,⟨(R Z1893 u38 38),Z5604,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u88 Z2889 88),Z6411,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3633,Z7177,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z147,Z3868,Z7322,Z147⟩,⟨(R (R Z1282 u73 73) u90 90),(R (R Z5110 u78 78) u90 90),(R (R Z1282 u73 73) u90 90),(R (R Z1282 u73 73) u90 90)⟩,⟨Z2295,(R (R Z5802 u38 38) u102 102),Z2295,Z2295⟩,⟨(R u63 Z3128 63),Z6616,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4204 u84 84),(R Z7482 u108 108),(R u104 Z392 104)⟩,⟨Z1480,(R Z5241 u84 84),Z1480,Z1480⟩,⟨(R u113 Z2531 113),Z6035,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3256 127),Z6770,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4508,(R (R Z7679 u52 52) u108 108),(R u79 Z752 79)⟩,⟨(R Z1735 u38 38),Z5487,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2733 113),(R Z6224 u52 52),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3465,(R Z6912 u108 108),Z3465,Z3465⟩⟩,⟨⟨(R Z1045 u22 22),Z4724,Z7807,(R Z1045 u22 22)⟩,⟨(R Z2001 u40 40),Z5653,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2930 49),Z6460,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3680,(R Z7199 u52 52),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z3939 u38 38) u102 102),Z7343,(R u1 Z201 1)⟩,⟨(R Z1311 u10 10),(R (R (R Z5139 u38 38) u78 78) u102 102),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2344,Z5853,Z2344,Z2344⟩,⟨Z3186,(R Z6674 u108 108),Z3186,Z3186⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4316 u90 90),Z7587,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1506,(R Z5271 u84 84),Z1506,Z1506⟩,⟨(R u113 Z2568 113),Z6070,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3273 63),(R Z6813 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z794 79),Z4568,Z7697,(R u79 Z794 79)⟩,⟨Z1798,(R (R (R Z5533 u38 38) u90 90) u102 102),Z1798,Z1798⟩,⟨Z2781,Z6260,Z2781,Z2781⟩,⟨Z3525,(R Z6968 u52 52),Z3525,Z3525⟩⟩,⟨⟨(R u86 Z1108 86),(R Z4780 u84 84),(R Z7852 u52 52),(R u86 Z1108 86)⟩,⟨(R u104 Z2076 104),Z5704,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2980,Z6497,Z2980,Z2980⟩,⟨Z3732,Z7234,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3774,Z7257,(R u65 Z26 65)⟩,⟨(R u88 Z1161 88),(R (R Z4871 u38 38) u102 102),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 (R u74 Z2171 74) 106),Z5745,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u127 Z3051 127),(R Z6552 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R (R Z295 u66 66) u78 78) u102 102),Z4042,Z7415,(R (R (R Z295 u66 66) u78 78) u102 102)⟩,⟨Z1392,(R Z5178 u78 78),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5964,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3220,(R Z6708 u52 52),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z659 79),(R Z4410 u90 90),(R Z7631 u52 52),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5308 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2633 113),Z6174,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3326,Z6837,Z3326,Z3326⟩⟩,⟨⟨Z922,(R (R Z4616 u38 38) u102 102),(R Z7730 u52 52),Z922⟩,⟨Z1848,(R Z5564 u90 90),Z1848,Z1848⟩,⟨(R u127 Z2847 127),(R Z6332 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3591,(R Z7004 u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3847,Z7289,(R u1 Z104 1)⟩,⟨Z1239,(R (R Z5068 u78 78) u84 84),Z1239,Z1239⟩,⟨(R Z2237 u108 108),Z5782,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3108,Z6588,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z344 79),(R Z4170 u78 78),Z7443,(R u79 Z344 79)⟩,⟨(R u76 Z1430 76),(R (R Z5222 u84 84) u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u49 Z2510 49),(R Z6011 u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3241 63),Z6754,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4458,Z7651,(R u15 Z739 15)⟩,⟨Z1659,(R (R Z5464 u38 38) u102 102),Z1659,Z1659⟩,⟨(R Z2698 u84 84),Z6203,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3399,Z6880,Z3399,Z3399⟩⟩,⟨⟨Z969,Z4692,Z7765,Z969⟩,⟨Z1911,(R (R Z5608 u38 38) u102 102),Z1911,Z1911⟩,⟨(R u88 Z2898 88),(R Z6430 u108 108),(R u88 Z2898 88),(R u88 Z2898 88)⟩,⟨Z3641,(R Z7183 u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3876,(R Z7329 u52 52),(R Z163 u12 12)⟩,⟨Z1289,(R Z5116 u78 78),Z1289,Z1289⟩,⟨Z2317,(R (R Z5806 u38 38) u102 102),Z2317,Z2317⟩,⟨(R u127 Z3152 127),Z6623,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R (R Z4218 u38 38) u84 84) u102 102),Z7569,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1491,(R Z5248 u84 84),Z1491,Z1491⟩,⟨(R u113 Z2535 113),Z6042,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3260 127),Z6778,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4519 u38 38) u102 102),Z7683,(R u79 Z757 79)⟩,⟨(R (R Z1761 u66 66) u102 102),(R Z5509 u90 90),(R (R Z1761 u66 66) u102 102),(R (R Z1761 u66 66) u102 102)⟩,⟨(R u113 Z2744 113),Z6231,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3491,Z6916,Z3491,Z3491⟩⟩,⟨⟨(R u86 Z1052 86),(R (R Z4754 u78 78) u90 90),(R Z7812 u52 52),(R u86 Z1052 86)⟩,⟨(R u104 Z2007 104),Z5660,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2946 113),Z6480,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3688,Z7218,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3994 u90 90),Z7353,(R u65 Z226 65)⟩,⟨Z1343,(R Z5146 u78 78),Z1343,Z1343⟩,⟨Z2351,Z5858,Z2351,Z2351⟩,⟨Z3196,(R (R Z6680 u52 52) u108 108),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z557 79),Z4348,Z7593,(R u79 Z557 79)⟩,⟨Z1513,(R Z5276 u84 84),Z1513,Z1513⟩,⟨(R u113 Z2572 113),Z6080,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3293 127),Z6817,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4584,Z7703,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1809,(R Z5539 u90 90),Z1809,Z1809⟩,⟨(R u86 Z2792 86),Z6280,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3542,Z6976,Z3542,Z3542⟩⟩,⟨⟨(R u88 (R u86 Z1115 86) 88),(R Z4816 u90 90),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5712,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R Z2991 u42 42),(R Z6516 u108 108),(R Z2991 u42 42),(R Z2991 u42 42)⟩,⟨Z3742,Z7238,Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z3816,Z7264,(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z4875 u38 38) u102 102),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u106 (R u74 Z2182 74) 106),Z5751,(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R u127 Z3062 127),(R Z6559 u52 52),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4134 u78 78) u90 90),Z7424,(R u15 Z308 15)⟩,⟨Z1396,(R Z5182 u78 78),Z1396,Z1396⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5980,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3224,Z6715,Z3224,Z3224⟩⟩,⟨⟨Z680,Z4424,Z7637,Z680⟩,⟨(R Z1627 u24 24),(R Z5418 u90 90),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2645,Z6187,Z2645,Z2645⟩,⟨Z3353,Z6846,Z3353,Z3353⟩⟩,⟨⟨Z926,(R (R Z4620 u38 38) u102 102),(R Z7738 u52 52),Z926⟩,⟨(R u104 Z1856 104),(R Z5576 u90 90),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2855,(R Z6340 u52 52),Z2855,Z2855⟩,⟨Z3614,(R Z7027 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3858,Z7294,(R u65 Z118 65)⟩,⟨Z1251,(R Z5092 u78 78),Z1251,Z1251⟩,⟨Z2247,Z5786,Z2247,Z2247⟩,⟨(R Z3118 u108 108),Z6595,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z354,(R Z4178 u78 78),(R Z7450 u52 52),Z354⟩,⟨Z1452,(R (R (R (R Z5226 u38 38) u84 84) u90 90) u102 102),Z1452,Z1452⟩,⟨(R u49 Z2520 49),(R Z6018 u52 52),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3248 127),(R Z6761 u52 52),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4468,Z7659,(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5475 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2706 49),(R Z6214 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3454,Z6901,Z3454,Z3454⟩⟩,⟨⟨Z984,Z4708,Z7775,Z984⟩,⟨(R Z1918 u102 102),(R (R Z5619 u38 38) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6440 u52 52),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3651,Z7187,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3880,Z7333,(R u76 Z172 76)⟩,⟨Z1295,(R Z5128 u78 78),Z1295,Z1295⟩,⟨Z2329,(R (R Z5810 u38 38) u102 102),Z2329,Z2329⟩,⟨(R u127 Z3163 127),(R Z6656 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4234 u84 84),(R Z7575 u52 52),(R u1 Z424 1)⟩,⟨Z1495,(R (R (R Z5259 u38 38) u84 84) u102 102),Z1495,Z1495⟩,⟨(R u113 Z2540 113),Z6055,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3265 63),Z6785,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4534,Z7687,(R u15 Z762 15)⟩,⟨Z1783,(R Z5520 u90 90),Z1783,Z1783⟩,⟨Z2755,Z6244,Z2755,Z2755⟩,⟨Z3498,Z6923,Z3498,Z3498⟩⟩,⟨⟨(R u86 Z1059 86),(R Z4764 u78 78),(R Z7841 u52 52),(R u86 Z1059 86)⟩,⟨Z2029,Z5670,Z2029,Z2029⟩,⟨(R u113 Z2955 113),Z6486,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3703,(R Z7224 u52 52),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4002,(R Z7367 u52 52),(R u65 Z237 65)⟩,⟨Z1366,(R Z5152 u78 78),Z1366,Z1366⟩,⟨(R (R Z2369 u38 38) u42 42),Z5868,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3201,(R Z6687 u108 108),Z3201,Z3201⟩⟩,⟨⟨(R u76 (R u74 Z602 74) 76),(R Z4371 u90 90),Z7599,(R u76 (R u74 Z602 74) 76)⟩,⟨Z1530,(R (R (R Z5281 u38 38) u84 84) u102 102),Z1530,Z1530⟩,⟨(R u113 Z2576 113),Z6087,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3297 127),Z6821,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4592 u38 38) u102 102),(R Z7709 u52 52),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1813,(R Z5545 u90 90),Z1813,Z1813⟩,⟨Z2806,Z6287,Z2806,Z2806⟩,⟨Z3559,Z6981,Z3559,Z3559⟩⟩,⟨⟨(R u86 Z1120 86),(R (R Z4829 u38 38) u102 102),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2095,(R (R Z5717 u38 38) u102 102),Z2095,Z2095⟩,⟨Z3002,Z6527,Z3002,Z3002⟩,⟨Z3749,Z7244,Z3749,Z3749⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3761,Z7249,(R u1 Z5 1)⟩,⟨Z1145,Z4854,Z1145,Z1145⟩,⟨(R u106 Z2110 106),(R (R Z5723 u38 38) u102 102),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3018,Z6538,Z3018,Z3018⟩⟩,⟨⟨Z249,(R (R Z4016 u38 38) u102 102),(R Z7390 u108 108),Z249⟩,⟨Z1376,(R (R (R Z5159 u38 38) u78 78) u102 102),Z1376,Z1376⟩,⟨(R u106 Z2380 106),Z5902,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3211,Z6696,Z3211,Z3211⟩⟩,⟨⟨Z618,(R (R (R Z4388 u38 38) u90 90) u102 102),Z7622,Z618⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5290 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2608 49),Z6094,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3317,Z6827,Z3317,Z3317⟩⟩,⟨⟨(R Z885 u22 22),(R (R Z4604 u38 38) u102 102),(R Z7723 u108 108),(R Z885 u22 22)⟩,⟨Z1820,(R (R (R Z5553 u38 38) u90 90) u102 102),Z1820,Z1820⟩,⟨(R u63 Z2820 63),Z6307,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3574,Z6992,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3828,(R Z7278 u108 108),(R u1 Z42 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4896,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2193,(R (R Z5757 u38 38) u102 102),Z2193,Z2193⟩,⟨Z3087,Z6567,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z320 15),(R Z4144 u78 78),Z7430,(R u15 Z320 15)⟩,⟨Z1405,(R Z5189 u78 78),Z1405,Z1405⟩,⟨Z2477,Z5991,Z2477,Z2477⟩,⟨Z3229,(R Z6726 u108 108),Z3229,Z3229⟩⟩,⟨⟨(R Z694 u10 10),Z4446,Z7642,(R Z694 u10 10)⟩,⟨(R u88 Z1643 88),(R (R Z5434 u38 38) u102 102),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2685,Z6194,Z2685,Z2685⟩,⟨Z3375,(R Z6860 u52 52),Z3375,Z3375⟩⟩,⟨⟨Z961,Z4676,Z7746,Z961⟩,⟨Z1885,(R (R Z5589 u38 38) u102 102),Z1885,Z1885⟩,⟨(R (R (R Z2884 u24 24) u40 40) u52 52),Z6406,(R (R (R Z2884 u24 24) u40 40) u52 52),(R (R (R Z2884 u24 24) u40 40) u52 52)⟩,⟨Z3619,Z7173,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3863,Z7306,(R u65 Z130 65)⟩,⟨Z1260,(R (R Z5105 u78 78) u90 90),Z1260,Z1260⟩,⟨(R (R Z2265 u12 12) u42 42),(R (R Z5793 u38 38) u102 102),(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨(R Z3123 u108 108),(R Z6611 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4198 u84 84) u90 90),(R Z7476 u52 52),(R u104 Z386 104)⟩,⟨Z1471,(R Z5236 u84 84),Z1471,Z1471⟩,⟨(R u113 Z2528 113),Z6027,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3253 127),Z6767,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4498,(R Z7675 u52 52),(R u79 Z749 79)⟩,⟨Z1712,(R (R Z5480 u38 38) u102 102),Z1712,Z1712⟩,⟨(R u113 Z2727 113),Z6220,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3462,Z6908,Z3462,Z3462⟩⟩,⟨⟨Z1037,Z4718,(R Z7791 u52 52),Z1037⟩,⟨Z1977,Z5631,Z1977,Z1977⟩,⟨(R u49 Z2921 49),Z6454,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3666,Z7194,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3885,(R Z7340 u52 52),(R u1 Z195 1)⟩,⟨Z1306,(R Z5136 u78 78),Z1306,Z1306⟩,⟨Z2341,(R (R Z5815 u38 38) u102 102),Z2341,Z2341⟩,⟨Z3177,Z6667,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z525 15),(R Z4248 u84 84),(R Z7583 u108 108),(R u15 Z525 15)⟩,⟨Z1501,(R Z5266 u84 84),Z1501,Z1501⟩,⟨(R u49 Z2549 49),Z6063,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3270 63),Z6808,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z4554 u38 38) u102 102),(R Z7694 u52 52),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1791,(R Z5529 u90 90),Z1791,Z1791⟩,⟨(R (R Z2777 u22 22) u38 38),Z6254,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3521,Z6960,Z3521,Z3521⟩⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),(R Z4773 u84 84),(R (R Z7847 u52 52) u108 108),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u104 Z2065 104),(R (R Z5677 u38 38) u102 102),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2969,Z6494,Z2969,Z2969⟩,⟨Z3726,Z7230,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3765,(R Z7254 u52 52),(R u1 Z16 1)⟩,⟨Z1155,Z4863,Z1155,Z1155⟩,⟨(R u106 Z2167 106),Z5739,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3045 127),Z6547,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4032,Z7397,(R (R Z271 u22 22) u38 38)⟩,⟨Z1388,(R (R (R Z5163 u38 38) u78 78) u102 102),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5955,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3216,(R Z6704 u52 52),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z631 15),(R Z4404 u90 90),(R Z7627 u52 52),(R u15 Z631 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5303 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2623 113),Z6170,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3321,(R Z6834 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R Z889 u22 22),(R (R Z4612 u38 38) u102 102),(R Z7727 u52 52),(R Z889 u22 22)⟩,⟨(R (R Z1843 u40 40) u52 52),(R (R (R Z5557 u38 38) u90 90) u102 102),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u127 Z2840 127),Z6316,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3579,Z6997,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3832,(R Z7285 u108 108),(R u1 Z90 1)⟩,⟨Z1235,(R (R Z5063 u78 78) u84 84),Z1235,Z1235⟩,⟨Z2214,Z5763,Z2214,Z2214⟩,⟨Z3099,(R Z6583 u108 108),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4155 u38 38) u78 78) u102 102),Z7436,(R u79 Z340 79)⟩,⟨(R Z1420 u12 12),(R Z5211 u84 84),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R u104 Z2495 104),Z5999,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3237 63),Z6751,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4454,Z7648,(R u15 Z731 15)⟩,⟨(R u88 Z1649 88),Z5454,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2695 u84 84),Z6199,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3394,(R Z6876 u108 108),Z3394,Z3394⟩⟩,⟨⟨(R Z965 u84 84),Z4686,(R Z7761 u108 108),(R Z965 u84 84)⟩,⟨(R Z1894 u38 38),Z5605,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u88 Z2892 88),Z6412,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3635,Z7178,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z153,Z3871,Z7326,Z153⟩,⟨(R Z1283 u90 90),(R (R Z5111 u78 78) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2300,(R (R Z5803 u38 38) u102 102),Z2300,Z2300⟩,⟨(R u63 Z3140 63),(R Z6618 u52 52),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4210 u84 84),(R Z7486 u52 52),(R u104 Z394 104)⟩,⟨Z1481,(R Z5243 u84 84),Z1481,Z1481⟩,⟨(R u113 Z2532 113),Z6038,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3257 127),(R Z6774 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4512,(R Z7680 u108 108),(R u79 Z753 79)⟩,⟨(R Z1736 u42 42),Z5495,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2738 113),Z6225,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3467,Z6913,Z3467,Z3467⟩⟩,⟨⟨(R Z1046 u22 22),Z4728,(R Z7808 u108 108),(R Z1046 u22 22)⟩,⟨(R Z2002 u40 40),(R (R Z5654 u38 38) u102 102),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2932 49),(R Z6473 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3683,Z7215,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z3978 u78 78),(R Z7350 u52 52),(R u1 Z213 1)⟩,⟨(R Z1313 u10 10),(R Z5142 u78 78),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨Z2345,Z5855,Z2345,Z2345⟩,⟨Z3188,(R Z6675 u108 108),Z3188,Z3188⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4334 u38 38) u102 102),Z7588,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1507,(R Z5272 u84 84),Z1507,Z1507⟩,⟨(R u113 Z2569 113),Z6071,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3274 63),Z6814,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z811,Z4574,(R Z7700 u108 108),Z811⟩,⟨Z1799,(R Z5536 u90 90),Z1799,Z1799⟩,⟨(R u86 Z2783 86),Z6272,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3536,Z6970,Z3536,Z3536⟩⟩,⟨⟨(R u86 Z1110 86),(R Z4783 u84 84),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u104 (R Z2077 u102 102) 104),Z5707,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R Z2986 u42 42),Z6503,(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3733,(R Z7235 u52 52),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3810,Z7259,(R u65 Z27 65)⟩,⟨(R u88 Z1162 88),(R (R Z4872 u38 38) u102 102),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 (R u74 Z2172 74) 106),Z5747,(R u106 (R u74 Z2172 74) 106),(R u106 (R u74 Z2172 74) 106)⟩,⟨(R u127 Z3056 127),Z6555,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z300,(R (R Z4122 u78 78) u84 84),(R Z7420 u52 52),Z300⟩,⟨Z1393,(R Z5179 u78 78),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5966,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3221,Z6711,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z660 79),(R Z4412 u90 90),Z7632,(R u79 Z660 79)⟩,⟨Z1606,(R Z5309 u84 84),Z1606,Z1606⟩,⟨(R u113 Z2634 113),Z6182,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3327,Z6838,Z3327,Z3327⟩⟩,⟨⟨Z923,(R (R Z4617 u38 38) u102 102),(R Z7731 u52 52),Z923⟩,⟨(R u104 Z1850 104),(R Z5572 u90 90),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u127 Z2849 127),Z6335,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3593,(R Z7006 u52 52),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3848,(R Z7290 u52 52),(R u65 Z115 65)⟩,⟨Z1241,(R (R Z5069 u78 78) u84 84),Z1241,Z1241⟩,⟨(R Z2238 u108 108),Z5783,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3110,(R Z6590 u52 52),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z346 79),(R Z4172 u78 78),Z7444,(R u79 Z346 79)⟩,⟨(R u76 Z1439 76),(R (R Z5223 u84 84) u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u49 Z2511 49),(R Z6012 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3244 63),Z6755,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4462,Z7652,(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5465,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2699 u84 84),Z6210,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3403,(R Z6881 u52 52),Z3403,Z3403⟩⟩,⟨⟨Z972,Z4693,(R Z7766 u52 52),Z972⟩,⟨Z1912,Z5613,Z1912,Z1912⟩,⟨(R u88 Z2900 88),(R Z6432 u108 108),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3642,Z7184,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z164,Z3877,Z7330,Z164⟩,⟨Z1290,(R Z5117 u78 78),Z1290,Z1290⟩,⟨Z2318,(R (R Z5807 u38 38) u102 102),Z2318,Z2318⟩,⟨(R u127 Z3153 127),Z6627,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z4219 u38 38) u84 84) u102 102),Z7572,(R u1 Z420 1)⟩,⟨Z1492,(R (R (R Z5249 u38 38) u84 84) u102 102),Z1492,Z1492⟩,⟨(R u113 Z2536 113),Z6043,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3261 127),Z6780,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z758,(R (R Z4520 u38 38) u102 102),Z7684,Z758⟩,⟨Z1765,(R Z5510 u90 90),Z1765,Z1765⟩,⟨(R u113 Z2745 113),Z6232,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3493,Z6919,Z3493,Z3493⟩⟩,⟨⟨(R u86 Z1053 86),(R Z4757 u78 78),(R Z7815 u52 52),(R u86 Z1053 86)⟩,⟨(R u104 Z2009 104),Z5662,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2947 113),(R Z6482 u52 52),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3697,Z7221,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3996 u90 90),(R Z7359 u52 52),(R u65 Z227 65)⟩,⟨Z1357,(R Z5147 u78 78),Z1357,Z1357⟩,⟨Z2352,Z5860,Z2352,Z2352⟩,⟨Z3197,(R Z6682 u108 108),Z3197,Z3197⟩⟩,⟨⟨(R u76 (R u74 Z593 74) 76),Z4356,(R Z7594 u52 52),(R u76 (R u74 Z593 74) 76)⟩,⟨Z1516,(R (R (R Z5277 u38 38) u84 84) u102 102),Z1516,Z1516⟩,⟨(R u113 Z2573 113),(R Z6082 u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3294 127),Z6818,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4589 u38 38) u102 102),Z7704,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1810,(R Z5541 u90 90),Z1810,Z1810⟩,⟨(R u86 Z2794 86),(R Z6282 u52 52),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3543,(R Z6977 u108 108),Z3543,Z3543⟩⟩,⟨⟨(R u88 (R u86 Z1116 86) 88),(R (R (R Z4817 u38 38) u90 90) u102 102),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u104 Z2081 104),Z5713,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2992,Z6519,Z2992,Z2992⟩,⟨Z3745,Z7240,Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3817,Z7266,(R u1 Z36 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4878,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R (R u106 Z2183 106) u108 108),Z5752,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u127 Z3063 127),(R Z6560 u52 52),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4136 u78 78) u90 90),Z7425,(R u15 Z309 15)⟩,⟨Z1398,(R Z5183 u78 78),Z1398,Z1398⟩,⟨Z2454,Z5981,Z2454,Z2454⟩,⟨Z3225,Z6718,Z3225,Z3225⟩⟩,⟨⟨Z685,Z4426,(R Z7638 u108 108),Z685⟩,⟨(R Z1628 u24 24),(R Z5419 u90 90),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2678,Z6188,Z2678,Z2678⟩,⟨Z3355,Z6847,Z3355,Z3355⟩⟩,⟨⟨Z934,Z4628,Z7739,Z934⟩,⟨(R u104 Z1857 104),(R Z5577 u90 90),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2859,Z6343,Z2859,Z2859⟩,⟨Z3615,(R (R Z7028 u52 52) u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3859,Z7295,(R u65 Z126 65)⟩,⟨Z1254,(R (R (R Z5093 u38 38) u78 78) u102 102),Z1254,Z1254⟩,⟨Z2248,Z5788,Z2248,Z2248⟩,⟨Z3119,Z6599,Z3119,Z3119⟩⟩,⟨⟨Z364,(R Z4180 u78 78),Z7452,Z364⟩,⟨Z1454,(R (R Z5229 u84 84) u90 90),Z1454,Z1454⟩,⟨(R u49 Z2524 49),(R Z6019 u52 52),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3249 127),Z6762,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4470,Z7661,(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5476 u38 38) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2707 49),(R Z6215 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3455,Z6904,Z3455,Z3455⟩⟩,⟨⟨(R (R Z992 u24 24) u52 52),Z4710,Z7786,(R (R Z992 u24 24) u52 52)⟩,⟨(R Z1919 u102 102),(R (R Z5621 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6448,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3654,Z7190,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3881,Z7335,(R u76 Z176 76)⟩,⟨Z1297,(R (R (R Z5129 u38 38) u78 78) u102 102),Z1297,Z1297⟩,⟨Z2330,(R (R Z5811 u38 38) u102 102),Z2330,Z2330⟩,⟨(R u127 Z3164 127),Z6659,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4238 u84 84),Z7576,(R u1 Z426 1)⟩,⟨Z1496,(R Z5260 u84 84),Z1496,Z1496⟩,⟨Z2541,Z6056,Z2541,Z2541⟩,⟨(R u63 Z3266 63),(R Z6788 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4538,Z7688,(R u15 Z766 15)⟩,⟨Z1786,(R Z5521 u90 90),Z1786,Z1786⟩,⟨Z2764,Z6246,Z2764,Z2764⟩,⟨Z3508,(R Z6929 u52 52),Z3508,Z3508⟩⟩,⟨⟨Z1063,(R Z4765 u78 78),(R (R Z7843 u52 52) u108 108),Z1063⟩,⟨(R u104 Z2061 104),Z5671,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u113 Z2956 113),Z6487,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3704,Z7226,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4004,Z7368,(R u65 Z238 65)⟩,⟨Z1369,(R Z5153 u78 78),Z1369,Z1369⟩,⟨(R Z2371 u42 42),Z5869,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3203,(R Z6688 u108 108),Z3203,Z3203⟩⟩,⟨⟨(R u76 (R u74 Z603 74) 76),(R Z4372 u90 90),(R Z7600 u108 108),(R u76 (R u74 Z603 74) 76)⟩,⟨(R u86 Z1535 86),(R (R (R Z5282 u38 38) u84 84) u102 102),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2577 113),Z6088,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u127 Z3298 127),Z6823,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4597 u38 38) u102 102),Z7711,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1814,(R Z5546 u90 90),Z1814,Z1814⟩,⟨(R u63 Z2808 63),Z6290,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3563,Z6983,Z3563,Z3563⟩⟩,⟨⟨(R u86 Z1127 86),Z4833,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2096,(R (R Z5719 u38 38) u102 102),Z2096,Z2096⟩,⟨(R u106 Z3003 106),Z6531,(R u106 Z3003 106),(R u106 Z3003 106)⟩,⟨Z3756,(R Z7245 u52 52),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3762,Z7251,(R u1 Z6 1)⟩,⟨(R Z1151 u24 24),Z4855,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u106 Z2112 106),(R (R Z5724 u38 38) u102 102),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3024 63),Z6539,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z258,Z4020,(R Z7392 u52 52),Z258⟩,⟨Z1377,(R (R (R Z5160 u38 38) u78 78) u102 102),Z1377,Z1377⟩,⟨(R u106 Z2386 106),Z5915,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3213,Z6700,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z619 15),(R Z4392 u90 90),(R Z7623 u108 108),(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5298 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2610 49),Z6095,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3318,Z6828,Z3318,Z3318⟩⟩,⟨⟨(R Z886 u22 22),(R (R Z4606 u38 38) u102 102),(R (R Z7724 u52 52) u108 108),(R Z886 u22 22)⟩,⟨Z1822,(R (R (R Z5554 u38 38) u90 90) u102 102),Z1822,Z1822⟩,⟨(R u63 Z2826 63),Z6310,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3575,Z6993,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3829,Z7282,(R u1 Z45 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R (R Z5059 u78 78) u84 84) u90 90),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2197,(R (R Z5758 u38 38) u102 102),Z2197,Z2197⟩,⟨(R Z3093 u52 52),Z6568,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4146 u78 78),(R Z7431 u52 52),(R u79 Z328 79)⟩,⟨Z1407,(R Z5191 u78 78),Z1407,Z1407⟩,⟨(R Z2478 u40 40),Z5992,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3232 63),(R Z6728 u52 52),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z695,Z4448,Z7643,Z695⟩,⟨Z1645,Z5443,Z1645,Z1645⟩,⟨Z2687,Z6195,Z2687,Z2687⟩,⟨Z3378,Z6873,Z3378,Z3378⟩⟩,⟨⟨Z962,Z4678,Z7758,Z962⟩,⟨Z1886,Z5598,Z1886,Z1886⟩,⟨(R (R (R Z2885 u24 24) u40 40) u52 52),Z6408,(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R (R Z2885 u24 24) u40 40) u52 52)⟩,⟨Z3620,Z7175,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z139,Z3864,Z7320,Z139⟩,⟨Z1261,(R (R (R (R Z5106 u38 38) u78 78) u90 90) u102 102),Z1261,Z1261⟩,⟨(R (R Z2266 u12 12) u42 42),(R (R Z5794 u38 38) u102 102),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3124,(R Z6612 u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z4199 u84 84) u90 90),Z7478,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1478,(R Z5237 u84 84),Z1478,Z1478⟩,⟨(R u113 Z2529 113),Z6028,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3254 127),Z6768,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4502,Z7676,(R u79 Z750 79)⟩,⟨(R (R Z1733 u38 38) u42 42),Z5484,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u113 Z2731 113),(R Z6222 u52 52),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3463,Z6909,Z3463,Z3463⟩⟩,⟨⟨Z1038,Z4720,(R Z7794 u52 52),Z1038⟩,⟨Z1989,Z5641,Z1989,Z1989⟩,⟨(R u49 Z2927 49),Z6455,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3668,Z7196,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3886,Z7341,(R u1 Z199 1)⟩,⟨(R Z1309 u10 10),(R Z5137 u78 78),(R Z1309 u10 10),(R Z1309 u10 10)⟩,⟨Z2342,(R (R Z5816 u38 38) u102 102),Z2342,Z2342⟩,⟨Z3182,Z6669,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z531 15),(R Z4250 u84 84),Z7584,(R u15 Z531 15)⟩,⟨Z1503,(R Z5267 u84 84),Z1503,Z1503⟩,⟨(R u49 Z2550 49),Z6067,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3271 63),Z6809,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z4556 u38 38) u102 102),Z7695,(R u79 (R u76 Z791 76) 79)⟩,⟨Z1796,(R Z5531 u90 90),Z1796,Z1796⟩,⟨(R (R Z2778 u22 22) u38 38),Z6255,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3522,Z6962,Z3522,Z3522⟩⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),(R (R (R Z4775 u38 38) u84 84) u102 102),(R Z7849 u52 52),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u104 Z2073 104),(R (R Z5678 u38 38) u102 102),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2976,Z6495,Z2976,Z2976⟩,⟨Z3729,Z7232,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3771,Z7255,(R u1 Z18 1)⟩,⟨(R u88 Z1156 88),(R (R Z4868 u38 38) u102 102),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 Z2168 106),Z5741,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3049 127),Z6548,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4034,Z7411,(R (R Z272 u22 22) u38 38)⟩,⟨Z1389,(R (R (R Z5164 u38 38) u78 78) u102 102),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5962,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3217,(R Z6706 u52 52),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z634 15),(R Z4406 u90 90),Z7629,(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5306 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2624 113),Z6171,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3324,Z6835,Z3324,Z3324⟩⟩,⟨⟨(R (R (R Z914 u66 66) u84 84) u90 90),(R (R Z4613 u38 38) u102 102),Z7728,(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨(R u104 Z1845 104),(R (R (R Z5558 u38 38) u90 90) u102 102),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u127 Z2841 127),Z6328,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3585,(R Z6998 u52 52),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3842,(R Z7286 u108 108),(R u1 Z91 1)⟩,⟨Z1236,(R (R (R (R Z5064 u38 38) u78 78) u84 84) u102 102),Z1236,Z1236⟩,⟨Z2229,Z5776,Z2229,Z2229⟩,⟨Z3101,(R Z6584 u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4156 u38 38) u78 78) u102 102),Z7440,(R u79 Z341 79)⟩,⟨(R u76 Z1426 76),(R (R (R Z5213 u38 38) u84 84) u102 102),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u104 Z2500 104),Z6007,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨(R u63 Z3238 63),Z6752,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4455,(R Z7649 u52 52),(R u15 Z732 15)⟩,⟨(R u88 Z1650 88),(R (R Z5455 u38 38) u102 102),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2696 u84 84),Z6200,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3395,(R Z6877 u108 108),Z3395,Z3395⟩⟩,⟨⟨(R Z966 u84 84),Z4688,(R Z7762 u108 108),(R Z966 u84 84)⟩,⟨(R Z1896 u38 38),Z5606,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6416,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3637,Z7179,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z160,Z3874,(R Z7327 u108 108),Z160⟩,⟨(R (R Z1285 u73 73) u90 90),(R (R Z5112 u78 78) u90 90),(R (R Z1285 u73 73) u90 90),(R (R Z1285 u73 73) u90 90)⟩,⟨Z2303,(R (R Z5804 u38 38) u102 102),Z2303,Z2303⟩,⟨Z3149,(R Z6619 u52 52),Z3149,Z3149⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4214 u84 84),Z7567,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1483,(R Z5245 u84 84),Z1483,Z1483⟩,⟨(R u113 Z2533 113),Z6039,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3258 127),(R Z6776 u52 52),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4517 u38 38) u102 102),(R Z7681 u108 108),(R u79 Z754 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5497,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2739 113),Z6227,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3488,(R Z6914 u52 52),Z3488,Z3488⟩⟩,⟨⟨(R Z1048 u22 22),Z4732,(R (R Z7809 u52 52) u108 108),(R Z1048 u22 22)⟩,⟨(R u104 Z2004 104),Z5658,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2940 113),(R Z6474 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3684,Z7216,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3980 u78 78),Z7351,(R u65 Z221 65)⟩,⟨(R Z1314 u10 10),(R Z5144 u78 78),(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨Z2347,Z5856,Z2347,Z2347⟩,⟨Z3194,(R (R Z6678 u52 52) u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4336 u38 38) u102 102),Z7591,(R u79 Z555 79)⟩,⟨Z1510,(R Z5273 u84 84),Z1510,Z1510⟩,⟨(R u113 Z2570 113),Z6078,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3291 127),(R Z6815 u52 52),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4576,Z7701,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1800,(R Z5537 u90 90),Z1800,Z1800⟩,⟨(R u86 Z2788 86),(R Z6276 u108 108),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3539,Z6972,Z3539,Z3539⟩⟩,⟨⟨(R u88 (R u86 Z1113 86) 88),(R (R Z4804 u38 38) u102 102),(R u88 (R u86 Z1113 86) 88),(R u88 (R u86 Z1113 86) 88)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R (R Z5708 u38 38) u102 102),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R Z2989 u42 42),Z6512,(R Z2989 u42 42),(R Z2989 u42 42)⟩,⟨Z3735,Z7236,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3813,(R Z7260 u108 108),(R u65 Z29 65)⟩,⟨(R u88 Z1165 88),(R (R Z4873 u38 38) u102 102),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u106 (R u74 Z2180 74) 106),Z5748,(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨(R u127 Z3057 127),Z6556,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4124 u78 78) u84 84),Z7422,(R u15 Z302 15)⟩,⟨Z1394,(R Z5180 u78 78),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5968,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3222,Z6712,Z3222,Z3222⟩⟩,⟨⟨(R (R Z669 u73 73) u78 78),(R Z4420 u90 90),Z7633,(R (R Z669 u73 73) u78 78)⟩,⟨Z1618,(R Z5310 u84 84),Z1618,Z1618⟩,⟨(R u113 Z2635 113),Z6184,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3351,Z6840,Z3351,Z3351⟩⟩,⟨⟨Z924,(R (R Z4618 u38 38) u102 102),Z7733,Z924⟩,⟨(R u104 Z1851 104),(R Z5573 u90 90),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u127 Z2850 127),Z6336,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3595,Z7008,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3849,(R Z7291 u52 52),(R u65 Z116 65)⟩,⟨Z1242,(R (R Z5071 u78 78) u84 84),Z1242,Z1242⟩,⟨(R Z2240 u108 108),Z5784,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3112,(R Z6591 u52 52),Z3112,Z3112⟩⟩,⟨⟨Z349,(R Z4174 u78 78),Z7445,Z349⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5224 u84 84) u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u49 Z2514 49),Z6015,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3245 63),(R Z6759 u108 108),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4464,(R Z7655 u108 108),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5469,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2700,Z6211,Z2700,Z2700⟩,⟨Z3451,(R Z6882 u52 52),Z3451,Z3451⟩⟩,⟨⟨Z973,Z4696,(R Z7767 u52 52),Z973⟩,⟨Z1913,Z5615,Z1913,Z1913⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6435,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3644,(R Z7185 u52 52),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3878,Z7331,(R Z165 u12 12)⟩,⟨Z1292,(R (R (R Z5118 u38 38) u78 78) u102 102),Z1292,Z1292⟩,⟨Z2319,(R (R Z5808 u38 38) u102 102),Z2319,Z2319⟩,⟨(R u127 Z3154 127),(R Z6654 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z421 1),(R (R (R Z4220 u38 38) u84 84) u102 102),(R Z7573 u108 108),(R u1 Z421 1)⟩,⟨Z1493,(R Z5254 u84 84),Z1493,Z1493⟩,⟨(R u113 Z2537 113),Z6050,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3263 127),Z6781,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4522,(R Z7685 u52 52),(R u15 Z760 15)⟩,⟨Z1770,(R (R (R Z5512 u38 38) u90 90) u102 102),Z1770,Z1770⟩,⟨Z2750,Z6234,Z2750,Z2750⟩,⟨Z3495,Z6920,Z3495,Z3495⟩⟩,⟨⟨(R u86 Z1057 86),(R (R (R Z4759 u38 38) u78 78) u102 102),(R Z7833 u108 108),(R u86 Z1057 86)⟩,⟨(R u104 Z2010 104),(R (R Z5663 u38 38) u102 102),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2952 113),(R Z6483 u52 52),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3699,(R Z7222 u108 108),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3998,Z7360,(R u65 Z232 65)⟩,⟨Z1363,(R (R (R Z5148 u38 38) u78 78) u102 102),Z1363,Z1363⟩,⟨Z2358,Z5865,Z2358,Z2358⟩,⟨Z3198,(R Z6683 u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u76 (R u74 Z594 74) 76),Z4364,Z7595,(R u76 (R u74 Z594 74) 76)⟩,⟨Z1519,(R (R (R Z5279 u38 38) u84 84) u102 102),Z1519,Z1519⟩,⟨(R u113 Z2574 113),(R Z6083 u108 108),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3295 127),Z6819,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z4590 u38 38) u102 102),Z7706,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1811,(R (R (R Z5542 u38 38) u90 90) u102 102),Z1811,Z1811⟩,⟨(R u86 Z2797 86),(R Z6284 u52 52),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3553,(R Z6979 u52 52),Z3553,Z3553⟩⟩,⟨⟨(R u88 (R u86 Z1117 86) 88),(R Z4821 u90 90),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u104 (R Z2082 u102 102) 104),Z5715,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u106 Z2994 106),(R Z6522 u52 52),(R u106 Z2994 106),(R u106 Z2994 106)⟩,⟨Z3746,Z7242,Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3823,(R Z7267 u108 108),(R u1 Z38 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4889,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2189,(R (R Z5753 u38 38) u102 102),Z2189,Z2189⟩,⟨Z3068,Z6562,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z315 15),(R Z4138 u78 78),Z7426,(R u15 Z315 15)⟩,⟨Z1399,(R Z5184 u78 78),Z1399,Z1399⟩,⟨Z2466,Z5986,Z2466,Z2466⟩,⟨Z3226,Z6719,Z3226,Z3226⟩⟩,⟨⟨Z691,Z4427,Z7639,Z691⟩,⟨Z1629,(R (R (R Z5422 u38 38) u90 90) u102 102),Z1629,Z1629⟩,⟨Z2679,Z6190,Z2679,Z2679⟩,⟨Z3357,(R Z6853 u52 52),Z3357,Z3357⟩⟩,⟨⟨Z936,Z4636,Z7740,Z936⟩,⟨(R u104 Z1863 104),(R Z5581 u90 90),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R (R Z2881 u24 24) u52 52),Z6347,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,⟨Z3616,(R Z7030 u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3860,Z7296,(R u65 Z127 65)⟩,⟨Z1256,(R (R Z5102 u78 78) u90 90),Z1256,Z1256⟩,⟨Z2250,(R (R Z5790 u38 38) u102 102),Z2250,Z2250⟩,⟨(R Z3120 u108 108),Z6600,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4184 u78 78),(R Z7458 u52 52),(R (R Z377 u24 24) u40 40)⟩,⟨Z1464,(R (R Z5230 u84 84) u90 90),Z1464,Z1464⟩,⟨(R u113 Z2525 113),(R Z6020 u52 52),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3250 127),Z6763,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4478 u38 38) u102 102),(R Z7662 u108 108),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5477 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2712 49),(R Z6216 u108 108),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3456,Z6905,Z3456,Z3456⟩⟩,⟨⟨(R (R Z995 u24 24) u52 52),Z4712,(R (R Z7788 u52 52) u108 108),(R (R Z995 u24 24) u52 52)⟩,⟨(R Z1920 u102 102),(R (R Z5622 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2912,Z6450,Z2912,Z2912⟩,⟨Z3661,Z7191,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3882,Z7337,(R u76 Z185 76)⟩,⟨Z1299,(R Z5133 u78 78),Z1299,Z1299⟩,⟨Z2331,(R (R Z5812 u38 38) u102 102),Z2331,Z2331⟩,⟨(R u127 Z3165 127),(R Z6662 u52 52),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z429 u10 10),(R Z4240 u84 84),Z7577,(R Z429 u10 10)⟩,⟨Z1497,(R Z5262 u84 84),Z1497,Z1497⟩,⟨(R u49 Z2546 49),Z6058,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3267 63),(R Z6790 u52 52),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4542,Z7691,(R u15 Z767 15)⟩,⟨Z1787,(R Z5522 u90 90),Z1787,Z1787⟩,⟨(R Z2774 u38 38),Z6248,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3510,Z6931,Z3510,Z3510⟩⟩,⟨⟨Z1075,(R Z4767 u78 78),(R Z7844 u108 108),Z1075⟩,⟨(R u104 Z2062 104),(R (R Z5672 u38 38) u102 102),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u113 Z2958 113),Z6488,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3706,Z7227,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4006,(R Z7374 u52 52),(R u65 Z239 65)⟩,⟨Z1370,(R Z5155 u78 78),Z1370,Z1370⟩,⟨(R (R Z2374 u38 38) u42 42),Z5870,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3208,(R Z6691 u52 52),Z3208,Z3208⟩⟩,⟨⟨(R u76 (R u74 Z605 74) 76),(R Z4374 u90 90),(R Z7602 u52 52),(R u76 (R u74 Z605 74) 76)⟩,⟨(R u86 Z1541 86),(R (R (R Z5283 u38 38) u84 84) u102 102),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2593,(R Z6090 u52 52),Z2593,Z2593⟩,⟨(R u127 Z3299 127),(R Z6824 u108 108),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z864,(R (R Z4598 u38 38) u102 102),(R Z7718 u108 108),Z864⟩,⟨Z1815,(R Z5547 u90 90),Z1815,Z1815⟩,⟨(R u63 Z2811 63),Z6291,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3564,Z6986,Z3564,Z3564⟩⟩,⟨⟨Z1129,(R (R Z4840 u38 38) u102 102),Z1129,Z1129⟩,⟨(R Z2104 u42 42),(R (R Z5720 u38 38) u102 102),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u106 Z3005 106),Z6532,(R u106 Z3005 106),(R u106 Z3005 106)⟩,⟨Z3758,Z7246,Z3758,Z3758⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35800 ok35800)
