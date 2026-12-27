import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1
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
private def s15888 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918820093407363100) (lf 57349) (lf 57349)) (node (lf 680003) (lf 97864319909896) (lf 680003) (lf 680003)) (lf 16577880247) (lf 963877533110681628)) (node (node (lf 1220629) (lf 102258876825652) (lf 1220629) (lf 1220629)) (node (lf 121509793849541) (lf 7248609292) (lf 121509793849541) (lf 121509793849541)) (lf 2023663) (lf 1117004870861127756)) (node (node (lf 85837127663780156267462668) (lf 9298077849736501100602) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 6510157849) (lf 909834881834975292) (lf 6510157849) (lf 6510157849)) (lf 3309867) (lf 900819985864507408)) (node (node (lf 64325255864371) (lf 105015306240012) (lf 64325255864371) (lf 64325255864371)) (lf 1925351) (lf 3244397) (lf 1134990677303099416))) (node (node (node (lf 4630618117) (lf 1116992771199516718) (lf 4630618117) (lf 4630618117)) (node (lf 127007486189767) (lf 990902974870536200) (lf 127007486189767) (lf 127007486189767)) (lf 17181909238) (lf 136347495456814)) (node (node (lf 5838921751) (lf 918844280247222324) (lf 5838921751) (lf 5838921751)) (node (lf 15034073292) (lf 7748515297854340235284) (lf 15034073292) (lf 15034073292)) (lf 17249050873) (lf 123158389456992)) (node (node (lf 1319063) (lf 1117005965339246656) (lf 1319063) (lf 1319063)) (node (lf 9224371956382669815962) (lf 7785513020) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3375425) (lf 702645108243398680)) (node (node (lf 135252682399922) (lf 12818677798) (lf 135252682399922) (lf 135252682399922)) (lf 6912794663) (lf 3219847) (lf 9298167903037351002136))) (node (node (node (lf 2885902347) (lf 136347495432238) (lf 2885902347) (lf 2885902347)) (node (lf 57729259970569) (lf 108856349114380) (lf 57729259970569) (lf 57729259970569)) (lf 16846119099) (lf 107214598045750)) (node (node (lf 3825410057) (lf 1117010363385823284) (lf 3825410057) (lf 3825410057)) (node (lf 958557) (lf 6979813414) (lf 958557) (lf 958557)) (lf 3227913) (lf 1008889885857349648)) (node (node (lf 4362346521) (lf 9298086864632337252424) (lf 4362346521) (lf 4362346521)) (node (lf 8389369933) (lf 107759925035076) (lf 8389369933) (lf 8389369933)) (lf 3162443) (lf 83570400280600)) (node (node (lf 33539064422427) (lf 12818677820) (lf 33539064422427) (lf 33539064422427)) (lf 68727060930637) (lf 107212852920336) (lf 837755296490618908))) (node (node (node (lf 113259295359110) (lf 1008923970718318638) (lf 113259295359110) (lf 113259295359110)) (node (lf 8043708269824413548682) (lf 909834881834975244) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 17181942010) (lf 138546787123235)) (node (node (lf 12550643867) (lf 1135007169977516086) (lf 12550643867) (lf 12550643867)) (node (lf 712777) (lf 108856349261880) (lf 712777) (lf 712777)) (lf 3490077) (lf 7516569616)) (node (node (lf 11142328850567594852366) (lf 9150593979034708475980) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1135028616763637916) (lf 3375457) (lf 7527091320773662916632)) (node (node (lf 68723570810909) (lf 120953527591004) (lf 68723570810909) (lf 68723570810909)) (lf 16309182643) (lf 927848735823216664) (lf 900805692213428252)))) (node (node (node (node (lf 155655) (lf 9298167905236374257692) (lf 155655) (lf 155655)) (node (lf 1728707) (lf 7785086984) (lf 1728707) (lf 1728707)) (lf 2039929) (lf 1116999920441557020)) (node (node (lf 3557007381) (lf 102262098051124) (lf 3557007381) (lf 3557007381)) (node (lf 12322920488879339945998) (lf 81367887446036) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 9445859000902036996286) (lf 113262784806990)) (node (node (lf 87971467575444) (lf 918844280247222336) (lf 87971467575444) (lf 87971467575444)) (node (lf 1794139) (lf 107759924707388) (lf 1794139) (lf 1794139)) (lf 3506479) (lf 109955995140112)) (node (node (lf 64325524332597) (lf 12818645004) (lf 64325524332597) (lf 64325524332597)) (lf 1925315) (lf 3375473) (lf 9150485864056349065240))) (node (node (node (lf 4765048839) (lf 927843783054671918) (lf 4765048839) (lf 4765048839)) (node (lf 8486466157489772093634) (lf 81367887151116) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 8389615723) (lf 109955995164724)) (node (node (lf 14429659287) (lf 109958679560244) (lf 14429659287) (lf 14429659287)) (node (lf 63227757748243) (lf 891794097865015316) (lf 63227757748243) (lf 63227757748243)) (lf 3162371) (lf 1135043458626453624)) (node (node (lf 1269911) (lf 1135026961187029056) (lf 1269911) (lf 1269911)) (node (lf 53332555816989) (lf 8117477227315245695044) (lf 53332555816989) (lf 53332555816989)) (lf 3506497) (lf 7526974227183351070744)) (node (node (lf 31339772813337) (lf 12818645034) (lf 31339772813337) (lf 31339772813337)) (lf 66528037642341) (lf 3506557) (lf 85765397004316))) (node (node (node (lf 15944059559947) (lf 109958679560238) (lf 15944059559947) (lf 15944059559947)) (node (lf 1663051) (lf 97864319909900) (lf 1663051) (lf 1663051)) (lf 68727732019261) (lf 109955995164736)) (node (node (lf 10268885140) (lf 123152819290164) (lf 10268885140) (lf 10268885140)) (node (lf 958485) (lf 120952453529642) (lf 958485) (lf 958485)) (lf 3195149) (lf 85764994203664)) (node (node (lf 6510092321) (lf 9150548940839411433544) (lf 6510092321) (lf 6510092321)) (node (lf 123709890977997) (lf 990902975675990090) (lf 123709890977997) (lf 123709890977997)) (lf 3490125) (lf 837753097467363352)) (node (node (lf 137451705688242) (lf 945863680263340100) (lf 137451705688242) (lf 137451705688242)) (lf 7584210991) (lf 117660831105040) (lf 1008892084880834588))) (node (node (node (lf 1224996691971784712) (lf 1135030259721961518) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 59928551710789) (lf 107759387836428) (lf 59928551710789) (lf 59928551710789)) (lf 1056891) (lf 1008916280780783688)) (node (node (lf 12550627467) (lf 9150548930943806783542) (lf 12550627467) (lf 12550627467)) (node (lf 8120967255) (lf 7785119800) (lf 8120967255) (lf 8120967255)) (lf 3473695) (lf 102258474123280)) (node (node (lf 63225878454323) (lf 12818104328) (lf 63225878454323) (lf 63225878454323)) (lf 778319) (lf 3514795) (lf 9297978751853001097240)) (node (node (lf 516151) (lf 7785480287) (lf 516151) (lf 516151)) (lf 8389566565) (lf 107212585173016) (lf 85769423683612)))) (node (node (node (node (lf 1204359) (lf 102258474123310) (lf 1204359) (lf 1204359)) (node (lf 13423386818) (lf 7785119752) (lf 13423386818) (lf 13423386818)) (lf 66528306077753) (lf 109955995164718)) (node (node (lf 10201768082) (lf 112155286831156) (lf 10201768082) (lf 10201768082)) (node (lf 13893165199) (lf 81371108671508) (lf 13893165199) (lf 13893165199)) (lf 8658067553) (lf 1008923977362178134)) (node (node (lf 120956816408724) (lf 109958679560256) (lf 120956816408724) (lf 120956816408724)) (node (lf 138003542139091) (lf 111057654333500) (lf 138003542139091) (lf 138003542139091)) (lf 3424565) (lf 138546787123216)) (node (node (lf 11363716799950966136852) (lf 882810540257738772) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 7852597349) (lf 3506545) (lf 8265060162915189489688))) (node (node (node (lf 13745036271623) (lf 1116994970222805038) (lf 13745036271623) (lf 13745036271623)) (node (lf 1646665) (lf 81371108376588) (lf 1646665) (lf 1646665)) (lf 8255332411) (lf 123151745187875)) (node (node (lf 14429905047) (lf 112157702848564) (lf 14429905047) (lf 14429905047)) (node (lf 1089988771729391762) (lf 945837293393559572) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 3227907) (lf 819738698689216528)) (node (node (lf 1564823) (lf 138546787516480) (lf 1564823) (lf 1564823)) (node (lf 51133398229021) (lf 8117513256112264724548) (lf 51133398229021) (lf 51133398229021)) (lf 3195205) (lf 9150287705672744402968)) (node (node (lf 66524279136281) (lf 105015306715186) (lf 66524279136281) (lf 66524279136281)) (lf 7315742763) (lf 3408255) (lf 900805692213280796))) (node (node (node (lf 9887797112474035109892) (lf 981896874993221678) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 99740291179273090748661770) (lf 7785086988) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 68726792364093) (lf 113262784528448)) (node (node (lf 1946378259) (lf 138546787516468) (lf 1946378259) (lf 1946378259)) (node (lf 135804116164807) (lf 97863783088178) (lf 135804116164807) (lf 135804116164807)) (lf 3375377) (lf 1008892084880637968)) (node (node (lf 123156108116120) (lf 9150566955237920948296) (lf 123156108116120) (lf 123156108116120)) (node (lf 121510733389981) (lf 990907374527807570) (lf 121510733389981) (lf 121510733389981)) (lf 3539279) (lf 927825091356950552)) (node (node (lf 35738222026781) (lf 107764958265412) (lf 35738222026781) (lf 35738222026781)) (lf 1657395039200723048) (lf 138551552344080) (lf 819740898383806492))) (node (node (node (lf 10134659219) (lf 837769590141796404) (lf 10134659219) (lf 10134659219)) (node (lf 59928551710733) (lf 990902974870536204) (lf 59928551710733) (lf 59928551710733)) (lf 115457138689183988937637950) (lf 1117002671837872200)) (node (node (lf 33537050976269) (lf 900822184887844922) (lf 33537050976269) (lf 33537050976269)) (node (lf 8120885273) (lf 107759924707384) (lf 8120885273) (lf 8120885273)) (lf 3211559) (lf 113254932578320)) (node (node (lf 102816619585683) (lf 108858027065352) (lf 102816619585683) (lf 102816619585683)) (lf 1827023) (lf 3228003) (lf 900803493190172696)) (node (node (lf 11806492703664705601592) (lf 111055640559624) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 8121147479) (lf 85766202220572) (lf 8043681221830785957916)))) (node (node (node (node (lf 1597587) (lf 136347495333934) (lf 1597587) (lf 1597587)) (node (lf 98530627489893313900199942) (lf 107759119400968) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 17181909238) (lf 123151745138723)) (node (node (lf 3691192343) (lf 123151745286196) (lf 3691192343) (lf 3691192343)) (node (lf 15101190345) (lf 81370840268820) (lf 15101190345) (lf 15101190345)) (lf 8658034753) (lf 1008926176385433690)) (node (node (lf 221207) (lf 1008918473160097856) (lf 221207) (lf 221207)) (node (lf 9224371956933029675210) (lf 115456506216508) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3359035) (lf 1135017065582231568)) (node (node (lf 65424767508503) (lf 105015306240038) (lf 65424767508503) (lf 65424767508503)) (lf 7852564549) (lf 3449251) (lf 9150512885654113337368))) (node (node (node (lf 9740205143286557491204) (lf 117653516058670) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4899528713) (lf 111055640772620) (lf 4899528713) (lf 4899528713)) (lf 16980598971) (lf 136352529055796)) (node (node (lf 1677910025) (lf 1117005965339246644) (lf 1677910025) (lf 1677910025)) (node (lf 958547) (lf 882803388063301670) (lf 958547) (lf 958547)) (lf 3482023) (lf 918817891967762448)) (node (node (lf 2214830097) (lf 8265060189303468556360) (lf 2214830097) (lf 2214830097)) (node (lf 6510321693) (lf 990899677409542212) (lf 6510321693) (lf 6510321693)) (lf 3211591) (lf 83567179055128)) (node (node (lf 66524816023577) (lf 12818677816) (lf 66524816023577) (lf 66524816023577)) (lf 137454927306954) (lf 13086752803) (lf 85769423536156))) (node (node (node (lf 5301739535) (lf 1135019264605519918) (lf 5301739535) (lf 5301739535)) (node (lf 113813212455051) (lf 115454224334860) (lf 113813212455051) (lf 113813212455051)) (lf 114852675792889672121417788) (lf 13087146048)) (node (node (lf 6107127827) (lf 918834384642506806) (lf 6107127827) (lf 6107127827)) (node (lf 1108007568553951382) (lf 882803391284674610) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3522833) (lf 4295344144)) (node (node (lf 10847144907794593103878) (lf 9298167929425630068808) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 139103322218653) (lf 3473755) (lf 1116976278525083672)) (node (node (lf 68723570860061) (lf 990902975072010314) (lf 68723570860061) (lf 68723570860061)) (lf 16577880275) (lf 83567380529176) (lf 7379535384781250838556))) (node (node (node (lf 12013723795) (lf 1008906378532012084) (lf 12013723795) (lf 12013723795)) (node (lf 59929625468941) (lf 115455969345548) (lf 59929625468941) (lf 59929625468941)) (lf 2105567) (lf 927853686511222860)) (node (node (lf 85835946946058649289785356) (lf 1116994970222854202) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 991305) (lf 120953527566392) (lf 991305) (lf 991305)) (lf 3162411) (lf 7516618768)) (node (node (lf 133053122240658) (lf 6980100104) (lf 133053122240658) (lf 133053122240658)) (lf 15101304993) (lf 3211625) (lf 981868287690801176)) (node (node (lf 1597507) (lf 81367887151112) (lf 1597507) (lf 1597507)) (lf 7986667575) (lf 918820090991108124) (lf 9298059818845317169180))))) (node (node (node (node (node (lf 90117) (lf 9150503880653881835548) (lf 90117) (lf 90117)) (node (lf 1614019) (lf 4026990600) (lf 1614019) (lf 1614019)) (lf 16577781975) (lf 981891931620196380)) (node (node (lf 29139004465171) (lf 900822184887795764) (lf 29139004465171) (lf 29139004465171)) (node (lf 14832738501) (lf 7785512972) (lf 14832738501) (lf 14832738501)) (lf 2023647) (lf 1135019269370642508)) (node (node (lf 85837127663781805736230924) (lf 9150593969139103825978) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8120967193) (lf 945863679390810172) (lf 8120967193) (lf 8120967193)) (lf 3326251) (lf 1116992771199516688)) (node (node (lf 64325524299827) (lf 12818251788) (lf 64325524299827) (lf 64325524299827)) (lf 1990887) (lf 3309933) (lf 7527172385566955733016))) (node (node (node (lf 1543577607) (lf 102258876825646) (lf 1543577607) (lf 1543577607)) (node (lf 113812943986823) (lf 111057922768904) (lf 113812943986823) (lf 113812943986823)) (lf 2097401) (lf 136352529055790)) (node (node (lf 10268893331) (lf 927851479636181044) (lf 10268893331) (lf 10268893331)) (node (lf 15034073288) (lf 8117450179329202356244) (lf 15034073288) (lf 15034073288)) (lf 17249050849) (lf 1117015865977405536)) (node (node (lf 1319055) (lf 1008923970718318656) (lf 1319055) (lf 1319055)) (node (lf 1810525) (lf 7453376426261984362564) (lf 1810525) (lf 1810525)) (lf 3408193) (lf 6715317487938654404632)) (node (node (lf 1107989974220161174) (lf 12818743334) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 16040911047) (lf 3375485) (lf 1116976278525575192))) (node (node (node (lf 5033517067) (lf 138546787123246) (lf 5033517067) (lf 5033517067)) (node (lf 7047028745) (lf 6979665932) (lf 7047028745) (lf 7047028745)) (lf 9298289549712696230074) (lf 1116999922186387510)) (node (node (lf 87971199107220) (lf 1135024762163740724) (lf 87971199107220) (lf 87971199107220)) (node (lf 761877) (lf 97860293378090) (lf 761877) (lf 761877)) (lf 3293449) (lf 83570400100368)) (node (node (lf 6509830169) (lf 8043744296414825070664) (lf 6509830169) (lf 6509830169)) (node (lf 6241755165) (lf 7748542346939895201862) (lf 6241755165) (lf 6241755165)) (lf 3195211) (lf 1116976278525034520)) (node (node (lf 67624059232299) (lf 7785406524) (lf 67624059232299) (lf 67624059232299)) (lf 13429734148749317144652) (lf 13086752784) (lf 85766202359836))) (node (node (node (lf 9346855575561) (lf 117655261069358) (lf 9346855575561) (lf 9346855575561)) (node (lf 8634058123378647646346) (lf 945863679390810124) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 140754468946140) (lf 138546787147840)) (node (node (lf 14698127515) (lf 7896107283534492270646) (lf 14698127515) (lf 14698127515)) (node (lf 991319) (lf 120952453562424) (lf 991319) (lf 991319)) (lf 3522845) (lf 136347495284752)) (node (node (lf 11142328850567594819598) (lf 9298276018015710412876) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 794719) (lf 3408225) (lf 8264961083723387158552)) (node (node (lf 11658900734477227950108) (lf 12818677864) (lf 11658900734477227950108) (lf 11658900734477227950108)) (lf 8389599349) (lf 963877532842246168) (lf 918820090991345692)))) (node (node (node (node (lf 155659) (lf 1134992876326748188) (lf 155659) (lf 155659)) (node (lf 5167980613) (lf 107756703416328) (lf 5167980613) (lf 5167980613)) (lf 8121147497) (lf 1135014318951071772)) (node (node (lf 86321931657363) (lf 1116994970222805044) (lf 86321931657363) (lf 86321931657363)) (node (lf 12322920488879339913230) (lf 882786895388934164) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 2105473) (lf 1117005970372755534)) (node (node (lf 990879889489084564) (lf 963880277192015936) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 104576584825608357357961242) (lf 909835981346619452) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3522863) (lf 112155286831120)) (node (node (lf 64325524299797) (lf 12818743308) (lf 64325524299797) (lf 64325524299797)) (lf 1990851) (lf 3408241) (lf 9298059816646293913624))) (node (node (node (lf 13355835527) (lf 981886979388424238) (lf 13355835527) (lf 13355835527)) (node (lf 8486430125394151096454) (lf 882786895388639244) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8389615707) (lf 112155286732835)) (node (node (lf 12282159251) (lf 1117002666804314164) (lf 12282159251) (lf 12282159251)) (node (lf 63228026183699) (lf 7748542319452104507412) (lf 63228026183699) (lf 63228026183699)) (lf 3187075) (lf 702645106632753168)) (node (node (lf 1269903) (lf 1117015860944044096) (lf 1269903) (lf 1269903)) (node (lf 8389369947) (lf 909834883848290372) (lf 8389369947) (lf 8389369947)) (lf 3522881) (lf 7600761203478323494936)) (node (node (lf 66524279136309) (lf 12818677802) (lf 66524279136309) (lf 66524279136309)) (lf 66528037642313) (lf 3539325) (lf 819740897712652316))) (node (node (node (lf 15944059559941) (lf 1117002666804314158) (lf 15944059559941) (lf 15944059559941)) (node (lf 50033081294923) (lf 4026990604) (lf 50033081294923) (lf 50033081294923)) (lf 68727329366109) (lf 112155286831139)) (node (node (lf 10738671766) (lf 1117015860944044084) (lf 10738671766) (lf 10738671766)) (node (lf 1761367) (lf 7248216106) (lf 1761367) (lf 1761367)) (lf 3244301) (lf 85765396856848)) (node (node (lf 10805813401) (lf 9298122893429356281928) (lf 10805813401) (lf 10805813401)) (node (lf 139103322218715) (lf 990902975944425546) (lf 139103322218715) (lf 139103322218715)) (lf 3359055) (lf 83567179104280)) (node (node (lf 1126004372998078618) (lf 990899676537126980) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 7449731119) (lf 119859854393360) (lf 85769423585308))) (node (node (node (lf 1224996691971768328) (lf 136347495825454) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 42336231399437) (lf 107759924707340) (lf 42336231399437) (lf 42336231399437)) (lf 1007735) (lf 109958679560227)) (node (node (lf 14698373275) (lf 9150593966940080570422) (lf 14698373275) (lf 14698373275)) (node (lf 6510272537) (lf 891820483057057848) (lf 6510272537) (lf 6510272537)) (lf 3490079) (lf 4295393296)) (node (node (lf 63225878437907) (lf 12818137096) (lf 63225878437907) (lf 63225878437907)) (lf 1843423) (lf 3539297) (lf 837753097870065688)) (node (node (lf 516143) (lf 12818743404) (lf 516143) (lf 516143)) (lf 8389566517) (lf 1116999920173121560) (lf 1116978477548437532)))) (node (node (node (node (lf 1597575) (lf 4295393326) (lf 1597575) (lf 1597575)) (node (lf 13691822274) (lf 891820483057057800) (lf 13691822274) (lf 13691822274)) (lf 8121131065) (lf 112163272884270)) (node (node (lf 10470203538) (lf 113254932676660) (lf 10470203538) (lf 10470203538)) (node (lf 8781650092016033906830) (lf 81371645542420) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8658067521) (lf 117660831318102)) (node (node (lf 120957017759892) (lf 1117002666804314176) (lf 120957017759892) (lf 120957017759892)) (node (lf 138003542139083) (lf 111057922768956) (lf 138003542139083) (lf 138003542139083)) (lf 3359031) (lf 963880277192015888)) (node (node (lf 31339772796967) (lf 882786897200971796) (lf 31339772796967) (lf 31339772796967)) (lf 7047258181) (lf 3539313) (lf 918817894384107544))) (node (node (node (lf 13745036271621) (lf 1135009369000722478) (lf 13745036271621) (lf 13745036271621)) (node (lf 4899528773) (lf 81371645247500) (lf 4899528773) (lf 4899528773)) (lf 8255135803) (lf 123151745310772)) (node (node (lf 1253401) (lf 1117004865827602484) (lf 1253401) (lf 1253401)) (node (lf 1089990970752647314) (lf 81371645935636) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 3293443) (lf 837753097467133968)) (node (node (lf 1826967) (lf 1135043453861691456) (lf 1826967) (lf 1826967)) (node (lf 68725718605853) (lf 945863681135755332) (lf 68725718605853) (lf 68725718605853)) (lf 3227973) (lf 9297861658262689251352)) (node (node (lf 35737953542169) (lf 12818284600) (lf 35737953542169) (lf 35737953542169)) (lf 7181262891) (lf 3473791) (lf 927827290380156956))) (node (node (node (lf 1140973579) (lf 1008918473160097838) (lf 1140973579) (lf 1140973579)) (node (lf 99740291233316286277107722) (lf 107756703416332) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 114852675792889672658419804) (lf 117660831105088)) (node (node (lf 3959660571) (lf 1135043453861691444) (lf 3959660571) (lf 3959660571)) (node (lf 135804116066455) (lf 97864319959090) (lf 135804116066455) (lf 135804116066455)) (lf 3408145) (lf 1134992876326060048)) (node (node (lf 319523) (lf 9298140907827865796680) (lf 319523) (lf 319523)) (node (lf 139103053766813) (lf 115456506429522) (lf 139103053766813) (lf 139103053766813)) (lf 3227993) (lf 981868287690702872)) (node (node (lf 68723839311931) (lf 107759924928580) (lf 68723839311931) (lf 68723839311931)) (lf 7986913395) (lf 878287699444989976) (lf 7527091322972686172188))) (node (node (node (lf 10403094675) (lf 100059853537332) (lf 10403094675) (lf 10403094675)) (node (lf 59929625468997) (lf 111057654333452) (lf 59929625468997) (lf 59929625468997)) (lf 2105595) (lf 1135017065582231587)) (node (node (lf 51129237020685) (lf 918836583665762362) (lf 51129237020685) (lf 51129237020685)) (node (lf 794697) (lf 108858631045176) (lf 794697) (lf 794697)) (lf 3227943) (lf 117653515960336)) (node (node (lf 133603213631667) (lf 111057050353672) (lf 133603213631667) (lf 133603213631667)) (lf 1843297) (lf 3309923) (lf 918817891968090136)) (node (node (lf 96718788228421268288241696) (lf 6979420168) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 8121147447) (lf 85766403784732) (lf 8265042150715703230492)))) (node (node (node (node (lf 106662426919046) (lf 138546787024942) (lf 106662426919046) (lf 106662426919046)) (node (lf 98531217785703672605851654) (lf 107759387836424) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 17181909238) (lf 123151745310766)) (node (node (lf 5838675991) (lf 7516717108) (lf 5838675991) (lf 5838675991)) (node (lf 15101173961) (lf 81371108704276) (lf 15101173961) (lf 15101173961)) (lf 8657969249) (lf 119859854573658)) (node (node (lf 221199) (lf 112157702848576) (lf 221199) (lf 221199)) (node (lf 8191345281055680184474) (lf 120953259130940) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3391803) (lf 1135024762163740688)) (node (node (lf 65424633258023) (lf 12818251814) (lf 65424633258023) (lf 65424633258023)) (lf 7047274567) (lf 3473785) (lf 8265105198911463276568))) (node (node (node (lf 1138699) (lf 119852807749678) (lf 1138699) (lf 1138699)) (node (lf 57729259986953) (lf 7248068620) (lf 57729259986953) (lf 57729259986953)) (lf 16846315739) (lf 138546787024931)) (node (node (lf 31337759285257) (lf 1135020364117164084) (lf 31337759285257) (lf 31337759285257)) (node (lf 679957) (lf 97864319909926) (lf 679957) (lf 679957)) (lf 3383707) (lf 927825091356721168)) (node (node (lf 4362346525) (lf 918844282663174216) (lf 4362346525) (lf 4362346525)) (node (lf 68725987057741) (lf 990899677946413124) (lf 68725987057741) (lf 68725987057741)) (lf 3227975) (lf 900803493190025240)) (node (node (lf 11511308765289750364184) (lf 107764957872188) (lf 11511308765289750364184) (lf 11511308765289750364184)) (lf 68727060930667) (lf 83565232717840) (lf 1116978477548290076))) (node (node (node (lf 5301985295) (lf 1008919572671741998) (lf 5301985295) (lf 5301985295)) (node (lf 129207314784459) (lf 6979813388) (lf 129207314784459) (lf 129207314784459)) (lf 114852565098911132447113276) (lf 136347495432227)) (node (node (lf 6107389979) (lf 1008906378532094006) (lf 6107389979) (lf 6107389979)) (node (lf 1108007568553853078) (lf 97864320352306) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3375389) (lf 109955994992656)) (node (node (lf 10847144912192639614982) (lf 1117002666804641864) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 139103053652125) (lf 3490139) (lf 1134990677303001112)) (node (node (lf 35738221977629) (lf 111058459811914) (lf 35738221977629) (lf 35738221977629)) (lf 16577880243) (lf 107212584779800) (lf 8264979100320919928860))) (node (node (node (lf 14161207443) (lf 100063074762804) (lf 14161207443) (lf 14161207443)) (node (lf 12249124504285601153092) (lf 115456506216460) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 2105535) (lf 963882483530252364)) (node (node (lf 85837127537679366701088780) (lf 1135009369000771642) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 598041) (lf 120954064437304) (lf 598041) (lf 598041)) (lf 3195179) (lf 136347495333904)) (node (node (lf 133053390676114) (lf 12818677768) (lf 133053390676114) (lf 133053390676114)) (lf 1153045214564941984) (lf 3228009) (lf 1008889885857677336)) (node (node (lf 565315) (lf 81371645247496) (lf 565315) (lf 565315)) (lf 16712130775) (lf 918820090991370268) (lf 7600977378459460927516))))) (node (node (node (node (node (lf 286725) (lf 9298077833243826683932) (lf 286725) (lf 286725)) (node (lf 1630403) (lf 107756703383560) (lf 1630403) (lf 1630403)) (lf 16577781943) (lf 1008913529384468508)) (node (node (lf 1946361877) (lf 918836583665713204) (lf 1946361877) (lf 1946361877)) (node (lf 120960038027460) (lf 81371645394964) (lf 120960038027460) (lf 120960038027460)) (lf 2023615) (lf 963883583041880142)) (node (node (lf 121506572230805) (lf 9298167921729048674362) (lf 121506572230805) (lf 121506572230805)) (node (lf 8120770585) (lf 107759119401020) (lf 8120770585) (lf 8120770585)) (lf 3359023) (lf 102258876825616)) (node (node (lf 64324987412501) (lf 107758515421196) (lf 64324987412501) (lf 64324987412501)) (lf 1892547) (lf 3342701) (lf 8265042148516679974936))) (node (node (node (lf 2617319431) (lf 900822184887795758) (lf 2617319431) (lf 2617319431)) (node (lf 118210990497927) (lf 7785480200) (lf 118210990497927) (lf 118210990497927)) (lf 2056315) (lf 13086752820)) (node (node (lf 10268893319) (lf 963880277192015924) (lf 10268893319) (lf 10268893319)) (node (lf 15034056904) (lf 882786898073387028) (lf 15034056904) (lf 15034056904)) (lf 17249018081) (lf 1135030264486920288)) (node (node (lf 1564833) (lf 1117010363385823296) (lf 1564833) (lf 1564833)) (node (lf 53332555817037) (lf 891820485338775620) (lf 53332555817037) (lf 53332555817037)) (lf 3440961) (lf 702645109048705048)) (node (node (lf 135252682399894) (lf 12818251818) (lf 135252682399894) (lf 135252682399894)) (lf 16577781959) (lf 3391869) (lf 1134990677303492632))) (node (node (node (lf 13624369291) (lf 927851479636181038) (lf 13624369291) (lf 13624369291)) (node (lf 13490512069) (lf 7248101388) (lf 13490512069) (lf 13490512069)) (lf 2072701) (lf 107214866481210)) (node (node (lf 87971199107220) (lf 119854284357684) (lf 87971199107220) (lf 87971199107220)) (node (lf 958533) (lf 97864319909930) (lf 958533) (lf 958533)) (lf 3326217) (lf 1116976278524854288)) (node (node (lf 4362346513) (lf 8265105225299742343240) (lf 4362346513) (lf 4362346513)) (node (lf 8389369885) (lf 909835983628353606) (lf 8389369885) (lf 8389369885)) (lf 3244363) (lf 1134990677302951960)) (node (node (lf 94905178124558541550665754) (lf 909834883244310596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 13429788191944845590604) (lf 112163272884240) (lf 900805692213329948))) (node (node (node (lf 1224988445433233416) (lf 123152819290158) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1679437) (lf 990899676335603724) (lf 1679437) (lf 1679437)) (lf 16980590812) (lf 138551552344128)) (node (node (lf 12550627475) (lf 900819988549009462) (lf 12550627475) (lf 12550627475)) (node (lf 712729) (lf 6979813432) (lf 712729) (lf 712729)) (lf 3359007) (lf 138546786975760)) (node (node (lf 1466419) (lf 9150593984532266614870) (lf 1466419) (lf 1466419)) (lf 778331) (lf 3473761) (lf 819738702581776408)) (node (node (lf 532543) (lf 7248609375) (lf 532543) (lf 532543)) (lf 68727597867061) (lf 981891931351760920) (lf 981870486714056732)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9298275991627431346204) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97926681079912863791333380) (lf 120952453562376) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 66528440295481) (lf 13086752814)) (node (node (lf 85772108734610) (lf 1135009369000722484) (lf 85772108734610) (lf 85772108734610)) (node (lf 13893198023) (lf 990873288056438804) (lf 13893198023) (lf 13893198023)) (lf 8658067577) (lf 1135020368882270286)) (node (node (lf 990879889489084564) (lf 981894675969933376) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 104576584825608357357895706) (lf 108858631045180) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3162419) (lf 123151745286160)) (node (node (lf 11363464596172608782356) (lf 7785406476) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 133056612319426) (lf 3457393) (lf 7600977376260437671960))) (node (node (node (lf 13355901063) (lf 1008908577555300398) (lf 13355901063) (lf 13355901063)) (node (lf 8486466154191170060422) (lf 909808493555515404) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8389615675) (lf 112155286855732)) (node (node (lf 12282159239) (lf 1135017065582231604) (lf 12282159239) (lf 12282159239)) (node (lf 133605361344659) (lf 909808495837659156) (lf 133605361344659) (lf 133605361344659)) (lf 3195139) (lf 83565970915344)) (node (node (lf 1564827) (lf 1135030259721961536) (lf 1564827) (lf 1564827)) (node (lf 6241869853) (lf 909834884116725828) (lf 6241869853) (lf 6241869853)) (lf 3547567) (lf 8264843990133075312664)) (node (node (lf 35737953558553) (lf 7785406506) (lf 35737953558553) (lf 35737953558553)) (lf 13282196222757368004680) (lf 3359103) (lf 837755296490569756))) (node (node (node (lf 42333143965709) (lf 1135017065582231598) (lf 42333143965709) (lf 42333143965709)) (node (lf 58829979623499) (lf 120952453529612) (lf 58829979623499) (lf 58829979623499)) (lf 68727329366077) (lf 112155286855744)) (node (node (lf 10738671764) (lf 1135030259721961524) (lf 10738671764) (lf 10738671764)) (node (lf 5839151175) (lf 7785087018) (lf 5839151175) (lf 5839151175)) (lf 3293453) (lf 85766202163216)) (node (node (lf 15100813469) (lf 8265123239698251857992) (lf 15100813469) (lf 15100813469)) (node (lf 123709890977949) (lf 111057923014730) (lf 123709890977949) (lf 123709890977949)) (lf 3457359) (lf 900803493190074392)) (node (node (lf 137451705688218) (lf 107759119622212) (lf 137451705688218) (lf 137451705688218)) (lf 13577380161132323242088) (lf 13087146000) (lf 1116978477548339228))) (node (node (node (lf 1543675923) (lf 138546787516462) (lf 1543675923) (lf 1543675923)) (node (lf 59929625469003) (lf 909835981346619404) (lf 59929625469003) (lf 59929625469003)) (lf 1007727) (lf 109958679560259)) (node (node (lf 1286173) (lf 1116992771199991862) (lf 1286173) (lf 1286173)) (node (lf 8120885321) (lf 945863679390810168) (lf 8120885321) (lf 8120885321)) (lf 3522847) (lf 109955995041808)) (node (node (lf 92487031301390908245950482) (lf 12818284552) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1827035) (lf 3162467) (lf 8264979098121896673304)) (node (node (lf 1564859) (lf 7785513055) (lf 1564859) (lf 1564859)) (lf 2023543) (lf 1135014318682636312) (lf 1134992876326354972)))) (node (node (node (node (lf 1204363) (lf 113254932578350) (lf 1204363) (lf 1204363)) (node (lf 1630279) (lf 909834881834975240) (lf 1630279) (lf 1630279)) (lf 8121032761) (lf 113262784528430)) (node (node (lf 10470228117) (lf 117653516058676) (lf 10470228117) (lf 10470228117)) (node (lf 13893214409) (lf 882786895388966932) (lf 13893214409) (lf 13893214409)) (lf 8658034801) (lf 1117010368419266646)) (node (node (lf 270363) (lf 1135017065582231616) (lf 270363) (lf 270363)) (node (lf 121510733373595) (lf 115455700910140) (lf 121510733373595) (lf 121510733373595)) (lf 3424567) (lf 109958679560208)) (node (node (lf 31339772698647) (lf 891794096455729172) (lf 31339772698647) (lf 31339772698647)) (lf 7852630117) (lf 3252619) (lf 9150503878454858579992))) (node (node (node (lf 40133315338245) (lf 109955995140142) (lf 40133315338245) (lf 40133315338245)) (node (lf 57729259987013) (lf 2818883596) (lf 57729259987013) (lf 57729259987013)) (lf 16980599027) (lf 136347495333923)) (node (node (lf 13745439023113) (lf 1135019264605519924) (lf 13745439023113) (lf 13745439023113)) (node (lf 761939) (lf 81371645968404) (lf 761939) (lf 761939)) (lf 3318163) (lf 83567178874896)) (node (node (lf 8191210140627507527822) (lf 7896125307828606435400) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 6510321741) (lf 945863681672626244) (lf 6510321741) (lf 6510321741)) (lf 3342661) (lf 83566373748760)) (node (node (lf 66524816023605) (lf 107764957872184) (lf 66524816023605) (lf 66524816023605)) (lf 16040943819) (lf 3506559) (lf 981870486713909276))) (node (node (node (lf 1140973575) (lf 112157702848558) (lf 1140973575) (lf 1140973575)) (node (lf 120410416455883) (lf 108856349261836) (lf 120410416455883) (lf 120410416455883)) (lf 114852675792889672658419772) (lf 119859854393408)) (node (node (lf 6107144219) (lf 837769590544482358) (lf 6107144219) (lf 6107144219)) (node (lf 1108007568553951430) (lf 97864319991858) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3457297) (lf 3490037776)) (node (node (lf 352291) (lf 1008916275210747976) (lf 352291) (lf 352291)) (node (lf 139103322218701) (lf 120954064535644) (lf 139103322218701) (lf 139103322218701)) (lf 3359067) (lf 1008889885857579032)) (node (node (lf 33539064504349) (lf 108858899685446) (lf 33539064504349) (lf 33539064504349)) (lf 7852679219) (lf 878301993096364056) (lf 9297978754052024352796))) (node (node (node (lf 12013707411) (lf 900819985864507444) (lf 12013707411) (lf 12013707411)) (node (lf 51132458639373) (lf 111057922768908) (lf 51132458639373) (lf 51132458639373)) (lf 2105591) (lf 1135017065582231619)) (node (node (lf 51131384569877) (lf 1008908577555349562) (lf 51131384569877) (lf 51131384569877)) (node (lf 991329) (lf 115456506216504) (lf 991329) (lf 991329)) (lf 3309863) (lf 119852807651344)) (node (node (lf 102266796662930) (lf 120952655151112) (lf 102266796662930) (lf 102266796662930)) (lf 12987084341976450695200) (lf 3342691) (lf 927825091357048856)) (node (node (lf 11806492703664705601568) (lf 7247855624) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 7986896983) (lf 107212853215260) (lf 900805694897848348)))) (node (node (node (node (lf 872488965) (lf 100059853537326) (lf 872488965) (lf 872488965)) (node (lf 98531217821732469624815622) (lf 107759924707336) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 17181909238) (lf 123158389325870)) (node (node (lf 3691175955) (lf 136347495432244) (lf 3691175955) (lf 3691175955)) (node (lf 123159128408264) (lf 81371645575188) (lf 123159128408264) (lf 123159128408264)) (lf 8657969217) (lf 1117012567442522202)) (node (node (lf 86441664369572614215221262) (lf 1117004865827602496) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 9224371956933029675162) (lf 7248609340) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3277117) (lf 1135030259721961488)) (node (node (lf 93696104730989123407855638) (lf 12818284582) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7047274535) (lf 3539321) (lf 9150548914451132366872))) (node (node (node (lf 2885787659) (lf 123151745286190) (lf 2885787659) (lf 2885787659)) (node (lf 7047028805) (lf 3758440460) (lf 7047028805) (lf 7047028805)) (lf 16846315707) (lf 138546787147828)) (node (node (lf 1677893641) (lf 1008923970718318644) (lf 1677893641) (lf 1677893641)) (node (lf 7852417045) (lf 4026990630) (lf 7852417045) (lf 7852417045)) (lf 3178761) (lf 963853888912556048)) (node (node (lf 6509830173) (lf 9298077857433082495048) (lf 6509830173) (lf 6509830173)) (node (lf 53332555702301) (lf 107759388131396) (lf 53332555702301) (lf 53332555702301)) (lf 3293511) (lf 918817891967942680)) (node (node (lf 1531963) (lf 107758515421244) (lf 1531963) (lf 1531963)) (lf 62129722712141) (lf 83567380201488) (lf 1134992876326207516))) (node (node (node (lf 13892706443) (lf 1117005965339246638) (lf 13892706443) (lf 13892706443)) (node (lf 120410416439435) (lf 7248248844) (lf 120410416439435) (lf 120410416439435)) (lf 114852675792886373586534460) (lf 136347495456832)) (node (node (lf 10537361555) (lf 100063074844726) (lf 10537361555) (lf 10537361555)) (node (lf 9076798001593970114710) (lf 97864320385074) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3391773) (lf 113254932529168)) (node (node (lf 10994736874783047434250) (lf 1135017065582559304) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 1135030266232520908) (lf 3539291) (lf 819738699360550936)) (node (node (lf 68723839311925) (lf 990907373118521426) (lf 68723839311925) (lf 68723839311925)) (lf 16846315731) (lf 900827138058944536) (lf 9150422815860589019164))) (node (node (node (lf 14161240211) (lf 1116992771199516724) (lf 14161240211) (lf 14161240211)) (node (lf 13758980293) (lf 120953259130892) (lf 13758980293) (lf 13758980293)) (lf 2056439) (lf 981896882039767116)) (node (node (lf 85837127663781805736280084) (lf 7896107285733515526202) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 991257) (lf 7785513016) (lf 991257) (lf 991257)) (lf 3244331) (lf 138546787024912)) (node (node (lf 1089973376620322962) (lf 12818743304) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 942115) (lf 3309929) (lf 83570400428056)) (node (node (lf 581699) (lf 97860293378056) (lf 581699) (lf 581699)) (lf 16712130743) (lf 918841536836894748) (lf 7896125283639350624284))))) (node (node (node (node (node (lf 548869) (lf 9150593952646429409308) (lf 548869) (lf 548869)) (node (lf 1663171) (lf 120952453529608) (lf 1663171) (lf 1663171)) (lf 16577650871) (lf 107212853608476)) (node (node (lf 3556974613) (lf 1008908577555300404) (lf 3556974613) (lf 3556974613)) (node (lf 1695823) (lf 81367618895892) (lf 1695823) (lf 1695823)) (lf 1958079) (lf 1008919579315667022)) (node (node (lf 121506840682645) (lf 9298276008120105762874) (lf 121506840682645) (lf 121506840682645)) (node (lf 12691900407449786056728) (lf 107759387836476) (lf 12691900407449786056728) (lf 12691900407449786056728)) (lf 3457327) (lf 1135009369000722448)) (node (node (lf 33538930286613) (lf 120952655151116) (lf 33538930286613) (lf 33538930286613)) (lf 1990891) (lf 3285391) (lf 900803495874592792))) (node (node (node (lf 4764803079) (lf 918836583665713198) (lf 4764803079) (lf 4764803079)) (node (lf 118211393151111) (lf 81367618715660) (lf 118211393151111) (lf 118211393151111)) (lf 8389615731) (lf 109955995041827)) (node (node (lf 12282175639) (lf 1008916274136809524) (lf 12282175639) (lf 12282175639)) (node (lf 6107619411) (lf 882786898610257940) (lf 6107619411) (lf 6107619411)) (lf 141304157634784) (lf 136352529055856)) (node (node (lf 1826977) (lf 1117012562409111616) (lf 1826977) (lf 1826977)) (node (lf 68725987057755) (lf 7748542345840383574084) (lf 68725987057755) (lf 68725987057755)) (lf 3473729) (lf 7379400274593406222360)) (node (node (lf 35737953558581) (lf 107764957872170) (lf 35737953558581) (lf 35737953558581)) (lf 66528037642343) (lf 3416479) (lf 9298275989428408090648))) (node (node (node (lf 111061010333835) (lf 1008916274136809518) (lf 111061010333835) (lf 111061010333835)) (node (lf 13490503876) (lf 97860293378060) (lf 13490503876) (lf 13490503876)) (lf 68727732019293) (lf 109955995140131)) (node (node (lf 87971199107220) (lf 1117012562409111604) (lf 87971199107220) (lf 87971199107220)) (node (lf 565269) (lf 4026990634) (lf 565269) (lf 565269)) (lf 3178765) (lf 1134990677302771728)) (node (node (lf 6509830161) (lf 963880278936961096) (lf 6509830161) (lf 6509830161)) (node (lf 68725718491165) (lf 945866979670638666) (lf 68725718491165) (lf 68725718491165)) (lf 3293515) (lf 819738698689445912)) (node (node (lf 104466155454618) (lf 945863686705791044) (lf 104466155454618) (lf 104466155454618)) (lf 7584211023) (lf 113262784528400) (lf 927827290380206108))) (node (node (node (lf 1224996691971784716) (lf 1117015860944044078) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 51132458688581) (lf 107759119400972) (lf 51132458688581) (lf 51132458688581)) (lf 17181941980) (lf 963880284506996808)) (node (node (lf 14698111123) (lf 9150485880549023481910) (lf 14698111123) (lf 14698111123)) (node (lf 6510272585) (lf 7248248888) (lf 6510272585) (lf 6510272585)) (lf 3408159) (lf 100059182432272)) (node (node (lf 32439284441139) (lf 12817891336) (lf 32439284441139) (lf 32439284441139)) (lf 778327) (lf 3490145) (lf 9150404799263056248856)) (node (node (lf 516155) (lf 12818743400) (lf 516155) (lf 516155)) (lf 8121131061) (lf 1008913529116033048) (lf 1008892084880932892)))) (node (node (node (node (lf 1138823) (lf 100059182432302) (lf 1138823) (lf 1138823)) (node (lf 112163609419970) (lf 6979813384) (lf 112163609419970) (lf 112163609419970)) (lf 8121131113) (lf 109955994992675)) (node (node (lf 85772108734610) (lf 109955995140148) (lf 85772108734610) (lf 85772108734610)) (node (lf 16040714439) (lf 81370840236052) (lf 16040714439) (lf 16040714439)) (lf 8658067569) (lf 981902379597906006)) (node (node (lf 120957017759898) (lf 1008916274136809536) (lf 120957017759898) (lf 120957017759898)) (node (lf 121510733439179) (lf 945866977925742652) (lf 121510733439179) (lf 121510733439179)) (lf 3375413) (lf 136347495432208)) (node (node (lf 93091568025198314593337364) (lf 105013292875796) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 7315726437) (lf 3482023) (lf 7896125281440327368728))) (node (node (node (lf 108861718642823) (lf 102262098051118) (lf 108861718642823) (lf 108861718642823)) (node (lf 8486466157489704943750) (lf 990873288056143884) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8255332443) (lf 112163272884276)) (node (node (lf 14429642887) (lf 927853678659469364) (lf 14429642887) (lf 14429642887)) (node (lf 981902380672499858) (lf 8117513229723985657876) (lf 981902380672499858) (lf 981902380672499858)) (lf 3219847) (lf 83566373568528)) (node (node (lf 1237135) (lf 136347495825472) (lf 1237135) (lf 1237135)) (node (lf 68725718605901) (lf 909834884653596740) (lf 68725718605901) (lf 68725718605901)) (lf 3178821) (lf 702645112269930520)) (node (node (lf 66524816023607) (lf 882810542271004722) (lf 66524816023607) (lf 66524816023607)) (lf 7315742795) (lf 3383707) (lf 85766202310684))) (node (node (node (lf 9887797105876965343236) (lf 963882476215304238) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 99739700883462732043010058) (lf 7248216076) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 68727329235005) (lf 112163272884288)) (node (node (lf 1269787) (lf 136347495825460) (lf 1269787) (lf 1269787)) (node (lf 65426780905495) (lf 882803388063350834) (lf 65426780905495) (lf 65426780905495)) (lf 3326221) (lf 918820090991050768)) (node (node (lf 15100813465) (lf 981894677446475848) (lf 15100813465) (lf 15100813465)) (node (lf 139103053766861) (lf 111058459918410) (lf 139103053766861) (lf 139103053766861)) (lf 3490127) (lf 918817891967991832)) (node (node (lf 35738222026805) (lf 107759388057668) (lf 35738222026805) (lf 35738222026805)) (lf 1657395039200723052) (lf 136352529055760) (lf 1134992876326256668))) (node (node (node (lf 3422740499) (lf 1135043453861691438) (lf 3422740499) (lf 3422740499)) (node (lf 51132458688525) (lf 945866977925742604) (lf 51132458688525) (lf 51132458688525)) (lf 974959) (lf 109964249923656)) (node (node (lf 15944730714125) (lf 9298276005921082507318) (lf 15944730714125) (lf 15944730714125)) (node (lf 5839069209) (lf 107759119401016) (lf 5839069209) (lf 5839069209)) (lf 3162407) (lf 112155286732816)) (node (node (lf 92487031319405306755432466) (lf 107758515421192) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 1827031) (lf 3195235) (lf 9297996766251510611992)) (node (node (lf 1564855) (lf 107756703023112) (lf 1564855) (lf 1564855)) (lf 8121147507) (lf 878304192388087836) (lf 7527172387765978988572)))) (node (node (node (node (lf 1597579) (lf 123151745187886) (lf 1597579) (lf 1597579)) (node (lf 98531217821735768226848834) (lf 990899676335603720) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 113643749955258445950943288) (lf 119859854393390)) (node (node (lf 1237015) (lf 119852807749684) (lf 1237015) (lf 1237015)) (node (lf 15101190349) (lf 891794094777925652) (lf 15101190349) (lf 15101190349)) (lf 8658034785) (lf 1135024766928781398)) (node (node (lf 270351) (lf 963882476215304256) (lf 270351) (lf 270351)) (node (lf 120410684874907) (lf 115455969345596) (lf 120410684874907) (lf 120410684874907)) (lf 3178809) (lf 1117002666804314128)) (node (node (lf 65424767508519) (lf 12818137126) (lf 65424767508519) (lf 65424767508519)) (lf 7315693637) (lf 3408249) (lf 9298077831044803428376))) (node (node (node (lf 40133852274697) (lf 112155286831150) (lf 40133852274697) (lf 40133852274697)) (node (lf 7047028807) (lf 107756703236108) (lf 7047028807) (lf 7047028807)) (lf 16980599003) (lf 136347495456820)) (node (node (lf 31337759301641) (lf 113257214492724) (lf 31337759301641) (lf 31337759301641)) (node (lf 680005) (lf 3758440486) (lf 680005) (lf 680005)) (lf 3350935) (lf 900803493189845008)) (node (node (lf 2214830105) (lf 8043699260418551283784) (lf 2214830105) (lf 2214830105)) (node (lf 8389402717) (lf 990899677141106756) (lf 8389402717) (lf 8389402717)) (lf 3162439) (lf 837753097467314200)) (node (node (lf 66524279119897) (lf 107758515421240) (lf 66524279119897) (lf 66524279119897)) (lf 16846250187) (lf 3539327) (lf 1008892084880785436))) (node (node (node (lf 3154255887) (lf 1117004865827602478) (lf 3154255887) (lf 3154255887)) (node (lf 129206509478091) (lf 111055640952844) (lf 129206509478091) (lf 129206509478091)) (lf 114852675792889672658288700) (lf 123158389325888)) (node (node (lf 3959644179) (lf 900819985864589366) (lf 3959644179) (lf 3959644179)) (node (lf 999917328870719638) (lf 882803390479368242) (lf 999917328870719638) (lf 999917328870719638)) (lf 3490065) (lf 102258474074128)) (node (node (lf 417827) (lf 9150593976835685220424) (lf 417827) (lf 417827)) (node (lf 123709890863261) (lf 7785513064) (lf 123709890863261) (lf 123709890863261)) (lf 3391835) (lf 83570400329752)) (node (node (lf 68723570860085) (lf 108859436556358) (lf 68723570860085) (lf 68723570860085)) (lf 7986896947) (lf 83567178965016) (lf 837755296893321244))) (node (node (node (lf 14161191059) (lf 918834384642424884) (lf 14161191059) (lf 14161191059)) (node (lf 59928551661581) (lf 111058459639820) (lf 59928551661581) (lf 59928551661581)) (lf 2105583) (lf 1135017070347386952)) (node (node (lf 51131384569869) (lf 102262098100282) (lf 51131384569869) (lf 51131384569869)) (node (lf 794649) (lf 120953259130936) (lf 794649) (lf 794649)) (lf 3326247) (lf 123151745187856)) (node (node (lf 133053390700723) (lf 12818645000) (lf 133053390700723) (lf 133053390700723)) (lf 17248821469) (lf 3178857) (lf 963853888912883736)) (node (node (lf 11806492703664705568800) (lf 81367618715656) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 7986896951) (lf 900827138327379996) (lf 9150485866255372320796)))) (node (node (node (node (lf 4630585349) (lf 918834384642424878) (lf 4630585349) (lf 4630585349)) (node (lf 118211393167559) (lf 108858631045128) (lf 118211393167559) (lf 118211393167559)) (lf 2040054) (lf 136347495284771)) (node (node (lf 3691175943) (lf 138546787123252) (lf 3691175943) (lf 3691175943)) (node (lf 13826097352) (lf 7453367392674450538516) (lf 13826097352) (lf 13826097352)) (lf 8657838145) (lf 1135026965952036954)) (node (node (lf 1319067) (lf 1135019264605519936) (lf 1319067) (lf 1319067)) (node (lf 9224371956933029609626) (lf 7785480252) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3350935) (lf 702645107840745496)) (node (node (lf 104465887019158) (lf 107758515421222) (lf 104465887019158) (lf 104465887019158)) (lf 7986798631) (lf 3187075) (lf 9150593950447406153752))) (node (node (node (lf 5033271307) (lf 7516717102) (lf 5033271307) (lf 5033271307)) (node (lf 4899512329) (lf 107756703268876) (lf 4899512329) (lf 4899512329)) (lf 16846250171) (lf 138551552344116)) (node (node (lf 3825410069) (lf 117655261069364) (lf 3825410069) (lf 3825410069)) (node (lf 761925) (lf 120952453529638) (lf 761925) (lf 761925)) (lf 3211529) (lf 981868287690473488)) (node (node (lf 2214797329) (lf 927851481917931592) (lf 2214797329) (lf 2214797329)) (node (lf 68725987057693) (lf 107759925002308) (lf 68725987057693) (lf 68725987057693)) (lf 3342663) (lf 1008889885857529880)) (node (node (lf 33539064487979) (lf 12818645052) (lf 33539064487979) (lf 33539064487979)) (lf 68727060930661) (lf 107212584452112) (lf 819740897712701468))) (node (node (node (lf 13892706439) (lf 1135020364117164078) (lf 13892706439) (lf 13892706439)) (node (lf 8634058124478226456770) (lf 7785119756) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 140754468946140) (lf 136352529055808)) (node (node (lf 10537361547) (lf 1116992771199598646) (lf 10537361547) (lf 10537361547)) (node (lf 794711) (lf 107756703416376) (lf 794711) (lf 794711)) (lf 3473693) (lf 123151745138704)) (node (node (lf 10994736881380117200906) (lf 9298276015816687157320) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 1008927827197264028) (lf 3318163) (lf 7379517368183718068248)) (node (node (lf 68723839311901) (lf 115461539659858) (lf 68723839311901) (lf 68723839311901)) (lf 16846315699) (lf 918841536568459288) (lf 9297996768450533867548))) (node (node (node (lf 14161436819) (lf 1135007169977434164) (lf 14161436819) (lf 14161436819)) (node (lf 14832738507) (lf 120953527566348) (lf 14832738507) (lf 14832738507)) (lf 2056383) (lf 112163273179212)) (node (node (lf 85837127663781805736280076) (lf 9298059835337991585850) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8120967241) (lf 891820483057057852) (lf 8120967241) (lf 8120967241)) (lf 3260715) (lf 100059853537296)) (node (node (lf 33538930286643) (lf 7785406472) (lf 33538930286643) (lf 33538930286643)) (lf 106994141370981130044981282) (lf 3178861) (lf 1116976278525181976)) (node (node (lf 614467) (lf 882803388063301640) (lf 614467) (lf 614467)) (lf 16577880279) (lf 927848736091652124) (lf 8265060165114212745244))))))
set_option maxRecDepth 524288 in
private def p15888 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x5540af4251828a12ea10ec36306e9085e0fe821683ff07f410e415b82a6056a0b1c1eb02c505be0ff825082af055c0b741f383ca07ca0f8c1e503e108360fd820c843307f410c430d86ca0c32144c3690511137629684dc8a5714b4295450b8a5a142a26cc52d09b104762b4811c89c315a427045498ad215222a7c5690a9d147e2b4855a89af15a426b44cf8a3e133a262c51f098900362af800c899b157c266458d8b1e16322a6c58f0a99141e2c785068a23166428845878b4e16922abc5a70aad146e2d3851a8adb16bc2b644b38b5e12ca2aac5af0aa9152e2d7854a8a3316bc28c45138b5e144a28ec5870a3915162ca85448997165426544ed8b3e13b2254c59f095111c62d984708aeb16dc23845738b6211c22b7c5b508e115b62d6847086ff15bc1bf44ed8ada0dfa275c57506fd13a62b9837e823b13ac08e44e589d2047226ec4ed023912ce272811c801b12cc00644b189620032256c4ad001912a6254800c830b04f41b183750ac6169c26e80d301fa169421684570ac216bc28c8185038b079c0e2430b86ca0c2a145c3690515093e0ff824e84a707fc1294aaf858e2aba5bdc20916f528de0a3850c8ecf081c51b44bf83ce12fa014c1fd00510dc61a9876685270dc4149431986da0c62130c20704c1097e103825e834307bc0d041a583de06920e4c1ed0391071e0f681c6855f0824157422d840a08b216ec36f05b90b6e1b782da85b30dbc16c419f83de067a0d1c1ef034508be102822e845708141154229840a08a2131c20704c50ace10482b285ab0dbc16a42d786de0b5a1bdc36b06f50c861b68320863b0db418e431b86da0c6a18fc36d063d2c861038b2080e30dbc038446583de1192273c4e7023914562cc8514971b03840844b0981d22c225c5c2b905920b145504b89827a15ac07e84e38a5a138a5c3c0db08660a9c185479b85fa0bd4171879a970b07bc053819e94ef09a413b8a7697072a9c15d8b349703091c146822e96ff0dac0a784a306f5072e0f681ca8a07147c2814b7d96f2052c094810c96f701dc159416d82ae05b25bcc14b01850ac6104807705612dd610482b094ff0e6c01383ad0072130e2be83d78abe130a0cdc05702c500d61cf83d703360dfc0ad80350ae907360f681cc94eb07b421c81cc94e303840874a6986b20d6c1524a6587260eb2530c155007a057a139c8cf118e290c469426d84e609b4532826914fd09b6139826d04ce29a2136c26d04e729d4538827314c11d1e3ae874716e621cc0dc887c96e706b40d8889c8e8f1d743ac8747035e1d2a5b2c47d08e6108259cc48f08ad13f60ff83b316e613f22b8c26f04d62ce2282c129018913f60aa804302bd135608f84438252032a212c3810706110a1fbc14709360d8c1e481eb00ae06f42b085650b5e163c27285050b5a13542c68a4502c6019c03483cf07a20e74012803d003a0ec41c7815f0a0213f42af8595096615c4279800d06fe056c04e83f7023a11c40678425039929161e481eb00ae0582521c48f08560f041978459079e29062d285a70b1514361b1849b06e912d61ca84b4819b167c28640c981920484066419d83d2067251fc4b70a6128e600f820c946f038c06f8260946b16bc28245a18b4e13722c0c0a90195159e1e88547946e152a2a0c11b00cd14f606a830c89f70f241e844f786a60572277c363029213bc1ba84f58a5213c62b4856689df05240fb44bf8866036c0e2411387c201fc0bc41118222047c08944af86fe12bc1e24029874200a410e44b78b4212fa211c287053d107e2118475083d12d622683c4895f15fc2cf856c87870ebc1e144ab841a0f1429984678b2a1602232c4070162068a108c5410b3e14ba038c40701620b62003c5410b3e131a001c07300e204d2000c05900ae00040014005875a29042774003803a08442328265000e0014001827d14ea29141d98b7488cb084c108c01f003a29a2107c203041d0576232847308cd056605180ca806b12dc27b400180ae00d402c84ab02b2151c00e8001147228d2000c01d000213c427a84af096a13ec29e815d0421151e132801d000e000c52183b102ba140425a854704a22d9251bc5af0b1114de2cf85408957084c0ac421b895614da108c21b0421056600f801d147e057427d84af09e2299c51b8001800a00041ce81588427080c1094a418b3e15da27cc59f09f128ee00a809282bb001400183b102b9086e00380010736086a51cc203000e00140018a3b07620574109850104ca09f425a8a390a8e09422bcc4af0af114e625785388423080c52082450421290e00e8a4296ef080c1084b7582ba2dce1288b690a012dc61e28b6f8a82167c2bf4b6d891e0f425b5c07501252da625a854696cf167c2774b6584fa29ca28bc4ef0b3e145a5b1c59509f92d861ce83ac96bf159446fc58f09a902ae05680ab0035028e05280a300351d9e21b80e3063912ee02b806883eb07940fa44b98792126c1b28057028e0dd42b08565097612e42aa84d50b1a0c340338271079d1d763b388df036e06ac3ae48df8ece237c0d4877e8ecf06d40d381b30ecd1e7617b82f505be1e725aec1210252043a5adc14b16b3029c0654b2181be038c1314b0184ee2c0258cc1230256043a584c47b08e6073252fc20904062c6452f8b09164209dc33e82a70cf52abe15b82bf155d) (q (ReplayFast.packedGroup 6 0xaf44c849a785e207fa4d1c415075926865ef85798a0213345f04531837e269a0d8c01f0a6a14c42628579007206c4532499d804e00e22a4c021041a15245f0499b802202422c5c58b0759265e1c8840f0abd263e0608038842f0e6c10b4969807e01420bec1ed03de030e03f83e102f902ee4cb898f133a268409881ed024a04b44b480c3133602ec3a5874903a2042439049a18316268a4ccc1d11119265e4d081ef03da1f344cc8997134611fc0f6847b133a11845f1c183089a06fc4464be1807a01425efc1bf17bb0ec453047c18f861f040e987ce847708ec1cd802703fd2f6e43a874d035a223a5eac3c9079d2f4e0f3842d0ad9220e5e9888f03a6220a5e9c1d703ba23c25d7c49d028a2eba5e7c52b0ae90f6e1ef83da81ff013409c80fe9793053c054837b08ea0b6a5d9c05b17a52eae05480c48c730c9c2158491027a2f3c0f08638863b03ac220831c974f129420e4b95894a2d7a5c0cb8102c12e46069842d03892d7e0a6837a8b2b0d1c2ca45ad8b5a11722cac1d90b292d2e1e383ce96530bd4179878896330c0417f873091a70f1c2b642dd81620b7203ec26d0a5a2ca413b8b4a80f701f403d8134919f10ac1958b38919705040ee8493036607ca463c0e10399230602e8b948c6f028431b44eb89d60832219c433174d1c0e0d3870291730514522849d146a14840b048b38272123c02682728a8304e426b84e10a8122ae5af8066844b0894033487d90fa039c0ba489d804a056a43ec11310fa05da445c13d179d1166215845890fb0f7c18e48198a9a15923e6c07502e91d6605882da8df702a416d46398b5a115a18dc209040e0c6a31bc3f90339082e1e384d109ae152c2c8820a8c6b13742a8459581a610b45d580fe830b0cfc0c2430b81aa0c2a2c5c57906fd13a61458289073613a412940d781ae07122a4c4cf0a6900360aa8025001a1402275c3ad09cb15e4298443d83da10f212ac43704a9118e071834d021d0f4e0fa80ff073f1384294427b80b2019a139c3c117a9093606e80df0035082e145823707a1031e37d8bb3119e18e440c889d0416031a112c8df09c9031e11280c7029a233c2ca88b3113a29c4445846311a6128c1bd420b919e0f2437d805703d616544598225018e18dc31a8323069a0d643ac88c711a609cc45c8365078210ac0e9829917aa0f3c45585910b12162c1058549146a15b42c3827b148a066c1cf8453049a29841f483d309d51d661e4834d06b2231c4698bd70782152c2c483ce8c73127444e45958df62ecc4678225018e18e44698595113918e61ab815c86a7038453a42258f9a234c46588cf0df6031c40c889d044a22cc1a98b5d066a0f240f5849b028e0d8c31b8635146e13bc27a856107ee28d44458a450336070c2b683ed032e21f21a9c6370c6a0c8c1a98a37118e0fdc445815381b610cc0a9422591a60d6c112814b1721089658c8b5d0c72043c06580dd01be1d6400d830105d600bc45582251181161626785848f9b232c46786fb1032227419b81470c6e18d451b84f507ee1f32231c49d078210b40e98bc906460cbc2314bd987fe12225ebc24b17a70f2c144443d887a072c1edc3db09112da61e5815e89d32da4274443f887e07322cac49d018e053437d859506ae07d453887cd83a6222a2d3c14b0195118e2d3810e887310dc1a58462818f1f3421c88b3068610e45eb88d30df61f34459804d0272206402b806709a6168444e8bd3111629d4067811f025203ec0408085018e1d625ebc8cf0df61f34459804d0272123c1e0881917ab015c1e4859e97a7034c0e880fe9743077c5d04bd180ae019a21cc4390f992f3e19f8491043910e637d8bcf113a233c09c849d0b2a2e1c0e881df1116234c21c84a306aa118a5e7c6fb1196227431b8635119e2ee44698bcf03a22f444454bb983be2ee25e8c81907ee28dc19488c701d629d25e7c6fb11962f3609c833909e92f2e2498bc983ea2f1e22c8bc58b0e148a5e1c08b00352ece0a2889c899301441d6857909911656293858d0a52153c26b8297176616525e0c14909e92eb61e4849d17592efe08d8bae977b02ac0d24bbb80b60a2a5dcc13b067e13d25dbc441064121f60d2887c976b029c0d14b73878e2dca5d9c29b052e22ac45c83c717630164145823b07a12ebe0fa8b8100cd2eb65c78593079d2eae22c8ba989c616aa26fc0ff09be019a5d3c0db06192e96091812f01892e8e05381a48a83150407f4ba1892607d25cfc0e3063d2e761e38288973703541998b9988560c325cbc51f0b51095612a831e972b09640234b9381d6110418f4b9185ee1d625c7c13b170f12740fa4b8388b211b41e74b8189ae14a227ac49f03ea13d410e4b7380b20a2253fc58d07a1164e29585929473035421582a7061516de10e85b589e216422d9c54b09a1137e46f84de8b6310ac18545af825e032a2d6c5870ac5140e51b8b5f00d113ae28184ea8b4f038c46345a5823a15ba2cfc067079e13642c94599843e0b6a2cac8b90b1f0164034457180fe0f840bd45698022024a25cc58708b90fde0f683f68957081c5c041fb83f612aa0a9c325097100d60a980348abf08ec53f455b97162e0a277c1e509dd14f61b28b868a5b09c42b844fd808613f20cdc1eb033512ee0d48b7286eb07ec51c41f786ca14f20b0c1e503ed057e0f5816082ab) (ReplayFast.packedGroup 6 0x93e01f824e913b0d6c0ae4253875e094a0d8c39d004a14bc0d88b67113911261e38339171d0f3e2b68449079d18fe6188c3487cf30c435483e70c7d2e9e1ee83d909112e060a28b80809f0ff45d34007809e001c0b74b81970201a212ec25d0525117e250845e990b0fec16d42ad855a0c82641c3a5091131de4418c76990312941bd4c7f828a2cb2221c14d06ae110c0874c7d879231ba59fc243047e2cfa63dc2f9018d31e60a281f498ef24540e788fe98eb051424e8bb103e931be24a8c6e98e70cac1538b5098c72e0403345978b2e11525ffc3c716592ebe02c8bae97770edc12f4b8f89362ffa5a9c11b05112a0624d84911261252609f8c6287970f2c5dd4407880e2a02155c201055518d61b48634928b25144ab82df1291251617a894495631a4c153869a8ab7156c5c582c7056e2ac22dbc49b0b6e0f3a2c9c59318d92cb65c385938b262cb25a0c2bb05862d424a2c2e3128916d624d85b487c30f845a082b916650f8615b82c516a501fe1f0807e94ff127453f8b8e92c331cc4b04c3f828206e46364c2398460bf461f4c7385fa1e42638c07b055d31be1d583d098db12740b04c3f85ea1dea594cc3f16521dea635c0bd15112ea62c98b86965b12741e749078fe60c0c393452d840a080c12344b9839e241a147c481051d09b60ee84b917510716094812f008e028a0cec19d0232071203ec26d00fa14b413c8275165923ce0eb88f289730d1c25c4c698e22078437548f783ba23da3f6c1d503ae1fb25cfc34d173d319e0ee81d711f1319602c805710b5318e0a081370d99318644f81ab11c11f9619387e498bf210c40981d7104523de0eb88f698bb31743b8407f80fe0aca410c821184f309c38781b70d69309e0d981b50d89208606386eb03721aba407c1b5035e203a381c1a710411b4e3698c270e1d1b4e36981b5035e1b9a369c703018d089e11381dd03be1b2a113c6d303b61bf2017c227005d0a3e14786fa987f0bf461f4c5d836e223a133c26704ea29ca62dc1d511f131660ea88f098af12640f94c5580ee023a629c1d30fb131461d1822e954b09ac5524c4f8652249a609c08918253136626823d0486282a626cb05047e283a625c1e112653096612889a98931c940f0878092531fb419489288fbf073c0ed81dd0fbd310e0dc81b50e99239e0da88e6988331041718c42901b076c0ee880c8fbb076c0e787dc988f1ea40ef881a988b076c0ee87bc9017076c0ee880a802311dc24086fb00220dea621c2e11225310649282f9121500461d1801094bb199432886530bea191424683e306d20fc452e4c3f85ee0bec4ab4c3d81aa04725e9c54f0a512ea609d81db03e52c4e0d980c6960f0d145d4459b892a0f941e0859b082d29765e9842d03b2168c22b448786ce28e421585570ae50b565898a5d160d08a6104820505a90046114822b175600442438105012530ee0e9842d18730f8c22b4c37827a1b3218fc34f063d30d64af83e71159258e4b183e7116930ce21580d51753115c5d480fc98630f8c1f580c6985f02140804c2d802a00440304c2b810a021c3e54b899712087260bc2fd05f6256a25bc01501be305a256c4b70959165e2c38596897312e42914c2988a2113457d4b3d81d603941594a818162069208acb4d150209ac59e41038aae148a080c101022a040a0c2c4910309309e37f81ab0dd530963be81b7125d308e3bf82f712552ca617b8b2898430fcc04c85a48a030f5c2804b4f84e20a22541c42f04a5295e03a8178947f000c046459b94ae166a1baca3f06e9295e2c683cc94a7295c1348a5294bb09ac52e479d96822d3c1358a8283f70e5c0fd418583ae06123cdc79b0f3930360a38c0c97af016c5eb4bd1828a2f4227ac14709e928e61968a38815b02b40d24b9183b22e425d0c13b1741118e0a6846284ab0d3c12a4371829e16021b6c36d06e130261c98c0884c70c3c1314c1f8006024a3acc4070eb106761f9819c983b087440c828a8b5b126c1e085ad1115121e243848106de02bc16d8c1b805604d260cc2f305ee1e2a60bc091021505ee1ed817a8bc7178c1c64c15827605140a086aa9827021c3984c1198220224042874a98231c9404387c2981f073c0e887c88f3b1e743cf879d05ca25920c7c167031d2ec61e380590a52149c26b854f0b1a2ec40344c0d80ae22ac51b44ef893e13ba29fc059078e0a2a192c325146d1316262853e94cb09fc15044e589ca2992605c015011930261208374836309040d844cf899e0832155c4a9055613b231ac6350511301e03a817a980b0a0c10945358a8a05ba267c535099e0142601c3270ef1300603a809096d3016c5b44bff827a16d62da821c97fb132c2604bfb893a0f1c0a28bf994fe05825fbc49b146e16d62da83d097eb12740f84a7f94fe149a5f9cbc508ad2fc603a808c97df01dc1574bbf89460d645af43d3868e013409c848f03be2efc1e94bed888203ac0e64beb886e0c62027c03f04e2013a0b7c03f075e05ba5f4c39d113905be138816e97cf09dc1064be588fa11d423042dd880e0b725b8c03f075e09c45b8816e97bf03a40e349df861e2dea403c305100d27465d084b30a41055e09d83d28017002c0ab459d8a5616724c8c49902c11f360f681ef0f9905f60be8991138e0ae44e8499182fa0b1415b89de8b3f0f042cf42bd93a2))) (q (q (ReplayFast.packedGroup 6 0x11f4190809716ae2b3c16e80190026005c18585e50baa17ac2f081e905ea179c5df83550bd2174c15e85bf078e0354125813900b218d2185c20504120b5c097820704521204149812908fa0c845ab8acf00320bf417b869d0d161a8c5df8355011e182434085cf010a01341258a2c859f10ac249845683430ff40d042ab81c2071a0fcc9990fbd06c60d88c0882a70f2430940fd8792188a04dc375007100d62e180350cca026c32b815317b20d541ac80fc82a7026c32b8bd9006a19945f586550c1a170c02b832306b217d409c80d500ce134c2d080fb0112189204dc6590b8618345ec8323181a170c01a86650412026c32a836d069e03f204dc5c30cb2051c30683c9064616dc04d8a37006a2fdc1c78b710ac228d40cd839d148a0ec42aa86650b7207e40a9826506b612bc2fa842f03ed054e184860d0cb2170c1b980350cca193c1af815306a6191207ec64f009a17d204dc5c3028e196424d860d0792015c01a86650b720064009801703f20c8c2db8a3717ee30742b08565071e0e6c51a854b0aaa237c5228b9d00d200f41d98271003a12bc1cc83c506b60d3c2bf85f50caa08041854035813617d41678bd9006a0d4432783c10cb100d632a83cf01fa195c24885c3028e08742b288df0ac2146451a860d00ae0b3c1558395089a0d8c04d84fd03d607e432c83c907820eec6068a4500d215b40cd801d004a00d425f8578879f03f432b809b0bea0c8c1938bba85572f6407e8657092213f42e18147043a158c2c384570aca163446f8561146a183402b82cf06c6026c2fa81eb0b72006400980170406082432c83c907820efc1dd8c0d148a0f441e7806903360e6401e839d07e20074012835109ca2f8432a8b350556131a167c2cf0cb10ba60a388ab04390b3e07e865705d20c8c16742e981fa195c04d85f5153a195419382cf8c1a0f245e385c281fb026c2fa80fd06ae2f6207ec64f0cb20f04101820907c1026e04d81390b85026e2ab80fd0cbe123427e8c2b09ce18340f583f105d2195c2ac85730a362e440b2857501a60b3c103820909ba141c329809b0142176c32086510caa0d2418c847d1769194630681eb01fa197c1f8848d09fa30ac27382e90cae15642ba855701a60b3c26e86510a0e06f4076844506662972328c2e90cae0a5c615455986d20a5c32845578aae04dc2ed855916ae194a2acc0fd0cbe1234273860d03d60fc410482070c8a084424386548aaf13f410482070c8a084432a80d501fa197c24683f10c1a07ac27383650aea0b3c26e8507090e194a283c097167113f61038209085a2ae2174c0fd05d2197a273c60d07921962174c2e90606194c5ab85da859f183402b85c281fb03f432b82df159e194a07ecc2b0cb22b3c32982cf0caa03f42e142cf86920c6c08f8c8081fb0ccc21580d506ca04e430680570792123c615826503d60814103820914720a9c24385590aae03f427385070a9a07641678a450a7e13f45a14c2b8c9e196430688b30b852fae1a5855c97b3080c103828500fa193a5e3c1470b6d2e2e102820906ce0da42f08aed0d092ce6102820905ad168e2d186a309361a9a2d1c495092e1a822aec20704122faa271c345066e181207ec203041215742aa84e30b4603f459c808117150fc6102820907e60fc432082dd0ca52eee54e8654960f02241f58b0696df0d3454e4b5980b209ac13b8b9d0a8e2d2a5abc20504122bb605482d695af053c6404acf87f608a255cc6450856084432a498f84120bcc17d82f905c2179c351898f0d212a76071831a94f70f042db499983be144a3efc5130fbe2662194c13d06522e224ffc27d041d271e615872f01121d5a4ddc3fd135f128421045718ae226bc0d681a9113526d63c081d70ed526be3ab81a70ef9268e1628a9c91f7078447d476595da0ae4578457190f61d940d988dc801706fc005815488cb15c4232498f8152258e1fd82d8861710bc1854181827a0ca410e400987aa060400444e58482139460445798af22f7246cc39d13450aa6012898e8403009c100821b09520aa411d48718f8209dc4ff887104862ae4012801d073a0e3c56c840f075a15f41eb803901822b3a438c2770f822b5a262c4c513391f5e1898bba8f830994109453180b204ec0f2836918da2fec2948c3d0a61177e0a78b588b3f0ff45d145318a4e1634294854f09ae12740a28b4b078e01641c7828900ce0ebc02483c516de094a289c7c10fbe1fb43eb42b3870e0aca169c36f17b1045e247859e80d70b4c117406580ca045c035409983d2026426e416783ae059a287cc3112c50e66327801a857b177c00d41ef83de2c4c3ca41ef836a06e43a7419d8ee623640d4889083270e5c1c9839916ad063e15b82c514f5030e06189af017626d40c981ed03de063c4dd817f10e1063e29889ba818707b40f780c30f9a0af44e3416d82820514360415b87620f12004c39d03260eb42bb8b67019a056c004816c82cf06ac0b3842d091a0f940ce850f0b46063c1618456833b144c28c819c821b038c0a6834d02190c2e196830a844b015c1124bb781522de2220c457178a315a0e5c0eb0882072a2d5c5ab0a5607d22ccc3fb0b312e3e16282c10572272c18789c8939b2f1c0f9424f858a2732108c0eb176d0836010824f0422083220cc3fb0831093e1b48365049d085e1b48367042d) (ReplayFast.packedGroup 6 0xf3e25184388733119c258438b87922cb21c4c1e1160d0e160698b0686db02a4642435f80b22e021acc33917810d4619b8bc0866b0514636432d828a2ffa190c33709e90c6e19982ce86331174234845a85bb25643f9833312990afe2498bf303e10af616282b916610ad616082bf056a2cd215dc1d9113d0a9e09e813b02721c32114c49d17f1082619a84ee840f0d5456b420583ca03544e8420387fa069204dc01f013507a6214842706fd063e1e38c6e83032cdc533826f165503f63ce8a77165e09c45354097895a00e2047c14118d900d602c84e48033153c28f824b16a62e6200bc0d90b61004e00b801316ae2b3c16e4017840a082400982d70242025c114847506f60d7a009c0970026060456b80fd002e0064352401781fa025c009818115ae005c3028035040608242ae8699054e0cb459882c516a1006604b801303022b5c00b801909c6024c0474181806a005c0098097040e08241cc8181029e0dec5bf8299053611cc18c835105c61a020c0c0fd07e200d207ec2df006b005c3008013012e081c10484d30d22053c1bd80351902122c23984a302761a5418c86970d1e077c1a283e3168230ca047c097040608245578aa305762cc200bc017012e2e540c78097172a0b7c170842e802f004c00b82df012e2a7410482e30d461a745bf86a907ce31ca00bc013012e080c10481e90d222dfc22184bf0d2d004e04b838b07120e1407e80130bc61a4400b8b950641005e009860107120e141c585e3012e00641018209011e02145578aa3056a2a82009c09700320f3c0c084af06b2023c252829906f6047c14d831b05ca006400980170bca17841b682bc879f060404b8b95095d0e6617082e30ce10db61038209054e092c1cc82c715550c8617e869486171d9416282b715e9063e296818e82a7052c2828108812f054c04b42dd85ee146a0f4c2f50d29063e4c7866681fb0dcc1c58389070a12bc17b85e2812f125c04b82cb06da03b400c82030412024c2ad4097812e2d5c0c7409787160e241c28097159e178c17d86670b921a4c273829b05321804268867a812f025c34a85eb0616170c07e83ce812f0e2c00c8013002e0e241c28205040e082417e82f90bc6177411482d705ba0fb423e8481025204bc0f485e906420a4c24a829b0b7e17942f08b8b057a092c02c83c7173a1534238842b012e17b21afcacf16ae0d7c3514497931e10be296866887e30b8c35143e1893a0f420a9c2df02a50e661018205040e08241f8435985ca0b842ee435186a217fc34485a10d190d461a885cb0b9a174412583c107310d461a8824b07320d6402686070782182a1acc205040e082453682cd14dd0d46301869f0b721a6a0c0c2e3085d054e27e8acf16ae0d4407e815306b20f3a0a9c15305fa0bd42f341538d460bdc2f540fd840a08a4240820704120b5c0978293025211f419082dd03d20fb45ab8acf01da0f840a984970b46141c351869d0d521a9c07e8363085615bc27881808a0f04dc1028207052607a418186990d0e1a84352836501aa0f1c2158c2100b6187224bc5e70bd617942f08b8b0bda125c21581810bd2234c2b0415396ae0064009801702a6141c15e415385ba054c283c29b0a0d054e09b820504521204103820905ae04bc149812908fa0c840f48acf0d0219f433c868306ca0354246842b0cfe17140a9805918410f865ab80190026005c1f083550ae60af21f0cb57159e155a1a8c4fd04ca0d44102820905ae04a4103822908fa0c845ab8acf0ab10d4613284fd16ae080c10483510b82171c2f483e10bd9171e56785c38406082417e86a907c21a9a2e0cb57177e15cc2e9435186a213f22dcc8b30c2d16862e388b30c2915ce102820905ae04a4103822908fa0c8418583608ab30d742abc30b0bce146e17a85ea8a0f2b3c28382fd05f619c2283cb57159e17ac17c85dc89fb134c348818f831e1804273cbbf0d2e0d5c33d820304120f8434944d189a21a120c7c4d30d22139c3338693031e19ec1aa82970d2e1724342848f02722ec45d0803489cf1a4c2e4829b0cf6134414c868489a304e402683c700b2045c033869709a22fac2a5868f09cb092c5ce44d385e614b433344bf8d260f8433d44af85be0b942f3436d8406081c104836d177e0d545f585fd0c060b8415385f70532170430385ff006a092c24e8b2716b229ba1b6c203040e08241b6860b16de0d5c170869f0d0619dc15382990d1a092c5938a6f04ee0e621b6c36d095e17f4170829b0bed12be01a8357095e2dbc31781dd14bd12be1f5862e879f18241ab868086db0db4132820704120f3c1b08211006a074c2f743cf879e080c10482e107c219ba1e7cb6f0406082414c83cf095e1a6c1f0c3c107c112be101820904961a2415383c114f209ac59943cf8406081c104839907822ac45378277164d0e66102820704122d1c1668b4486db0db41cc826b079d063e0c7804d0b91063e1018209031e298c15c8a6a885f0b942f5432981aa0ca21f8cb27059a2c8a1e7c203040a082458183b3859a2bfa1ccc205041229541668a5886eb0134606436d840a081c1048b0b059a2c3a1afc2fd0bcd0d665ab82fd0032004c00b85d306ae0af21a8c20916ae006410180ed011e156a16ec20504122d5c56782dd0baa0bf43214097840a082416b812f040e08a424082930252)) (q (ReplayFast.packedGroup 6 0xf763a4875b03a61d2a0e4c5d3113101fe5f6807f03910af615e8b3b056e2d420e4c1c9038e0f7459e426b966e29f41358b4880f3295c03c80c4844b07ac1124065809a019208bc3c7022d098623e8481090a09822b9c5cf0ae517d61358277169917be06387510372224a2f6c813108206dc39c45eb98c224ca2f4c957036a243a2f3c503018e22640d788788a3723a40d3892486df049c09a836f00ba006a281c503034e06d44754405880a2e8a21ec51b018e21d40d7888e871b10f41c645c380ea05ea258c4b10ab9113e22789f3047a27ba227c23f0486299a13acbdb04ea1dc40d488d6815f30a457e844f15f100be057802e89c725b44be844d12f5017e2718c430b86031a017c05f005d089e1138c690d990fee1dc83fa89c73174489412f825e138a2f2c5e50b7f179c2df877a8bcf06dc0d9892a8bcb031c44c81b90ea916fe0da879e85cf1e8417f87a6826704cc2df830105ce1dda1e5c78d07961cf22f1c96105ee0bd43ca42eb85d6031a2f0c0c705ea0bf43aa45af8486284a092c1250262032a091c1230b5d10961638a8b05922bc2189c31308490e3621f838c858f0b141638a928a8f2d2c2a3853e8bbb0bf406345db863a044c0e545d591e6247a2e9c88703a623322e8c1cf03ba24021dcc3b9122a07843f045cf927a24240ef87ee877307740ed87f8845b0ee41164327922a243c193890c8b9b23d40eb892c8b97220c63b88ac885f0d04217455798ca2e022a6c089010e1ca21dcc425049904860948120876f12041dc400380060242187c54d0aae09c413b8a9e84bf0c3c12f43b5870e097a187c3b5076d0abe18782ae8b9306e458945c5930609dc4dc449189222bbc1198af2892308dc11e8aea88af11b45e5443b86720cdc3fc43e183be23c21c2c12502110df6202845282430484084436583ae0e12197c49107c1081609d820480f304c403c406b865e115a016c02d00d5039e21d80e6840b0d94102420186fa0802246c48d0b8a07740ef87c8834702ac0d145c798961faa201c403121a1f8431c89148b8b22640f087e6891b202449681db1199110624684408b8706cc3c4451b8a36069c47342cd859a170c3aa81a70ec5170e0d681b310f109d65ed81a703661d7a0eac2750b8622640ea88f48b87303c0ed888684eb1f9c60787da84df09bc13a439f89262732080c39f0201170624683e5082d16fe3bd82ef124516e60ea88d48b63316c06342bb857622021f6c3ed11f516b60e888fe88f311e44f8826913e911e613b826b14450fee3e2888f03be22b2169c3fb135d09861698478808b011413045a388560afa271c129008e02aa16ec2dd09c60ce43fc422f805a02a411745a194a609c4580458395ce292c13b8ade8ae724e449e87ef067e24e45e0890885a30b4423c44e58fd61f0c0d587d0877311f41dc4465867e1f921dcc3b9080901e603c84e48807245444783e5122501c62328070859b2264166877a85a70b4c201838c8a07140c495455d8dd61abc0d686e68ab3243c01b877a8287050c35a407b80f62dd22abcaa5155915365158a3104d228b2296c24d04551016202840107190ede1db8478826704cc487451b91ae06ac48940bf818202fa208c411082a104c58f441195d2103c572400988220e4400444a1894211f44d740bf817e27e2283cc6b1405128625084608a0b141435780890d55141604280870d95140e0d588da89fb06bc06344e7808e006a272c3db02f1138e19f83270fe103a607480e581ca006a20cc34508310c661f183450631134e0a78baa89a30e445b04497802a0242093c127092d0936093824c8993049c51f44bf824e31c20bdc12702f512260938ba68907049c60f43db824e0f6a03dc12700f510f6093843c8007049c0014479824e122209ac127026910662468c3884eb288450a827513e10dbe093849704550dae252841885d70bd417188bc8267242c1758770824f04cc23c836b06de049c24180cb08390a0e141820e89631ac40d386b4859b06a446d4029859a00a2223c4470ff112be0118096883b10743cd44ad83de24743b981b7112111661ab8b94888f314c3f0426d836a0f941e0826c88170bd417b874287af044c10843c58a4e163424783c917722f5420583d086eb015c22c4099828e015c24d8363079215442a5850b09b215842c48a4502c601a4033821d17aa0f44012801d04f20ec41c78243078a15fc2c184f916ce0f5c2668bdd17d200e45f080d301310cf619e837488170efc1e481470676015c24d836303d614a429084f109ae28d410e806900ce29140b18447003a090c01e839d0ada102c2644497805a306a245c04d0a8111c624783e5036a11545e28bf488bb017c00d4385885a0e1222cc1470a05115e24783c108b10e8e0348067004e007401f803917fa014219dc33b14f509361d18c828027004c126445380262ef20acc01302b1071600981c4886f004c5e140ab802602aa051c0130145006e009801a871b004c1c64019865e0f1c1e0848f085600642d4845287c30fac19b845684e7123c139431b83be0c6a15ec2c105790c7e1e483e0841b09ac1064011829e0042035c3a500d50ab621b831e82db05240b640e781ce0ab222dc49f150110e612289fe84db124c136428f827a2e22008c28f002110be2498c3a87e30cec2d643ed839e1fb21f3ca350335) (ReplayFast.packedGroup 6 0xc5c1a683230886238c4a188fd047e069c452423f9296074c2158713028a08fc1cf4137862e0d341918bbf16b618fc21e828105c6252c38988a5128605140ee81368503031c4a8871712be07740a2849303e62f14167417784ee0e12082cbef174a0a02015c2db15da0af45db40098152052c5bc800901160414015845d056605dc1c18b7a862f0bac20f8c4085d7052c2c042d9891e165216bc29b16ed0316376888f11522ebc451400980120312158c00905610ace004836e845b0024116407b801201ea12fc00904bd0aa6004852c824f0024093424d80120932144c00909910a0600484be82f700240bd42618012120a105c00907b504d6004813483f705141e380590bfe0cd2001c0091336018400141ed8e9e069c3b041cd8a3606720d8c0ed012a068c287801e834703b4042854d0e9d05c60b881a28327311c409417d801211d423e8481039a170a0adca9902b62a6c4d18a9515120e3c4fc82451452030454b801d0c15056e4d18b77152904c6098815b10e6077c43f415b83c2076c47041318fa21efc0ee87d4824b07ac2b74069841601a2002c39d000900260928b77001104b61758b19100e1cb2092c125090a0024122813105b611ec096829b083904b6109800881e703cc4a4860481870a0410940bb872613aa004c12d02fa030c05d89891302262c4b382410012260a096c0c30042064c23d847f08c204b413b815b12d6138c1d8826103f5056e13b802103da056c4d489e7137e11342c280ed0575056e13b8021017630240d88533136601444d2412d832611ec23f8461017607b44f189eb12f627044d58241007a0aec076812d099e1f344d880090b89037613883c2819b037418b82b31641002e22683950762056c2bf84f9019a0f5400541638792058a134c39b046e0eb212ec25d04e209a43e08a6684bb29cc3e085a080bb017412e41438baa0dcc0a1422b829217da0fbc5d10c0104de215844081f7069c38040f580b2035412580fb09b6152c2aa828908da07da079c137027204ec35a40f181ea03cc52680f1151905de16c82d7074a08aa00fc01f02ee2a9c55a839713f62a1455982111525007e0bb8aa7003e27ea11fc947126a0f044a5417793f605dc55a42118486236426182a882ef2acc5198a9302ee2aa4064841f0486105406082450f1105de1c7801d082a03042af411384fa084a073c11302ee084407341c787da0f720bfc23f072e026a070c0e1038d05ae0bf8189097502be0578ae915c6112c5734005800a2fa206bc43102d6035a095c0c710fe06bc44f40e183da047c09580e1090515ee279814b1719147649e890903ba2282279cb5b099b03840ba81c687e72d94463426784ce2af2074c0e914e90ede24e81e5035e0fcc5e78334825f04bc1db81a48977292450084bb10e22b7225dcac5003a2b5456e84bb15b20e5c0288533099912ee56e8ac515aa2b4c56d8abb099612ea266cc0915b5132e1188b7689770e3c00e839d004a119c1d6840900a21304279803909762fa2028c03d16c6132c0284467807a15dc2be857b09f21334028c46717ba01440ec815a89ff2cfc512823d1439078e27f851d03c50d4e3118617177e22740ae8be5064626bc2f08c230bc6160c0e7835309de240c17e876c8c47188c25087468bdb0a3412345ad8b5a17b40da81b30e8518965ae81a48c4726ec5df861d880e1e6a30bc89d04250e161cb84ce825b04b41c244178932105a2c2cbe10b0a056a303c3c70c0d0c76089831d10f910de21b879a8c2b123c1e08b4a8c0f016409f81b9187e17fe2c9852909ae153c5a7806682ab0ec40aa44cf8042133a2facba9063d146e0d681b310ed11e61a68b5e861f031c170851a85a3251417982d0846708fc1198a1e81f704e402680fa84df09bc50b42eb920e1fda16ac5e705d60bd42ff40fd81fa0b540c5830e862317d40ed831084d711e43034267804a280a0c0c26b04ce0602309c03f04a5183619c828e8beb31643f044fd834e06d4476431589fa21ea022c315008916862fa827116550b562d082d48c1710542af4609803a265a0b6cc4f0fd5050e0b681428bab05b4304813f0e1917462e885d48c1305b40a1877a88cb119449446079436285413889ee8287051c0a14605982a1c92301c1a911c117f62fe889881cb071c5ef80e48913122406344df83920bdc1f644718272137a1ffc1dd08e10af61ff8b7a81eb03cc07b80f5144d004e009810e81e72a2457180f3149505d603a8a57057a05d22d6c5ad018d180645a889103a622122ffc2df0a3517f60a386ea8bef051c61b45cf95f6103c57b45ad8bda06e439a44898f8606e43904447913606e43ab40df8a26031a023c0df008d0f5e245852880e701cc088417787ae05da0b9c173088d0ac624482b0812305341ab8a7080e70244039810e8807100c447444797be068a148c291048d0f8622385ad07c206f40ec84468b8f24444ae81df0fe9144e40685c687db26d40e781dd0edd0aee15d851303f20fb215dc1f90576144a2b7c3c90add117602e845c8623073c3ec42d185f20b844b24261818608fc11e8976820f098416c40c5820e0312073c0e702e9041e083810502690ac65bd831105a20ac2273c22305220a3427343df85ea031a15ec3df118d0ac624482b0856b0ad415e45ad8b5a24520e4c1c90b9b17340ee81cf1209)))) (q (q (ReplayFast.packedGroup 6 0x2965f6835c8147002c0a9408b80162df203cc0c718ce031c25c8932805723dc015405d849e0692005c41f001500ae44d81d31111003e09585eb034e06d4477400b8012052c2c0802b05aa00ac005800f149d00ae0458b8502f62e8a007c00f0016294451e81750556292c5f18a468017003c03c80ed0166028c109826502ea0aac052800b159a2b1c561844d030600aa005c00b14122ba402e84ba8017002c5018ae50c122b82005c395001611344fe801d0b0902965658afd15a22b9c0c181bf18622232051c14b00f2160412380ca8017060c005407982961604065800f0012129c2d380790442028c0528129038a230410984aa80f3029c052814b045e31441268079038a03941898b5c819700241684013851a0a12007c00f0012052c2c082d0801f052c26a800f0196185c123808b0012052c00981c509ce299200ac01502e101e6105807881eb0cc407a4173880205ca154c3c106820a7622b8b2c850713541c64127824e1e5c3b98283053a1ae409387970ee60c843c8416582ca072a14ec1270f2e0a040b0877303be08da149c3ef01990a063b986b901da0a043c981270f2e123c0a2873d00ae1d3c0ee8c790a52135c2a782930f1a0f2c1d18b7285270a0414c878285031dcc35c81450f26049c3cb873d050217d4141c1dd0e9d0a063c983ab0f2a0dac170878e84fb090c27d41278ee60d4c0b0874f03b608da022c28d053a01143eb837906ee049c154427387820b6207dc0fb0e1109be0ee835084d30fdc51b4263984a17243ab81b50f45019e1e4805704e6019c26b8591063e0f4424a8932849f2e142008c06847f08fc127425f84be203c38180c684bf207440981ab1081093e46e889b035624ba11fc4fd062907b609d81450d9507361e28c78833b06740e681ec847b1cc40d987ea846f058404a81a302b508d61fe84528467124c2d582ce845b0f0424783e50466166c1e6846b045908ce1f2846f08da165c2e0422d94821152112c095010a03c210cc22b054e1f9a0bdc47508fa1204463817a830f06240c3801e842f09f412341098ece05340844211980a2bec16180f181e20b1c6028a8a81e32a44547838f144e27dc00e8a27151a09e454480f108a21614543410187021012043c34702022e82042c087010a1c9a0c0c1b71241058610c816105c61ff20b0c21902c21fbc10b821906e21ca40b083050fdd058610c81610ffe0844181872882c31f8c1088c150432126439481b902c2149c2c685290a9e1b3c14c87fb00b20b2c2fc85fb100208941e38b4b173a2fec29f803b075e0e9c1d48215047600fc3ac853b0a721f4c2a2837f15060602112c6cf100212741af87fa8433107c401421785fe1ffa108c7e3042e0844401421786e20bd43ff421190020dc405486cf06da08543ff82110ff6166417987ee8423051424e8059078e14fc2a38c1d0aa214ac63c845105a62012042c08501121d32043c085010e1f1203dc07b0ab5083624c803a824b1cc439281b50e41003e00781591335001e00381248303001c1db4179800e08920bbc0070b490476003811c82df001c2594137800e1372087c0070ae90336003856c818710ec4ac83450fe501f620d83fd02f100862b480091335001e03e800700423014160898680fb001c03e8984800f001c010810f01860b145bb89ca8187030c0038021026e0b140bb828300ee05bc4e2827f13be0334157838707b2098c37d849682df0da41d7827102de14dc2bf84b5137905de16282c916ee264a09bc283058a0ae44e4410f85820082061c07d139e001c01082c105062782003c007018601f44e740c38462008412289d5021e2792003c231004204dc12282b90582001c60289dc800f0da416080c302ee001c0b785450aa5030e1b4897112f225d410b80c30a7614d44b9400785820b241ca836906ce0d8c00e817702de2dc4003854307c614e41838031043226541ca836906ce0d8c138816f16e214dc1f183070166131c62a80ed12d105de602811313b104de010824f00420b144b78021003a0e544db8211133d043e10b8391081e086c2bb8268819b0a345c789df04fe0ed203ec2c5004327b408780cd026e276c21c89d3131a008403e853304ee0e5c4d68051138504de087813713a60e5c106898c826f03341228b76821f27a4118897f0482043a066c9d7019a08c44f48235021f2ddc4e940cd92fe26341b48367004e086410d852f0a76151400e816f13b601f408989d280fb0e5c5f3402d866a2f4c29f4009888600240a5821300fa118c14c80cb038a091c016825e80fb052c26a8377021d017600e89a080770514631402b913e234440d88b90df90026221820f0886002414f802b051a2b5c5df803b089e13fc2878181047a090c137403b829600241bd847308860a7c015828d173e2b5c5df8b5b087a01f449e89090a3a24dc287832b0b4500ae0048b7d00122f24221814b053e0dec23b820f056a022c22e829302962fbc066805d014604d2004c34d007602a4004802a807700ec0644105820a08f4119403b89e600ea082c105047208dc50c41058b5e2c9201dc443041e00ec1a68bbf0296032c5ad80a506ee08b4248841f05f20c3a01dc23f026e2efc2bd84a502960d34082844301da032c10780a50b96028c116803b02ee0adc1d94177962e2c0c0bb8a58847f2efc09b804f0af6) (q (ReplayFast.packedGroup 6 0xef40b78041001a2fb406c895281b71c6404e80db0ff208144a08a4b0186256438c804d028d036e06189590122083c2c1893c81971c6404e8915066a14a447f85cb01961fe438c809d066a14840f280c312b2292c231806312a6036c0b74147852e24f2061c0c31831032e27080d303c6032a061c14706460dcc04580c2828f028c04e849b0e32051c33a8673122a2f041f08219109906661d5822c815702ac0cf415182a20a220c1c115019105e639c80a30f5d055624f82b6824705e42f782ab0ee903de07b8a05180a281c1608a08822f09c430940f7858a2822057cc05022e007405781230f82090c00e838f01ee060c57d8ac908ce134207bc01d071e03dc2c282c11599048e1c78abf01ee09e42c28ab6822f30140d4401195ae1294642801112c504560a781230012098207cc1990229026620f891d01320b8c48b40d785fa049a04cc41f00d2247417e8371024d01a603488368107020c07c4069923201a417b812680d302cc48d83c90e16015c48c849b028e192c3268099054a08c40518069043a0ba45fb8bc70ac20e3c51a8519148a066c1ce80250079026648d870b12320dd4191808b00d101461e480570936051c29f8c1d067e026201ec3b1007a007401c8097097a130427c84ed00a2035c0aa406982c20ce448c403580d200d444c40698dd609743e181391136094c1e3805909360bd419c8c1d05ee0b7c06382150e960db444a403580d2094c1438117113e0a6c1e78034822f01a4375825d0f8604e4129889b05362244026811680d3088444f888f0dd609743e181391136094c1e3806916da164426b854f0b1e08e429f40699136088444f848f111e1bac12e87c30272094c02c824300d10886447825d0f86094c44d84a1018e0eac110844911310886375888f0942031c129889b092a0eac135805905ae0d541428249044109ae211825284bb028c3a5825d05ee226212ec253050e09ac01a845904b909ae1a68b9504bb028c2ee874a84a7224c12e82530532226c44c85fd10260f2413b8891067609aa13bc29504a509ae250889e84a7226c44784a104ee028c12986eb01461f0c250889f11360a5c135889084ef223c17d874a84bb224c063825d04ee1d2c181889884ef224c14c827684bb09dc14c889901461f0c12e82951121097644d825d0dd509de06382f9111d09ae4598812806b2244375889b112e224c01a854b0b1209ac30a889e84d71bac44b889b1122224c01a854b0ac20c9444c855109b22efc08e87c284bb0cf4409411780b2045a129c8130f862264375889f111615942c6833f093609f41ba424d88de08a20d1c1a302c109161a1848a84671abc1aa834b024e1d4c08e85b317ad08ae3be877b0d6a1ce42eb85d90ed6126c10cc3f70439081e2ac870c823b04e408e420583f614c2043c1df010d038606e80e083cf1bdc0ee871c8333090c135419783d6065c0cc824c83532ba41608ae282ff0a9c115817f0431055e41081568307173c20a841316a906062ae84b1036606a437f413783d6015c09b417f828a1b420bcc5ef03660602089c75101121caa065c1e70565028605080cb180a282a06ecb6b00163002065c2c51421028650682c11421027e0518352813b02743c380cb013e0dac1728946813b032c04f80090fea1c5456b8911014225742e38ba10a5204a449d829706920272050c0cb00121fd438a8139013e2b5c103834b1276253c02680d505a6251c02788e5014205e442440cb92aa032c04f81831221027e4ad809f01ba256c1718371128d037617a895481970bdc3c3409f982e1e1a04ec94f0fea0ccc21580d5127e1114335866d009e1c54472813900b2171c2388049009624440658233040a2f2c1f4809f013a0e6406e410b868a30ba084c081016a042a01fc03f15c9030614c8108807f05fc014815b180a0b0c58d4029941e296c00e8b1d158200940898b1104ba00fc0bf80c104ee08c41228039161a12f41d08029043614dc0ff8b1504a60b2c1848bee84ef2ddc0bfcb1d022609745078ac1004a05fc5824113941e2c74560802514b6044c582827702ff03040bf419586b604420c1c955115206543fa857b0306172c1a8895c832b25540ed8358823b013413d410b80c6042c067811c82ef124c0a281f50a52153c26b83c7175e0cb42c7853f14fe012c1df855e821f015c08781770a1606540cd4003892e000a15bc24317010ad6191808a8567034c08e420187c6233a0c9cc450325011611880450209045612e811483fb0f0414e4017875e0e6c0fe838f09da009c0fe85370952080400b825281ff092c07f4153807a054c2bc42b196e6206451b42af8bca098c09285ad067a2082155c1b50f310a064448433118906060c085ee84e7300c3c0424f972e0b3a11ec23d0e4a069c391423d836606a43e84125891204940db823c849b04742848162845f105c2ce899084170f1c1054221878e159c5ce420b892a0f420f1c06301f1071656b829706c106fe234846d07a106965bf809481770e7405d418394d205c65b2845e82af025428280f082a70f040f18154805308e4262802881ff035402680ff02ae136c23485550619019e09c804d00cd052e0048280817f02fc283412b8652249a094c3470915004600882b0820704e4026827281cb05141ff846d0b25032e5d08103173500360cd800d02bd) (ReplayFast.packedGroup 6 0xcc00d8145003222dc01682a9115d006601880c7092600cc07680110462006c0a2805900320cb45d78c79078214a429384d70a9e16342c78b9d0a7e082c00e8027074625a41cd84c70436269a00cc00700220064034c29b1161006601984930036051400380090062031c22381f30a46161c1328019085e2222018c4930066001c004801100360514252829b08f22e541918067006222c4462824b009e15c40f985290a3e006414040318812006c0a28007053a00c41e0804f0339019e00d8145116e07f44574033800e002400f8033116e22ec01688af0782107c00d88b7028a048c2c983c9102900ce00380090022007c019875b007b00f402ec29b116900f6003801f11a2006c30381fb018e06b4027887e806700b40e9801b000e002400f8019038e22240fb8607005500661f980188063006c0088231066a07ec5fd862b0c5a005c09340198036001c00480c7006200640fd80d68033031c00380090b9212b41f1801908c61d4a018c007001217743ab402d80220a6c0034011802200ae20f80c6802f01641e3849d028a079429485210a4e135c2a7858d0b1e0a2c5a5803107360efc1dd858b075a109c2bb80cd04360fd40ff4011803600440a28007003e00ac01982f90c4e228c1e38059005a02cc00487c507f62e841e98a7f065a0314294804b0092135c28f854f0b1e2e74145899d097a14dc00b8333022d00b600d802b05f2228c00883c70c4e18a40198409093a05140f2805f0e9a0cd41af8229005a164c29083a9074e0eec178823b0a7207a4149837e8067001c00f800d060a0bb43ad8371118500ae204801b0022001c00f802b001a0c141d5875b00121f3c019819300ce0a5c45a4033800e007c0158011003600341d581450bea206a015c2f90022006c003802b00121f141e98297114100ae17e874c8023004463d809c8023001c04e802b00220b8445f402b813a0bec3ab401b800e006c015836b05ca1bca015c0070d5e00ac1b886f28057001c00d801f0d5e00241138ad7006a00cc37c86fd00560d2415486ee8057006c00386af009e1b9c1fc80090d9600d40f286f9003e1bf424786f5038a121c1e386f08037006c063800706e20b8c379401b8bba1aba003c01b07be00ac00386d4805700f4250802b003600d400384f51036074c1f98810807b00f43d48007800e00ae00d82f5018e0bdc19b8323007a05c43e7808b0eb5001e015803d003600d40a484ef1782001c365805d09421bf40e983f30dd1017605188208083028c41080a70301001e2868561146a13c42b583c90b6e16d424d8c0d06ea29140cd801d02a607040e18137000e010405b840d0376145c5f4403d80360ce401e80c700ba006c09e802b0a1a03b401a8bc117721284113863d0c760fdc0fc405d807a031c250801b10362ee401a403d85ea006a015c03500560f7c00d402b807a1d5c00d802b17820c8c19b817111a100ae25088d103be00ac2bd87ca807b0bdc00dc03d11921bdc01a805d0eaa1794166807b00d206e40d683fd046202b440b8005094210840e48b09002a006a053c2030342037409040058792051424e81f5071617d4290838f000a0f9a044cbe51745021626a8a7480bb00f420f85e70192029c080805d174611d42408282807b021401e8755083e177201ec089046203dc46486310c661bdc059800b083e1f240638495006a0cd429485210a4e135c51a85190b1a205c1e4831f1172066c5e88bd507520e9c012804d00790226453841f018e1bdc4648035066a149c2c68c7d102d021607880f7019202f43aa407b902e1bdc45388c9006a0c1406384a1006e04fc12888df0a4e01ec5c34069806a232437b813f016603dc2f2806911be149c5c384a100f712341f985d280d300d437b8251102d019600f85df001d01560a680e1171900ce0f6814500121aba00fc065006601a40ae8355083e015407884ad00d200cc02a80f102ba107c1918bbf003e031c0ab812504c601ec24e81db07ae31e203dc06900be0bec3bf401f80d200cc00f8055883e2efc02a82f9010900ce034815d06960d541918bbf0532107c0ab8033046e056c02a8c1100f6022409280ff024500ce0348bbf02ae0a640ae834b06aa00cc063805501e212b4092812303b603d4493403380d22efc0ab829902ba0d2c1aa803301e212b4092812301ea022401a81b70ef102260da81b90ea500ce5df8157053205740198c1100f6049409181b5037208cc2d6407b938e03dc0fd80bd022501a60ae84a308c210d41aa821306f22e945d5807a80cb2efc08a809480ab304c063405380a601541a780650fd6022c6114065925e014c495849b006a019406780eb0b620224306406580aa24bc029892b0e1e0ab412a824912420ce4158405580a624ac387892f00d213dc3f5833d1081014e5f688f9125e1c3c029891d08c61fac08189330696013401a834301120694517405380a61dfc14d82fb1225014e497870f00121fac09c83cf1266123c5f688f906ca031a020c3c900ae07ac0cb810e803f03c4209801e80670d540d1401181520044269400d8186256400681830f15000602680650076014c02a8001012d00360068915036622b2006c719027e03dc05e80b9019606f4019809d122a0cd4293858d0a4228d424e81e50186256433a867301b60fec048884d127a0f2402b88b917aa))) (q (q (ReplayFast.packedGroup 6 0x1ec42ef87ab02ce026c035805880470024000801f0326001c00d80230076216400f86e5010e0a5c42f829b18ea003201dc01f0dca021c24e81b503e209142944023810e12740048001003e064c003801b036a07c429185870a4a145413683e50636008c42885df103e059c04d8371109e059431b4023810e12740da81f10a4e163414b80230dba063c14d86da8047021c24e81b503e20f9414b852909ae1494288852103ca00cc14d860f0c2221145d7858f0076010a00dc01f083e021c37187bb10de0f4c42b81770035000620f80010017219c005808a80030bd4003800905f206d40bf8087093a079436f861b0c32211c3db833503b6149429085110002214c011886907ca00ec14a885b0aae2ebc021c049009600b40c8403b82360f940da83350a4a14440ed849d007603bc0c84001866a14a426b849d000203440214023888a00243db800705f2211c36f81b5010e008c08c820500dd008e00380090f6e076c17c8847014211140da80870dbe186430d817f004601be14a885a80470cd429285110a42076c0f28baf040a0124025802d00460634037809680870cd429484d709c2076c24e804d01060002004c0b1083e0024021809f011621a2021c009083e01d417580428163001c20f80870b5a00443a1840b0e7e007c3a280330e7602c40a583c101c902c620f840b05361cfa019c145006501ae043849d18f2148c2c381450f7a0f04035829d0f6a072c191831c80f70bd403d4087810e21b400f886505ea107c4354087810e1d0420f82fd10d5021e05880a3010e1ee442a829b016902c604e80b106e20b8443140b1888a02c43dc80b597722192058c57b001202ac43240878dc2032405180810f720134043403387560f940da8032815702ac04d884301621ef405182f70e8902c637281d1179902ae055809b016a02c43d78185000d02c619b80b0816b1b645dc86c8815702ac17b80a3002102ae04d80ab107e074c1a840ab81360cdc51b85630b0e02ac058c1d309e902b617b87388157026c216800718be0cba045c2f5011502a614b88448137026c41882f5105a02a43d680090e6e20bc36b8823060a209405588270c0e0a6441440ab813620c417a882d01521eb40048737060a0a6c41240a98dae20bc054883310460f4c41381df013620c417a882d052e0a6c4148c75104902a604d8831003e0bd4416409b81521284419809b000d02a600f883301561eb405480068157208c41786d703be0f4c41380ab104a31d414b882881571b5c417882307a60a6c41340a98152026c25088328153208c417801f094a0024419873703ba232c1f585230b0e233c23c882a813720b41378822811701d4437407b8942002e03d884100161eec19c84f503b6001a005c8410816002c0ca885704122d6c12f407580ea01ee17a86e280eb0bd403a88410816001c0ee82b509e901d603a82f50f7501d65dc82f5108101c631c883a80db0a6442f40698e8a1c7c1e9812680cf0abc256406580ea05d40bd862480c70f040064061836604ca02ec6e503ba1b6202dc1e70e19010e43382e310c100f61c7809a806b0284121803e806709341174017802e2fea018c327060209ca00cc48f07820d1c00c402d80c605bc05a806d095d00ae2ef8bf1181602aa013c03f04822ddc56f40138546004c1524021806e1dfc63a879880370a5c42e4019825216442d48b828023004435580190d7e035436186b501e6127400d801f0d8e10ac1c480068037006c3604019800e004435580190d8e078400d86c10d861ab41e483090b7616f435a80f317422eb42fa85290a420efc1e083bb0a9e28d428c812706920a5c35d805b16d22ecc1248043172613a435981691721006e00c86c700221aac5dc86b48033007c36084a10035004601084a10d8e004400c402180221b0400dc2f50d89004600f86c7000e1ad40ee80210036009c1f580110d7e0cac15f8071030100461a6801f0d8e2e540084021803e1b1c216801b0d650046362802700361acc00886c3000e20840b386b100420a6414b86b70332049a010c0e3029a02c409a834d021a12dc0108060804f1af400d86b300221ad400383eb004e118c35f40278656093c29e401b80221b0c35683c9003202440938bed14861afa00cc0110d6a0d4436040118d6a0774003c035000e004400c829b00590066015849d0036009c00c8007003e0cd463c85c9035a013c098402d8056009c00c801b083e031c01881610c0e00b2018c52909ae00c4013841f003600ac0598007003e0f4c0d84031800e007c00c801b0f9e22d40268bd1103500b600c80110066001a015c0270032006c003801f11a21f2c0ef802b0a5200b427088b1009a042a015c007003e234400c87cb03be124c63c801a804f00ac00c80110036001c00f802711a21f2c14c8ba1116e14a426b811d00d1009e20480110036001c00f80270eb6019414c88bb03f60172013c0190022001c0138031007a016614d8160807b00c4008801b000e077c5d085290a46149c2a785870b1a00b4315862d068a1064100831905321504033846d084e10a40df83bf0092016427440318032004400d800707a600c4019c2990f8d00c600c801b000e07ec0d785df0f7d009e2048007003e0064008801b0e420f4c14d81b0803300440038299000e0024008801f00321d6c01e88ba8033) (ReplayFast.packedGroup 6 0x132c248801305460c8c168802f01d2075417f84ef18b61faa008c003001e005c00480a305762fb40008007044e015c0bf848d0022009c405400f8012028c0008007001e007c25084cb189a00540448503047e139436982ff18b6014c32e865b02da09a200ac4a10012028c00381b5010a1f72007c009014600040038003001e0aec5f68015030600460bf8011091900560da81a7101a167c098401188b6089c232801103c224c43308663043100463f485f30be20862007cb7718990026000800700060024007801106a60892008c003000e0004004800f0022172c1dc805502860052008c00d00220f94574401580060274006848f0002001c2e581dd17da243c32487090c8e0c9c10c401181ee292c01f8ae7157a02bc00e801b01762b7a007c09d04ea017c20384a1001a013c24780610d6e1dc43c281dd039900260038003001e007c00880f7002e005401b800900aa0fb200ac01f044e0154016871103ae1c12008c007000600440c48b7709fd004600c80070022309c3a384070002005413183c9025e003c00f803f07561e9c3bf802118fe0f040f7825904ae0df200cc00700221d1c2038015025e003c00f80030142061c0b5800907da01945bb8091008900562e481b705de2492007c011000e000c0078017002a0d4c59481db0259005600780f70022008c01282e6801f004400780068023001c00184a100220dac027801501ee005c00c803700560b9438d4019801200641f6402b83ae07741138705003305342668b8c802b128400a80190366180a00cc781034e1da200ac03503c2077411e814d16ee01cc1ab80190131004625080010286005407b8023004a00443c087a10f4a015c013c3c902aa08a2012c03706021c72011c003002e03dc0a1800703ba075c01180370602016a00bc02701ed00562508007002e0054012802b0f02069c0538768805700dc0d98710804b00540a184a1000e000c012803503ba075c011c3ed0046081a012c015000e005c01b8040802b001c00b84a10142005401283f307d900960d983011259005600380a10286128400181dd03ae005418083ed004708ac5f68030802b0b3447a83fd046a068400a8173161201f200bc4a1002e00d411380370011005e050848d06020022007c61d0eb9002662481dd03b61cca001c41f0012005c0078747025e101c3cd814d05320a6c00180c0802f001c007800906a603b411880250056099400b8023006603842e683ed060601e2019c03f158e292c5738adf071e1522011cc050352038426f4017801e00241a984a7000e08c400b8121004600a41f6811f0f3601fc21f81068057009400482a10056084c12385ed0522088c10f8047086d00ae0078007004a00241a98231002e044401480a507d90096003800f0012053414c800300470d4c1188017171a0fb40144009800e003c011875d025e00041318125184e00942df8067052a085c0048122804b1d7400f82990056061c20880bf0049008e003800f00460a5414d8033011a30b40a84033846203c400b8029031608442124023800e003c0118095054208c407880170a9a00a40c582110bda03f2014c0f7007e00e452580af15cd008e0008007001e007c14c8023012a005a011c0110046015c5258513041a3122007c0330146032426a8001000e00ec007802914ea00f43ee85b109c900f600381ab036a16e42724029800e037c0d58130801f08fc36980070192020411880290142003c00f85e70936105400284e500a604aa007c0a101661044007403b970a05f45d1400f800e08c4369823f001e0014272865b0cba04e400588b30a060a6c04c4005834e001201cc0f7007e2b9c2c18adf04ce00f2019c0a3019200cc0498077061500ce60281a90192028c0ae80e10575005e00b80f0805b07740e78706804b004439887a30f4e1dfc0bb879880470044093804d0e4a1cbc0fd872a8037018c04e401984620a7c082828d01f1002e19f801903b2002a00cc49b00ae07ac19f888b00160dd4174856101a6012c024802d051d002e1e48057178e0dd46068a37077600742b08a3502c6057c0128a610a0200e2004c21500a10006000841f10820bf400380090002006404c801f108620fc36c800b02f10066004800100320a6c41a40198012000417c82e110820dac41c4017817a03da005c1e100310026004800b000202b2005c0090016111400080ab01461ebc00b8001107e001c0f083eb07e201c404c81cb0bb609fc0734017801600242cf807480170024000807b1085002641e8001883e000404380170016002436487bb060a1ec414c87b30c0e0162004c00b00120a6c000841f00360bec425401b8066002c0048357029a006c00f841f00021724043808f0a52135c29285110282001c0f28305109a02a41f28baf0046163a019c41f00021b8c18286da8013006c005801f083e00040a08087001221bc1548856804704240c8401b8016007c20f80010b92001c0438193039e077402e809b10de0c14048884d10b207ec0364017802e002e20f800105fa002a00bc00703b6107c00085c9010e023c00f80090dc6187c310886f07a6215c14b885d18ea005a004c2fd0003001c20f808700120004008874308161cfc00f874500d200cc14d873a80030024000801f0326006c01d813b004500ee00f8193000e021c36487bd0066)) (q (ReplayFast.packedGroup 2 0xc42000c00f0012028c001800500021284044843c800b053c0648a3b02b1000600480a30006001c00783b901420034000809d079205fc00285e9087a0cec09784050ae6096c16e8bc1080500160bf8003013a02cc204859f01f6001448786490c8e002c3f0400f8012028c0038003001e005c0c180110942) (ReplayFast.packedGroup 0 0x3000e002405980a3001e000401483b9010a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15888 : (runProg 6 (evenMask 217) (s15888,get4 s15888 0) p15888).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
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
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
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
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h42 h44 h82 h84 h86 h88 h104 h106 h122
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u90 := (R u86 (R u84 (R u82 Z901 82) 84) 86)
  have u66 := (R u86 (R u84 (R u82 Z902 82) 84) 86)
  have u114 := (R u86 (R u84 (R u82 Z903 82) 84) 86)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u92 := (R u88 (R u84 (R u82 Z1007 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u94 := (R u88 (R u86 (R u82 Z1113 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s15888 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5162 u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6817 u68 68) u122 122),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z3057 127),Z4168⟩,⟨⟨Z459,(R (R Z5521 u90 90) u96 96),Z459,Z459⟩,⟨Z1955,(R (R (R Z7034 u70 70) u116 116) u118 118),Z1955,Z1955⟩,(R u127 Z3257 127),Z4616⟩,⟨⟨Z696,Z5679,Z696,Z696⟩,⟨(R u44 Z2260 44),(R Z7689 u94 94),(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3524,(R Z4828 u72 72)⟩,⟨⟨Z1292,(R Z6050 u70 70),Z1292,Z1292⟩,(R u113 Z2530 113),Z3813,(R Z5011 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5441 u87 87),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1797,(R Z6859 u68 68),Z1797,Z1797⟩,(R (R (R Z3122 u92 92) u108 108) u116 116),(R Z4363 u87 87)⟩,⟨⟨(R u15 Z531 15),(R Z5542 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R u104 (R Z2080 u72 72) 104) u120 120),Z7131,(R (R u104 (R Z2080 u72 72) 104) u120 120),(R (R u104 (R Z2080 u72 72) 104) u120 120)⟩,(R u127 Z3291 127),(R Z4712 u120 120)⟩,⟨⟨(R u79 Z743 79),(R Z5730 u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2347,(R (R (R Z7732 u94 94) u118 118) u122 122),Z2347,Z2347⟩,Z3614,(R Z4907 u90 90)⟩,⟨⟨(R (R Z1389 u83 83) u92 92),(R (R Z6286 u83 83) u118 118),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,(R u49 Z2610 49),Z3868,Z5053⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z5462 u87 87) u96 96),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1834,(R (R Z6937 u70 70) u85 85),Z1834,Z1834⟩,(R u127 Z3166 127),(R Z4428 u96 96)⟩,⟨⟨(R u44 Z585 44),(R Z5575 u90 90),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u44 (R u42 Z2148 42) 44),(R (R (R Z7350 u83 83) u94 94) u116 116),(R u44 (R u42 Z2148 42) 44),(R u44 (R u42 Z2148 42) 44)⟩,Z3353,(R Z4747 u72 72)⟩,⟨⟨(R u15 Z764 15),Z5767,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u42 Z2365 42),(R (R Z7768 u118 118) u122 122),(R u42 Z2365 42),(R u42 Z2365 42)⟩,Z3661,(R (R Z4963 u87 87) u120 120)⟩,⟨⟨Z1455,(R (R Z6526 u94 94) u118 118),Z1455,Z1455⟩,Z2767,(R Z3980 u72 72),(R Z5103 u90 90)⟩⟩,⟨⟨⟨(R (R Z349 u72 72) u87 87),(R Z5495 u87 87),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1919,(R Z6993 u70 70),Z1919,Z1919⟩,(R (R (R Z3225 u94 94) u118 118) u122 122),(R Z4549 u96 96)⟩,⟨⟨(R u79 Z647 79),(R Z5607 u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u44 (R u42 Z2244 42) 44),(R (R Z7634 u92 92) u94 94),(R u44 (R u42 Z2244 42) 44),(R u44 (R u42 Z2244 42) 44)⟩,Z3456,(R (R (R Z4810 u72 72) u87 87) u120 120)⟩,⟨⟨(R Z1153 u24 24),Z5812,(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R Z2399 u106 106),Z3758,Z4982⟩,⟨⟨Z1519,(R Z6695 u118 118),Z1519,Z1519⟩,(R u113 Z2958 113),Z4092,(R Z5138 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5189,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z6828 u68 68) u92 92) u122 122),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z3071,Z4184⟩,⟨⟨(R u42 Z478 42),(R (R Z5529 u90 90) u120 120),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R Z2001 u40 40),(R (R Z7107 u92 92) u94 94),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u127 Z3263 127),(R Z4640 u120 120)⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z5708 u96 96),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z2295,(R (R Z7696 u94 94) u122 122),Z2295,Z2295⟩,Z3542,(R (R Z4849 u72 72) u96 96)⟩,⟨⟨Z1301,(R (R Z6090 u70 70) u116 116),Z1301,Z1301⟩,(R u113 Z2535 113),Z3826,Z5019⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5446 u87 87),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1812,(R (R Z6890 u70 70) u94 94),Z1812,Z1812⟩,(R u63 Z3126 63),(R Z4383 u90 90)⟩,⟨⟨(R u79 Z545 79),(R (R Z5548 u90 90) u120 120),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z2099,(R Z7144 u122 122),Z2099,Z2099⟩,Z3317,Z4732⟩,⟨⟨(R u79 Z747 79),(R Z5746 u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2352,Z7744,Z2352,Z2352⟩,Z3618,Z4912⟩,⟨⟨Z1397,(R (R Z6338 u85 85) u116 116),Z1397,Z1397⟩,Z2658,Z3878,(R (R Z5088 u87 87) u90 90)⟩⟩,⟨⟨⟨Z249,(R (R Z5470 u87 87) u120 120),Z249,Z249⟩,⟨Z1871,(R (R Z6970 u70 70) u122 122),Z1871,Z1871⟩,Z3186,(R Z4515 u96 96)⟩,⟨⟨(R (R (R Z615 u68 68) u92 92) u108 108),(R (R Z5581 u90 90) u120 120),(R (R (R Z615 u68 68) u92 92) u108 108),(R (R (R Z615 u68 68) u92 92) u108 108)⟩,⟨(R u44 (R u42 Z2152 42) 44),(R (R Z7430 u85 85) u92 92),(R u44 (R u42 Z2152 42) 44),(R u44 (R u42 Z2152 42) 44)⟩,Z3373,(R (R Z4753 u72 72) u87 87)⟩,⟨⟨(R u15 Z768 15),Z5777,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2376,(R Z7812 u116 116),Z2376,Z2376⟩,Z3677,(R Z4967 u90 90)⟩,⟨⟨(R (R Z1495 u85 85) u94 94),Z6547,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,(R u63 Z2815 63),(R Z4028 u72 72),(R Z5111 u90 90)⟩⟩,⟨⟨⟨(R (R Z378 u24 24) u40 40),(R Z5505 u87 87),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1930,(R (R Z6999 u70 70) u118 118),Z1930,Z1930⟩,(R u63 Z3232 63),Z4576⟩,⟨⟨(R u79 Z658 79),Z5641,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u44 Z2248 44),(R (R (R Z7642 u92 92) u94 94) u122 122),(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3464,(R (R Z4814 u72 72) u90 90)⟩,⟨⟨Z1242,(R (R Z5966 u68 68) u83 83),Z1242,Z1242⟩,(R u63 (R u15 Z2421 15) 63),Z3763,Z4990⟩,⟨⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6707 u116 116) u122 122),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u42 Z2982 42),(R Z4112 u120 120),(R (R Z5145 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5419 u87 87) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1762 u66 66) u106 106) u114 114),(R (R (R Z6838 u68 68) u94 94) u122 122),(R (R (R Z1762 u66 66) u106 106) u114 114),(R (R (R Z1762 u66 66) u106 106) u114 114)⟩,Z3086,(R Z4331 u87 87)⟩,⟨⟨(R (R (R Z509 u66 66) u90 90) u106 106),(R (R Z5533 u90 90) u96 96),(R (R (R Z509 u66 66) u90 90) u106 106),(R (R (R Z509 u66 66) u90 90) u106 106)⟩,⟨(R u104 Z2010 104),(R (R Z7116 u92 92) u118 118),(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u63 Z3267 63),Z4680⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R (R Z5714 u96 96) u120 120),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z2327,(R (R Z7709 u94 94) u116 116),Z2327,Z2327⟩,Z3566,(R (R Z4858 u72 72) u96 96)⟩,⟨⟨(R Z1314 u18 18),Z6130,(R Z1314 u18 18),(R Z1314 u18 18)⟩,(R u49 Z2543 49),Z3831,Z5025⟩⟩,⟨⟨⟨Z146,(R Z5452 u87 87),Z146,Z146⟩,⟨Z1818,(R (R Z6899 u70 70) u118 118),Z1818,Z1818⟩,(R u63 Z3137 63),(R Z4405 u90 90)⟩,⟨⟨(R u79 Z557 79),(R (R Z5556 u90 90) u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z2133 u106 106),(R Z7162 u122 122),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3321,(R Z4738 u72 72)⟩,⟨⟨(R u79 Z752 79),(R (R Z5751 u96 96) u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2357,Z7755,Z2357,Z2357⟩,Z3633,Z4919⟩,⟨⟨Z1404,(R Z6442 u118 118),Z1404,Z1404⟩,(R u49 Z2707 49),Z3882,(R Z5092 u87 87)⟩⟩,⟨⟨⟨(R Z272 u22 22),(R Z5476 u87 87),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1894,(R (R (R Z6981 u70 70) u92 92) u122 122),Z1894,Z1894⟩,Z3197,(R Z4524 u96 96)⟩,⟨⟨(R u15 Z619 15),(R (R Z5585 u90 90) u120 120),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z2229,(R (R Z7576 u92 92) u118 118),Z2229,Z2229⟩,Z3392,(R Z4764 u72 72)⟩,⟨⟨(R (R Z810 u72 72) u96 96),Z5781,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z2383,(R Z7839 u122 122),Z2383,Z2383⟩,Z3688,(R Z4971 u90 90)⟩,⟨⟨Z1503,(R Z6566 u122 122),Z1503,Z1503⟩,(R (R Z2884 u24 24) u40 40),(R Z4048 u72 72),(R Z5116 u96 96)⟩⟩,⟨⟨⟨(R u65 Z434 65),(R Z5509 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1934,(R Z7012 u70 70),Z1934,Z1934⟩,(R u63 Z3247 63),Z4584⟩,⟨⟨Z688,(R Z5653 u96 96),Z688,Z688⟩,⟨(R u44 Z2252 44),(R (R Z7651 u92 92) u122 122),(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3500,(R (R Z4818 u72 72) u90 90)⟩,⟨⟨Z1273,(R Z5995 u68 68),Z1273,Z1273⟩,(R u127 (R u79 Z2447 79) 127),Z3769,(R Z5002 u96 96)⟩,⟨⟨(R Z1628 u24 24),(R (R Z6723 u68 68) u70 70),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u63 Z3024 63),(R Z4145 u96 96),Z5152⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5429 u87 87) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1787,(R (R Z6845 u68 68) u116 116),Z1787,Z1787⟩,(R (R (R Z3118 u108 108) u116 116) u122 122),(R Z4353 u87 87)⟩,⟨⟨(R u15 Z518 15),(R (R Z5538 u90 90) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u104 Z2061 104),(R (R Z7125 u94 94) u116 116),(R u104 Z2061 104),(R u104 Z2061 104)⟩,(R u63 Z3271 63),Z4696⟩,⟨⟨(R u15 Z731 15),(R Z5721 u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2342,(R (R Z7722 u94 94) u122 122),Z2342,Z2342⟩,Z3589,(R Z4867 u72 72)⟩,⟨⟨Z1351,(R Z6242 u83 83),Z1351,Z1351⟩,(R u49 Z2549 49),Z3861,Z5034⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5458 u87 87) u96 96),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u44 Z1827 44),(R (R Z6924 u70 70) u83 83),(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u127 Z3154 127),(R Z4416 u90 90)⟩,⟨⟨(R u44 Z574 44),(R Z5564 u90 90),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u44 (R u42 Z2139 42) 44),(R Z7322 u83 83),(R u44 (R u42 Z2139 42) 44),(R u44 (R u42 Z2139 42) 44)⟩,Z3335,(R Z4742 u72 72)⟩,⟨⟨(R u15 Z760 15),Z5757,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u42 Z2361 42),(R Z7764 u118 118),(R u42 Z2361 42),(R u42 Z2361 42)⟩,Z3644,(R (R Z4955 u87 87) u96 96)⟩,⟨⟨Z1413,(R (R Z6486 u92 92) u118 118),Z1413,Z1413⟩,(R (R Z2750 u85 85) u118 118),(R Z3930 u96 96),(R (R Z5099 u87 87) u120 120)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z5480 u87 87),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1901,(R (R Z6986 u70 70) u94 94),Z1901,Z1901⟩,Z3201,(R (R Z4544 u96 96) u120 120)⟩,⟨⟨(R u15 Z631 15),(R Z5599 u96 96),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z2238 u108 108),(R Z7596 u122 122),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3399,(R (R (R Z4802 u72 72) u87 87) u96 96)⟩,⟨⟨(R Z940 u20 20),Z5785,(R Z940 u20 20),(R Z940 u20 20)⟩,Z2390,Z3738,(R Z4977 u90 90)⟩,⟨⟨Z1510,Z6615,Z1510,Z1510⟩,(R u113 Z2952 113),(R Z4079 u96 96),Z5128⟩⟩,⟨⟨⟨(R u65 Z446 65),(R Z5517 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1944,(R (R Z7025 u70 70) u118 118),Z1944,Z1944⟩,(R u127 Z3251 127),Z4592⟩,⟨⟨Z692,(R Z5661 u96 96),Z692,Z692⟩,⟨(R u44 (R u42 Z2256 42) 44),(R (R Z7683 u92 92) u118 118),(R u44 (R u42 Z2256 42) 44),(R u44 (R u42 Z2256 42) 44)⟩,Z3517,(R (R (R Z4823 u72 72) u90 90) u120 120)⟩,⟨⟨(R (R Z1285 u81 81) u90 90),(R (R Z6019 u68 68) u116 116),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,(R u104 Z2495 104),Z3794,(R Z5007 u96 96)⟩,⟨⟨Z1659,(R (R Z6737 u68 68) u94 94),Z1659,Z1659⟩,(R u63 Z3037 63),Z4153,Z5156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5163,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z6818 u68 68) u92 92) u94 94),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u127 Z3061 127),Z4172⟩,⟨⟨Z465,(R Z5522 u90 90),Z465,Z465⟩,⟨(R u104 Z1961 104),(R (R (R Z7036 u70 70) u118 118) u122 122),(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u127 Z3258 127),Z4620⟩,⟨⟨Z697,Z5703,Z697,Z697⟩,⟨(R u44 Z2261 44),(R Z7691 u94 94),(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3525,(R Z4836 u72 72)⟩,⟨⟨Z1295,(R (R Z6054 u70 70) u92 92),Z1295,Z1295⟩,(R u113 Z2531 113),Z3816,Z5012⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5443 u87 87) u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1798,(R (R Z6861 u68 68) u118 118),Z1798,Z1798⟩,(R (R (R (R Z3123 u92 92) u108 108) u116 116) u122 122),(R Z4364 u87 87)⟩,⟨⟨(R u79 Z539 79),(R Z5543 u90 90),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),Z7133,(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,(R u127 Z3293 127),Z4716⟩,⟨⟨(R u79 Z744 79),(R Z5739 u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2348,Z7733,Z2348,Z2348⟩,Z3615,Z4908⟩,⟨⟨(R Z1390 u92 92),(R (R Z6290 u83 83) u122 122),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u113 Z2632 113),Z3873,(R Z5054 u120 120)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5463 u87 87) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u44 Z1838 44),(R (R (R Z6943 u70 70) u85 85) u116 116),(R u44 Z1838 44),(R u44 Z1838 44)⟩,Z3175,Z4464⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R Z5576 u90 90),(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨(R u44 (R u42 Z2149 42) 44),(R (R Z7411 u85 85) u92 92),(R u44 (R u42 Z2149 42) 44),(R u44 (R u42 Z2149 42) 44)⟩,Z3357,(R (R Z4748 u72 72) u120 120)⟩,⟨⟨(R u15 Z765 15),Z5774,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u42 Z2366 42),Z7770,(R u42 Z2366 42),(R u42 Z2366 42)⟩,Z3663,(R Z4964 u87 87)⟩,⟨⟨Z1456,(R (R Z6531 u94 94) u122 122),Z1456,Z1456⟩,(R Z2776 u22 22),(R (R Z4008 u72 72) u96 96),(R (R Z5104 u90 90) u96 96)⟩⟩,⟨⟨⟨Z354,(R (R Z5496 u87 87) u120 120),Z354,Z354⟩,⟨Z1922,(R Z6995 u70 70),Z1922,Z1922⟩,(R (R Z3227 u94 94) u118 118),(R Z4551 u96 96)⟩,⟨⟨(R u79 Z648 79),Z5611,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u44 (R u42 Z2245 42) 44),(R (R Z7639 u92 92) u94 94),(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,Z3458,(R (R Z4811 u72 72) u87 87)⟩,⟨⟨(R Z1154 u24 24),Z5816,(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u63 (R u15 Z2411 15) 63),Z3759,Z4987⟩,⟨⟨(R Z1525 u22 22),(R (R Z6702 u116 116) u118 118),(R Z1525 u22 22),(R Z1525 u22 22)⟩,(R u42 Z2977 42),Z4100,(R Z5139 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5191 u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u42 Z1723 42),(R (R Z6829 u68 68) u94 94),(R u42 Z1723 42),(R u42 Z1723 42)⟩,(R u44 Z3079 44),Z4188⟩,⟨⟨Z486,(R Z5530 u90 90),Z486,Z486⟩,⟨(R Z2002 u40 40),(R Z7108 u92 92),(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z3264,Z4644⟩,⟨⟨(R Z719 u70 70),(R Z5711 u96 96),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z2318,(R Z7697 u94 94),Z2318,Z2318⟩,Z3543,(R (R Z4850 u72 72) u96 96)⟩,⟨⟨Z1307,(R (R Z6098 u70 70) u122 122),Z1307,Z1307⟩,(R u113 Z2537 113),Z3827,Z5020⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5449 u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1814,(R Z6891 u70 70),Z1814,Z1814⟩,(R u63 Z3127 63),(R Z4385 u90 90)⟩,⟨⟨(R u79 Z550 79),(R Z5549 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z2102,Z7146,Z2102,Z2102⟩,Z3318,(R Z4733 u72 72)⟩,⟨⟨(R u79 Z748 79),(R Z5748 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u42 Z2354 42),(R Z7745 u116 116),(R u42 Z2354 42),(R u42 Z2354 42)⟩,Z3619,Z4913⟩,⟨⟨Z1398,(R (R Z6342 u85 85) u118 118),Z1398,Z1398⟩,Z2664,Z3879,(R Z5089 u87 87)⟩⟩,⟨⟨⟨Z258,(R Z5471 u87 87),Z258,Z258⟩,⟨Z1873,(R (R (R Z6971 u70 70) u92 92) u94 94),Z1873,Z1873⟩,Z3194,(R Z4517 u96 96)⟩,⟨⟨(R (R (R Z616 u68 68) u92 92) u108 108),(R Z5582 u90 90),(R (R (R Z616 u68 68) u92 92) u108 108),(R (R (R Z616 u68 68) u92 92) u108 108)⟩,⟨Z2189,(R (R (R Z7432 u85 85) u92 92) u118 118),Z2189,Z2189⟩,Z3375,(R (R Z4754 u72 72) u90 90)⟩,⟨⟨(R u79 Z785 79),Z5778,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2377,(R Z7813 u118 118),Z2377,Z2377⟩,Z3680,(R (R Z4968 u90 90) u96 96)⟩,⟨⟨(R Z1496 u94 94),Z6555,(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u63 Z2826 63),(R Z4032 u72 72),(R (R Z5112 u90 90) u120 120)⟩⟩,⟨⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z5506 u87 87) u120 120),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1931,(R (R Z7000 u70 70) u122 122),Z1931,Z1931⟩,(R u63 Z3237 63),(R Z4577 u120 120)⟩,⟨⟨(R u79 Z660 79),Z5648,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u44 Z2249 44),(R Z7643 u92 92),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3465,(R (R (R Z4815 u72 72) u90 90) u96 96)⟩,⟨⟨Z1254,(R (R Z5970 u68 68) u85 85),Z1254,Z1254⟩,(R u127 (R u79 Z2437 79) 127),Z3764,(R Z4991 u96 96)⟩,⟨⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6710 u118 118) u122 122),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u42 Z2984 42),Z4116,(R Z5146 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5420 u87 87) u90 90) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z1763 u66 66) u106 106) u114 114),(R Z6839 u68 68),(R (R (R Z1763 u66 66) u106 106) u114 114),(R (R (R Z1763 u66 66) u106 106) u114 114)⟩,(R u44 Z3087 44),(R Z4336 u87 87)⟩,⟨⟨(R (R (R Z510 u66 66) u90 90) u106 106),(R (R Z5534 u90 90) u96 96),(R (R (R Z510 u66 66) u90 90) u106 106),(R (R (R Z510 u66 66) u90 90) u106 106)⟩,⟨Z2029,(R (R Z7117 u92 92) u122 122),Z2029,Z2029⟩,(R u63 Z3268 63),(R Z4684 u120 120)⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z5715 u96 96),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z2329,(R (R Z7710 u94 94) u118 118),Z2329,Z2329⟩,Z3572,(R Z4862 u72 72)⟩,⟨⟨Z1343,Z6131,Z1343,Z1343⟩,(R u49 Z2544 49),Z3832,(R Z5026 u120 120)⟩⟩,⟨⟨⟨Z152,(R Z5453 u87 87),Z152,Z152⟩,⟨(R u44 Z1820 44),(R (R Z6900 u70 70) u122 122),(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u63 Z3140 63),(R Z4407 u90 90)⟩,⟨⟨Z565,(R Z5557 u90 90),Z565,Z565⟩,⟨(R Z2134 u106 106),(R (R Z7171 u116 116) u122 122),(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3325,(R Z4739 u72 72)⟩,⟨⟨(R u79 Z753 79),(R Z5752 u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2358,(R Z7757 u118 118),Z2358,Z2358⟩,Z3635,Z4920⟩,⟨⟨Z1406,(R (R Z6450 u92 92) u94 94),Z1406,Z1406⟩,(R u49 Z2719 49),Z3884,(R Z5094 u87 87)⟩⟩,⟨⟨⟨(R u15 Z302 15),(R Z5477 u87 87),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1896,(R (R Z6982 u70 70) u94 94),Z1896,Z1896⟩,Z3198,(R Z4532 u96 96)⟩,⟨⟨(R u15 Z621 15),(R Z5586 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2235,(R (R Z7577 u92 92) u122 122),Z2235,Z2235⟩,Z3393,(R Z4767 u72 72)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5782,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2384,(R (R Z7842 u118 118) u122 122),Z2384,Z2384⟩,Z3727,(R Z4974 u90 90)⟩,⟨⟨Z1504,(R Z6567 u122 122),Z1504,Z1504⟩,(R u49 Z2914 49),Z4052,Z5118⟩⟩,⟨⟨⟨(R u65 Z437 65),(R (R Z5510 u90 90) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1941,(R (R Z7013 u70 70) u116 116),Z1941,Z1941⟩,(R u127 Z3248 127),Z4585⟩,⟨⟨Z689,(R Z5654 u96 96),Z689,Z689⟩,⟨(R u44 (R u42 Z2253 42) 44),(R (R Z7657 u92 92) u116 116),(R u44 (R u42 Z2253 42) 44),(R u44 (R u42 Z2253 42) 44)⟩,Z3501,(R (R Z4820 u72 72) u90 90)⟩,⟨⟨Z1274,(R Z5999 u68 68),Z1274,Z1274⟩,Z2454,Z3773,(R Z5003 u96 96)⟩,⟨⟨Z1629,(R (R (R Z6728 u68 68) u70 70) u116 116),Z1629,Z1629⟩,(R u63 Z3025 63),(R Z4147 u96 96),Z5153⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R (R Z5430 u87 87) u90 90),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z1788,(R (R Z6846 u68 68) u118 118),Z1788,Z1788⟩,(R (R (R Z3119 u92 92) u116 116) u122 122),(R Z4355 u87 87)⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5539 u90 90) u96 96) u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u104 Z2067 104),(R (R Z7126 u94 94) u118 118),(R u104 Z2067 104),(R u104 Z2067 104)⟩,(R u63 Z3272 63),(R Z4700 u120 120)⟩,⟨⟨(R u15 Z732 15),(R (R Z5722 u96 96) u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2343,(R (R Z7727 u94 94) u116 116),Z2343,Z2343⟩,Z3591,(R Z4893 u72 72)⟩,⟨⟨Z1356,(R (R Z6246 u83 83) u92 92),Z1356,Z1356⟩,(R u49 Z2597 49),Z3862,Z5043⟩⟩,⟨⟨⟨Z194,(R (R Z5459 u87 87) u96 96),Z194,Z194⟩,⟨Z1828,(R (R (R Z6930 u70 70) u83 83) u118 118),Z1828,Z1828⟩,(R u127 Z3162 127),(R Z4417 u90 90)⟩,⟨⟨Z579,(R Z5565 u90 90),Z579,Z579⟩,⟨(R u44 (R u42 Z2140 42) 44),(R (R Z7331 u83 83) u122 122),(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,Z3341,(R Z4743 u72 72)⟩,⟨⟨(R u15 Z761 15),(R Z5758 u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2362,(R Z7765 u122 122),Z2362,Z2362⟩,Z3645,(R Z4956 u87 87)⟩,⟨⟨(R Z1418 u20 20),(R Z6494 u94 94),(R Z1418 u20 20),(R Z1418 u20 20)⟩,Z2755,(R Z3973 u72 72),(R Z5100 u87 87)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z5484 u87 87),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1905,(R (R (R Z6989 u70 70) u94 94) u116 116),Z1905,Z1905⟩,Z3202,(R Z4545 u96 96)⟩,⟨⟨(R u15 Z634 15),(R Z5604 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z2240 u108 108),(R (R Z7631 u116 116) u122 122),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3451,(R (R Z4803 u72 72) u87 87)⟩,⟨⟨(R Z941 u20 20),(R Z5786 u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,Z2394,Z3739,(R Z4978 u90 90)⟩,⟨⟨Z1512,(R Z6627 u122 122),Z1512,Z1512⟩,(R u113 Z2953 113),(R Z4080 u96 96),Z5134⟩⟩,⟨⟨⟨(R u65 Z447 65),(R (R Z5518 u90 90) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1945 u40 40),(R (R Z7026 u70 70) u122 122),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u127 Z3252 127),Z4600⟩,⟨⟨Z693,(R Z5662 u96 96),Z693,Z693⟩,⟨(R u44 (R u42 Z2257 42) 44),(R (R Z7684 u92 92) u122 122),(R u44 (R u42 Z2257 42) 44),(R u44 (R u42 Z2257 42) 44)⟩,Z3519,(R (R Z4824 u72 72) u90 90)⟩,⟨⟨(R (R Z1286 u81 81) u90 90),(R (R Z6022 u68 68) u118 118),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,(R Z2503 u108 108),Z3795,(R Z5008 u96 96)⟩,⟨⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6747 u68 68) u122 122),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u127 Z3050 127),Z4155,Z5157⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5164,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6819 u68 68) u92 92),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u127 Z3062 127),Z4176⟩,⟨⟨(R u42 Z472 42),(R Z5523 u90 90),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R (R Z1975 u70 70) u118 118),(R (R Z7067 u83 83) u122 122),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,(R u127 Z3259 127),Z4628⟩,⟨⟨Z704,Z5704,Z704,Z704⟩,⟨(R u44 Z2262 44),(R (R Z7694 u94 94) u116 116),(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3536,(R (R Z4838 u72 72) u96 96)⟩,⟨⟨Z1298,(R Z6063 u70 70),Z1298,Z1298⟩,(R u113 Z2532 113),Z3817,Z5017⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5444 u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1800,(R (R (R Z6882 u68 68) u116 116) u122 122),Z1800,Z1800⟩,Z3124,(R (R Z4380 u90 90) u96 96)⟩,⟨⟨(R u79 Z543 79),(R Z5545 u90 90),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R u104 (R Z2082 u72 72) 104) u120 120),(R Z7135 u118 118),(R (R u104 (R Z2082 u72 72) 104) u120 120),(R (R u104 (R Z2082 u72 72) 104) u120 120)⟩,(R u127 Z3296 127),Z4720⟩,⟨⟨(R u79 Z745 79),(R Z5741 u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2350,(R Z7738 u116 116),Z2350,Z2350⟩,Z3616,(R Z4910 u96 96)⟩,⟨⟨(R (R Z1392 u83 83) u92 92),(R (R Z6302 u85 85) u92 92),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,(R u113 Z2634 113),Z3874,(R Z5055 u120 120)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5465 u87 87),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u104 Z1845 104),(R (R (R Z6944 u70 70) u85 85) u118 118),(R u104 Z1845 104),(R u104 Z1845 104)⟩,Z3177,(R Z4472 u96 96)⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R (R Z5578 u90 90) u120 120),(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R u44 (R u42 Z2150 42) 44),(R (R Z7422 u85 85) u122 122),(R u44 (R u42 Z2150 42) 44),(R u44 (R u42 Z2150 42) 44)⟩,Z3359,(R Z4749 u72 72)⟩,⟨⟨(R u15 Z766 15),Z5775,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u42 Z2367 42),(R Z7774 u118 118),(R u42 Z2367 42),(R u42 Z2367 42)⟩,Z3665,(R Z4965 u87 87)⟩,⟨⟨Z1470,Z6539,Z1470,Z1470⟩,(R Z2778 u22 22),(R Z4016 u72 72),(R Z5105 u90 90)⟩⟩,⟨⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z5503 u87 87) u120 120),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1924,(R Z6997 u70 70),Z1924,Z1924⟩,(R (R (R Z3228 u94 94) u118 118) u122 122),(R Z4552 u96 96)⟩,⟨⟨(R u79 Z656 79),(R Z5614 u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u44 (R u42 Z2246 42) 44),(R (R (R Z7640 u92 92) u94 94) u116 116),(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,Z3460,(R (R Z4812 u72 72) u87 87)⟩,⟨⟨Z1235,Z5858,Z1235,Z1235⟩,(R u63 (R u15 Z2417 15) 63),Z3761,(R Z4988 u120 120)⟩,⟨⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6703 u116 116) u118 118),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z2978,Z4104,(R Z5143 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5192,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1735,(R (R Z6835 u68 68) u94 94),Z1735,Z1735⟩,Z3080,(R (R Z4328 u87 87) u96 96)⟩,⟨⟨(R (R Z506 u66 66) u90 90),(R Z5531 u90 90),(R (R Z506 u66 66) u90 90),(R (R Z506 u66 66) u90 90)⟩,⟨(R u104 Z2004 104),(R Z7114 u92 92),(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u63 Z3265 63),Z4648⟩,⟨⟨(R Z720 u94 94),(R Z5712 u96 96),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z2319,(R (R Z7702 u94 94) u116 116),Z2319,Z2319⟩,Z3553,(R (R Z4855 u72 72) u96 96)⟩,⟨⟨(R Z1309 u18 18),(R (R Z6099 u70 70) u122 122),(R Z1309 u18 18),(R Z1309 u18 18)⟩,(R (R u113 (R Z2540 u81 81) 113) u114 114),Z3829,Z5021⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5450 u87 87),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1815,(R Z6893 u70 70),Z1815,Z1815⟩,(R u63 Z3128 63),(R Z4387 u90 90)⟩,⟨⟨(R u79 Z555 79),(R Z5550 u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z2128,(R Z7150 u118 118),Z2128,Z2128⟩,Z3319,(R (R Z4736 u72 72) u87 87)⟩,⟨⟨(R u79 Z749 79),(R Z5749 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u42 Z2355 42),(R Z7746 u118 118),(R u42 Z2355 42),(R u42 Z2355 42)⟩,Z3620,Z4917⟩,⟨⟨Z1400,(R (R Z6347 u85 85) u122 122),Z1400,Z1400⟩,(R Z2671 u20 20),Z3880,(R Z5090 u87 87)⟩⟩,⟨⟨⟨Z262,(R Z5472 u87 87),Z262,Z262⟩,⟨Z1879,(R (R Z6978 u70 70) u92 92),Z1879,Z1879⟩,Z3195,(R Z4519 u96 96)⟩,⟨⟨(R (R (R Z617 u68 68) u92 92) u108 108),(R Z5583 u90 90),(R (R (R Z617 u68 68) u92 92) u108 108),(R (R (R Z617 u68 68) u92 92) u108 108)⟩,⟨(R u44 Z2191 44),(R (R (R Z7433 u85 85) u92 92) u122 122),(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3378,(R (R Z4757 u72 72) u96 96)⟩,⟨⟨(R u79 Z788 79),Z5779,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2378,(R (R Z7815 u116 116) u118 118),Z2378,Z2378⟩,Z3684,(R Z4969 u90 90)⟩,⟨⟨(R (R Z1497 u85 85) u94 94),(R Z6559 u116 116),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,(R Z2880 u40 40),(R (R Z4040 u72 72) u120 120),(R Z5113 u90 90)⟩⟩,⟨⟨⟨(R u1 Z408 1),(R (R Z5507 u87 87) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1932,(R Z7001 u70 70),Z1932,Z1932⟩,(R u63 Z3238 63),(R Z4579 u120 120)⟩,⟨⟨Z671,(R Z5650 u120 120),Z671,Z671⟩,⟨(R u44 Z2250 44),(R Z7646 u92 92),(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3467,(R (R Z4816 u72 72) u90 90)⟩,⟨⟨Z1259,(R (R Z5986 u68 68) u94 94),Z1259,Z1259⟩,(R u127 (R u79 Z2443 79) 127),Z3765,Z4998⟩,⟨⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6711 u118 118) u122 122),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z3018,Z4120,(R Z5147 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5423 u87 87) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1765,(R Z6840 u68 68),Z1765,Z1765⟩,(R u44 Z3091 44),(R Z4340 u87 87)⟩,⟨⟨(R (R (R Z511 u66 66) u90 90) u106 106),(R (R Z5536 u90 90) u96 96),(R (R (R Z511 u66 66) u90 90) u106 106),(R (R (R Z511 u66 66) u90 90) u106 106)⟩,⟨(R u104 Z2057 104),(R Z7118 u94 94),(R u104 Z2057 104),(R u104 Z2057 104)⟩,(R u63 Z3269 63),Z4688⟩,⟨⟨(R u15 Z726 15),(R Z5716 u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2330,(R (R Z7720 u94 94) u116 116),Z2330,Z2330⟩,Z3575,(R (R Z4865 u72 72) u120 120)⟩,⟨⟨Z1349,Z6135,Z1349,Z1349⟩,(R u49 Z2546 49),Z3854,Z5027⟩⟩,⟨⟨⟨Z154,(R (R Z5454 u87 87) u96 96),Z154,Z154⟩,⟨Z1821,(R (R (R Z6917 u70 70) u83 83) u85 85),Z1821,Z1821⟩,(R u127 Z3151 127),(R Z4413 u90 90)⟩,⟨⟨Z567,(R Z5558 u90 90),Z567,Z567⟩,⟨(R u44 (R u42 Z2137 42) 44),(R (R Z7172 u118 118) u122 122),(R u44 (R u42 Z2137 42) 44),(R u44 (R u42 Z2137 42) 44)⟩,Z3326,(R (R Z4740 u72 72) u96 96)⟩,⟨⟨(R u79 Z757 79),Z5755,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u42 Z2359 42),(R Z7758 u122 122),(R u42 Z2359 42),(R u42 Z2359 42)⟩,Z3641,(R (R Z4952 u87 87) u90 90)⟩,⟨⟨Z1407,(R Z6454 u92 92),Z1407,Z1407⟩,(R u113 Z2738 113),Z3885,(R Z5097 u87 87)⟩⟩,⟨⟨⟨(R u15 Z305 15),(R (R Z5478 u87 87) u120 120),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1899,(R (R Z6983 u70 70) u94 94),Z1899,Z1899⟩,Z3199,(R Z4536 u96 96)⟩,⟨⟨(R u15 Z622 15),(R Z5587 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z2236 u108 108),(R (R Z7587 u94 94) u122 122),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3395,(R (R (R Z4799 u72 72) u87 87) u90 90)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5783 u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2388,(R (R Z7850 u116 116) u122 122),Z2388,Z2388⟩,Z3733,(R Z4975 u90 90)⟩,⟨⟨Z1506,(R Z6595 u118 118),Z1506,Z1506⟩,(R u49 Z2921 49),Z4072,Z5126⟩⟩,⟨⟨⟨(R u65 Z440 65),(R Z5511 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1942,(R (R Z7014 u70 70) u118 118),Z1942,Z1942⟩,(R u127 Z3249 127),Z4587⟩,⟨⟨Z690,(R Z5659 u96 96),Z690,Z690⟩,⟨(R u44 (R u42 Z2254 42) 44),(R (R Z7677 u92 92) u122 122),(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,Z3505,(R (R Z4821 u72 72) u90 90)⟩,⟨⟨(R (R Z1282 u81 81) u90 90),(R Z6015 u68 68),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R Z2478 u40 40),Z3774,(R Z5004 u96 96)⟩,⟨⟨(R Z1630 u24 24),(R (R (R Z6729 u68 68) u70 70) u118 118),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u63 Z3030 63),(R Z4148 u96 96),(R Z5154 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5432 u87 87) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1789,(R (R Z6847 u68 68) u122 122),Z1789,Z1789⟩,(R (R (R Z3120 u92 92) u108 108) u122 122),(R Z4356 u87 87)⟩,⟨⟨(R u15 Z524 15),(R (R Z5540 u90 90) u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u104 (R Z2078 u72 72) 104),(R (R Z7127 u94 94) u122 122),(R u104 (R Z2078 u72 72) 104),(R u104 (R Z2078 u72 72) 104)⟩,(R u63 Z3273 63),Z4704⟩,⟨⟨(R u15 Z741 15),(R Z5723 u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2344,(R (R (R Z7730 u94 94) u116 116) u118 118),Z2344,Z2344⟩,Z3602,(R Z4900 u72 72)⟩,⟨⟨Z1364,(R (R Z6250 u83 83) u94 94),Z1364,Z1364⟩,(R u49 Z2598 49),Z3864,Z5045⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5460 u87 87) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u44 Z1832 44),(R (R (R Z6934 u70 70) u85 85) u92 92),(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u127 Z3163 127),(R Z4419 u90 90)⟩,⟨⟨(R u44 Z580 44),(R Z5573 u90 90),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u42 Z2146 42),(R (R (R Z7332 u83 83) u92 92) u94 94),(R u42 Z2146 42),(R u42 Z2146 42)⟩,Z3351,(R Z4745 u72 72)⟩,⟨⟨(R u15 Z762 15),Z5760,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2363,(R (R Z7766 u116 116) u118 118),Z2363,Z2363⟩,Z3649,(R Z4957 u87 87)⟩,⟨⟨Z1447,(R Z6495 u94 94),Z1447,Z1447⟩,Z2756,(R Z3975 u72 72),(R Z5101 u87 87)⟩⟩,⟨⟨⟨(R u79 Z341 79),(R Z5486 u87 87),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1912,(R (R (R Z6990 u70 70) u94 94) u118 118),Z1912,Z1912⟩,Z3203,(R Z4547 u96 96)⟩,⟨⟨(R u79 Z645 79),(R (R Z5605 u96 96) u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z2241,(R (R Z7632 u118 118) u122 122),Z2241,Z2241⟩,Z3452,(R (R Z4805 u72 72) u87 87)⟩,⟨⟨(R Z1046 u22 22),(R Z5787 u120 120),(R Z1046 u22 22),(R Z1046 u22 22)⟩,(R Z2395 u106 106),Z3741,(R Z4980 u96 96)⟩,⟨⟨Z1513,Z6659,Z1513,Z1513⟩,(R u113 Z2955 113),Z4084,Z5136⟩⟩,⟨⟨⟨(R u65 Z450 65),(R Z5519 u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u104 Z1951 104),(R (R Z7031 u70 70) u116 116),(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u127 Z3253 127),Z4604⟩,⟨⟨Z694,Z5666,Z694,Z694⟩,⟨(R u44 (R u42 Z2258 42) 44),(R (R (R Z7687 u92 92) u118 118) u122 122),(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,Z3521,(R (R Z4825 u72 72) u90 90)⟩,⟨⟨(R Z1287 u81 81),(R (R Z6026 u68 68) u122 122),(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R u49 Z2522 49),Z3799,(R (R Z5009 u96 96) u120 120)⟩,⟨⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6806 u68 68) u92 92),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z3051 127),Z4156,Z5159⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5188,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6825 u68 68) u92 92),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u127 Z3063 127),(R Z4180 u120 120)⟩,⟨⟨(R u42 Z475 42),(R Z5528 u90 90),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1977,(R (R Z7070 u85 85) u92 92),Z1977,Z1977⟩,(R u127 Z3261 127),Z4636⟩,⟨⟨Z710,Z5707,Z710,Z710⟩,⟨(R u44 Z2267 44),(R (R Z7695 u94 94) u118 118),(R u44 Z2267 44),(R u44 Z2267 44)⟩,Z3540,(R Z4848 u72 72)⟩,⟨⟨Z1300,(R Z6087 u70 70),Z1300,Z1300⟩,(R u113 Z2534 113),Z3823,(R Z5018 u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5445 u87 87),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1809,(R (R Z6889 u70 70) u92 92),Z1809,Z1809⟩,(R u63 Z3125 63),(R Z4381 u90 90)⟩,⟨⟨(R u79 Z544 79),(R Z5547 u90 90),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u42 Z2084 42),(R Z7136 u122 122),(R u42 Z2084 42),(R u42 Z2084 42)⟩,(R (R Z3316 u96 96) u120 120),(R Z4724 u120 120)⟩,⟨⟨(R u79 Z746 79),(R Z5745 u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2351,Z7742,Z2351,Z2351⟩,Z3617,Z4911⟩,⟨⟨Z1395,(R Z6310 u85 85),Z1395,Z1395⟩,Z2652,Z3875,Z5056⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R Z5469 u87 87),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R Z6959 u70 70) u92 92),(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,Z3185,(R Z4513 u96 96)⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z5579 u90 90),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R u44 (R u42 Z2151 42) 44),(R (R (R Z7423 u85 85) u92 92) u94 94),(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,Z3372,(R Z4750 u72 72)⟩,⟨⟨(R u15 Z767 15),(R Z5776 u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2368,(R Z7806 u118 118),Z2368,Z2368⟩,Z3668,(R Z4966 u90 90)⟩,⟨⟨(R (R Z1494 u85 85) u94 94),Z6546,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,(R u63 Z2814 63),(R Z4020 u72 72),(R Z5107 u90 90)⟩⟩,⟨⟨⟨(R (R Z377 u24 24) u40 40),(R Z5504 u87 87),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1929,(R (R Z6998 u70 70) u116 116),Z1929,Z1929⟩,(R (R (R Z3229 u94 94) u118 118) u122 122),Z4568⟩,⟨⟨(R u79 Z657 79),Z5615,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u44 Z2247 44),(R (R (R Z7641 u92 92) u94 94) u118 118),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3462,(R (R Z4813 u72 72) u90 90)⟩,⟨⟨Z1236,(R (R Z5954 u68 68) u70 70),Z1236,Z1236⟩,(R u63 (R u15 Z2420 15) 63),Z3762,Z4989⟩,⟨⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6706 u116 116) u122 122),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u42 Z2981 42),Z4108,(R Z5144 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5418 u87 87) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1760 u66 66) u106 106),(R (R (R Z6836 u68 68) u94 94) u116 116),(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,(R u44 Z3085 44),(R Z4329 u87 87)⟩,⟨⟨(R (R Z507 u66 66) u106 106),(R (R Z5532 u90 90) u96 96),(R (R Z507 u66 66) u106 106),(R (R Z507 u66 66) u106 106)⟩,⟨(R u104 Z2009 104),(R (R Z7115 u92 92) u116 116),(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u63 Z3266 63),Z4676⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z5713 u96 96),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z2326,(R Z7706 u94 94),Z2326,Z2326⟩,Z3563,(R (R Z4857 u72 72) u96 96)⟩,⟨⟨Z1311,(R Z6106 u83 83),Z1311,Z1311⟩,(R u49 Z2542 49),Z3830,Z5023⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R (R Z5451 u87 87) u120 120),(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1817,(R Z6897 u70 70),Z1817,Z1817⟩,(R u63 Z3136 63),(R Z4388 u90 90)⟩,⟨⟨(R u79 Z556 79),(R Z5551 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z2131 u106 106),Z7159,(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3320,(R (R Z4737 u72 72) u90 90)⟩,⟨⟨(R u79 Z751 79),(R (R Z5750 u96 96) u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2356,(R Z7747 u122 122),Z2356,Z2356⟩,Z3632,(R Z4918 u120 120)⟩,⟨⟨Z1401,Z6410,Z1401,Z1401⟩,(R u49 Z2706 49),Z3881,(R (R Z5091 u87 87) u96 96)⟩⟩,⟨⟨⟨(R Z270 u22 22),(R Z5475 u87 87),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1893,(R (R (R Z6980 u70 70) u92 92) u118 118),Z1893,Z1893⟩,Z3196,(R Z4520 u96 96)⟩,⟨⟨Z618,(R (R Z5584 u90 90) u120 120),Z618,Z618⟩,⟨Z2209,(R Z7568 u92 92),Z2209,Z2209⟩,Z3380,(R Z4759 u72 72)⟩,⟨⟨(R u79 Z791 79),(R Z5780 u120 120),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2382,(R (R Z7817 u118 118) u122 122),Z2382,Z2382⟩,Z3686,(R Z4970 u90 90)⟩,⟨⟨Z1501,(R Z6563 u118 118),Z1501,Z1501⟩,(R (R Z2883 u24 24) u40 40),(R Z4044 u72 72),(R Z5114 u90 90)⟩⟩,⟨⟨⟨(R u1 Z420 1),(R Z5508 u87 87),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1933,(R Z7010 u70 70),Z1933,Z1933⟩,(R u63 Z3241 63),(R Z4580 u120 120)⟩,⟨⟨Z676,Z5652,Z676,Z676⟩,⟨(R u44 Z2251 44),(R (R Z7649 u92 92) u116 116),(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3498,(R (R Z4817 u72 72) u90 90)⟩,⟨⟨Z1260,(R Z5991 u68 68),Z1260,Z1260⟩,(R u127 (R u79 Z2446 79) 127),Z3767,Z5001⟩,⟨⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6721 u68 68) u70 70),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u63 Z3019 63),Z4144,Z5148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5427 u87 87) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1786,(R Z6844 u68 68),Z1786,Z1786⟩,Z3093,(R Z4352 u87 87)⟩,⟨⟨Z512,(R (R Z5537 u90 90) u96 96),Z512,Z512⟩,⟨(R u104 Z2058 104),(R Z7119 u94 94),(R u104 Z2058 104),(R u104 Z2058 104)⟩,(R u63 Z3270 63),Z4692⟩,⟨⟨(R u15 Z728 15),(R Z5719 u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2339,(R (R Z7721 u94 94) u118 118),Z2339,Z2339⟩,Z3581,(R Z4866 u72 72)⟩,⟨⟨Z1350,(R (R Z6234 u83 83) u85 85),Z1350,Z1350⟩,(R u49 Z2547 49),Z3859,Z5028⟩⟩,⟨⟨⟨Z159,(R (R Z5455 u87 87) u96 96),Z159,Z159⟩,⟨(R u44 Z1826 44),(R (R Z6922 u70 70) u83 83),(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u127 Z3153 127),(R Z4415 u90 90)⟩,⟨⟨Z573,(R (R Z5563 u90 90) u120 120),Z573,Z573⟩,⟨(R u44 (R u42 Z2138 42) 44),(R (R (R Z7295 u83 83) u85 85) u92 92),(R u44 (R u42 Z2138 42) 44),(R u44 (R u42 Z2138 42) 44)⟩,Z3328,(R Z4741 u72 72)⟩,⟨⟨(R u15 Z759 15),Z5756,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u42 Z2360 42),(R Z7763 u116 116),(R u42 Z2360 42),(R u42 Z2360 42)⟩,Z3642,(R Z4954 u87 87)⟩,⟨⟨Z1410,(R Z6455 u92 92),Z1410,Z1410⟩,(R u113 Z2743 113),Z3886,(R Z5098 u87 87)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z5479 u87 87),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1900,(R (R Z6984 u70 70) u94 94),Z1900,Z1900⟩,Z3200,(R Z4540 u96 96)⟩,⟨⟨(R u15 Z630 15),(R Z5598 u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z2237 u108 108),(R Z7594 u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3397,(R (R Z4801 u72 72) u87 87)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5784,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2389,(R (R (R Z7852 u116 116) u118 118) u122 122),Z2389,Z2389⟩,Z3735,(R (R Z4976 u90 90) u120 120)⟩,⟨⟨Z1507,(R Z6599 u122 122),Z1507,Z1507⟩,(R u49 Z2927 49),(R Z4077 u96 96),(R Z5127 u96 96)⟩⟩,⟨⟨⟨(R u65 Z441 65),(R Z5512 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1943,(R (R Z7015 u70 70) u122 122),Z1943,Z1943⟩,(R u127 Z3250 127),Z4588⟩,⟨⟨Z691,(R (R Z5660 u96 96) u120 120),Z691,Z691⟩,⟨(R u44 (R u42 Z2255 42) 44),(R (R Z7682 u92 92) u116 116),(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,Z3506,(R (R Z4822 u72 72) u90 90)⟩,⟨⟨(R (R Z1283 u81 81) u90 90),(R (R Z6018 u68 68) u116 116),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,(R u104 Z2494 104),Z3793,(R Z5006 u96 96)⟩,⟨⟨(R Z1631 u24 24),(R (R Z6736 u68 68) u92 92),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u63 Z3031 63),Z4152,Z5155⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5434 u87 87),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1796,(R (R Z6853 u68 68) u116 116),Z1796,Z1796⟩,(R (R (R (R Z3121 u92 92) u108 108) u116 116) u122 122),(R Z4361 u87 87)⟩,⟨⟨(R u15 Z529 15),(R (R Z5541 u90 90) u96 96),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R (R u104 (R Z2079 u72 72) 104) u120 120),Z7129,(R (R u104 (R Z2079 u72 72) 104) u120 120),(R (R u104 (R Z2079 u72 72) 104) u120 120)⟩,(R u63 Z3274 63),Z4708⟩,⟨⟨(R u79 Z742 79),(R Z5724 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2345,(R (R (R Z7731 u94 94) u116 116) u122 122),Z2345,Z2345⟩,Z3613,(R Z4906 u87 87)⟩,⟨⟨(R (R Z1388 u83 83) u92 92),(R Z6255 u83 83),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,(R u49 Z2609 49),Z3866,Z5052⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z5461 u87 87) u96 96) u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u44 Z1833 44),(R (R Z6936 u70 70) u85 85),(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u127 Z3165 127),(R Z4420 u90 90)⟩,⟨⟨(R u44 Z581 44),(R (R Z5574 u90 90) u120 120),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u44 (R u42 Z2147 42) 44),(R (R Z7339 u83 83) u92 92),(R u44 (R u42 Z2147 42) 44),(R u44 (R u42 Z2147 42) 44)⟩,Z3352,(R Z4746 u72 72)⟩,⟨⟨(R u15 Z763 15),(R Z5765 u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2364,(R (R Z7767 u116 116) u122 122),Z2364,Z2364⟩,Z3651,(R Z4962 u87 87)⟩,⟨⟨Z1452,(R (R Z6522 u94 94) u116 116),Z1452,Z1452⟩,Z2764,(R Z3976 u72 72),(R Z5102 u90 90)⟩⟩,⟨⟨⟨(R u79 Z344 79),(R Z5487 u87 87),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1918,(R (R (R Z6991 u70 70) u94 94) u122 122),Z1918,Z1918⟩,(R (R Z3224 u118 118) u122 122),(R Z4548 u96 96)⟩,⟨⟨(R u79 Z646 79),(R Z5606 u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u44 (R u42 Z2243 42) 44),(R (R Z7633 u92 92) u94 94),(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,Z3455,(R (R Z4809 u72 72) u87 87)⟩,⟨⟨(R Z1048 u22 22),Z5788,(R Z1048 u22 22),(R Z1048 u22 22)⟩,(R Z2396 u106 106),Z3756,Z4981⟩,⟨⟨Z1516,(R Z6670 u122 122),Z1516,Z1516⟩,(R u113 Z2956 113),Z4088,Z5137⟩⟩,⟨⟨⟨(R u65 Z452 65),(R Z5520 u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u104 Z1952 104),(R (R Z7032 u70 70) u118 118),(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R u127 Z3256 127),(R Z4612 u120 120)⟩,⟨⟨Z695,Z5671,Z695,Z695⟩,⟨(R u44 Z2259 44),(R Z7688 u94 94),(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3522,(R (R Z4827 u72 72) u96 96)⟩,⟨⟨Z1289,(R (R Z6027 u68 68) u122 122),Z1289,Z1289⟩,(R u49 Z2524 49),Z3810,(R Z5010 u96 96)⟩,⟨⟨(R u49 (R u1 Z1678 1) 49),(R Z6808 u68 68),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z3056 127),Z4160,Z5161⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15888 ok15888)
