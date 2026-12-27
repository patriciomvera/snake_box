import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s38722 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326211) (lf 1044956066809110620) (lf 57349)) (node (lf 88255274378863047984037892) (lf 13825761358) (lf 8117477228414757322822) (lf 88255274378863047984037892)) (node (lf 44535388921869) (lf 92364077596712) (lf 44535388921869) (lf 44535388921869)) (node (lf 1892455) (lf 9150566958536455831630) (lf 1892455) (lf 1892455))) (node (node (lf 2885804043) (lf 3391803) (lf 7748371182666264117268) (lf 2885804043)) (node (lf 24741897609229) (lf 1080977173353726030) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410819158163) (lf 981879282807177260) (lf 120410819158163) (lf 120410819158163)) (node (lf 138554170441900) (lf 738671709124853780) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 10182728842672787832836) (lf 3342685) (lf 8560118002699601379364) (lf 10182728842672787832836)) (node (lf 1107986125593821334) (lf 10201137176) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16711852185) (lf 113262180548666) (lf 16711852185) (lf 16711852185)) (node (lf 9298276040563618513108) (lf 1099000915765919782) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1286173) (lf 927848735823216664) (lf 1044938474622779440) (lf 1286173)) (node (lf 1614019) (lf 131951865233436) (lf 1614019) (lf 1614019)) (node (lf 9298167940976811344028) (lf 8265069188806141919290) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 68727329235005) (lf 1044957721445335096) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1597575) (lf 3490073) (lf 7674584201973245181964) (lf 1597575)) (node (lf 127005875314855) (lf 16643981347) (lf 8560280156475442823248) (lf 127005875314855)) (node (lf 114912858300615) (lf 9298086847040151207976) (lf 114912858300615) (lf 114912858300615)) (node (lf 66527500755017) (lf 8855446079352376918102) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 9887797112474035109892) (lf 3260743) (lf 7231952420594004721684) (lf 9887797112474035109892)) (node (lf 846771849111306380) (lf 1080987066810892384) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 64327135158293) (lf 9298122878036193493036) (lf 64327135158293) (lf 64327135158293)) (node (lf 1974385) (lf 1004417076045676564) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 3260777) (lf 8117513238520078680100) (lf 1237015)) (node (lf 1116994424628641944) (lf 1008889885857742872) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 121510733439131) (lf 13825065036) (lf 121510733439131) (lf 121510733439131)) (node (lf 16577781975) (lf 1044928579018416170) (lf 16577781975) (lf 16577781975))) (node (node (lf 86322065875085) (lf 927848736091652124) (lf 1098989367538040880) (lf 86322065875085)) (node (lf 125357547602052) (lf 1116978477548535836) (lf 125357547602052) (lf 125357547602052)) (node (lf 12986944728738600452128) (lf 1008922871206674504) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 16980549821) (lf 909834883244310596) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1351813) (lf 3227941) (lf 891789696731316236) (lf 1351813)) (node (lf 57728185999397) (lf 927848738104918074) (lf 57728185999397) (lf 57728185999397)) (node (lf 53331750412365) (lf 783720897994670124) (lf 53331750412365) (lf 53331750412365)) (node (lf 132506789388457) (lf 127558314950719) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1171591) (lf 3490125) (lf 8117513229723985657876) (lf 1171591)) (node (lf 1369121227842879528) (lf 6420223625954293252120) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14832803989) (lf 119858445107246) (lf 14832803989) (lf 14832803989)) (node (lf 1153054011731804368) (lf 1004403882979688484) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 7896026202252887867526) (lf 3375481) (lf 8560172046994641551398) (lf 7896026202252887867526)) (node (lf 1126003273486450842) (lf 8043735262827291246616) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 68725987057755) (lf 131955623329876) (lf 68725987057755) (lf 68725987057755)) (node (lf 136905775456441) (lf 122609640030256) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 270359) (lf 13087637548) (lf 9002893914660080746552) (lf 270359)) (node (lf 963883583311200390) (lf 6420241649148895789096) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1892581) (lf 1080977167783411788) (lf 1892581) (lf 1892581)) (node (lf 2105583) (lf 945864779774967878) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1368199) (lf 3211569) (lf 7674737324360576057356) (lf 1368199)) (node (lf 90068884478223274941366282) (lf 138551552344136) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16174948559) (lf 819749695282135084) (lf 16174948559) (lf 16174948559)) (node (lf 16040943819) (lf 882782499154460684) (lf 16040943819) (lf 16040943819))) (node (node (lf 3422773267) (lf 3293523) (lf 7231889378995314442276) (lf 3422773267)) (node (lf 8929061901273685835922) (lf 7600833261072361553944) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16577650899) (lf 8855364992568851546158) (lf 16577650899) (lf 16577650899)) (node (lf 9224480056519836713138) (lf 1098968476817285156) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269787) (lf 3408255) (lf 1044928579018031146) (lf 1269787)) (node (lf 16980091037) (lf 774704902915325980) (lf 16980091037) (lf 16980091037)) (node (lf 68725718556701) (lf 138554572243056) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389615707) (lf 1044932977064927282) (lf 8389615707) (lf 8389615707))) (node (node (lf 122056126677134) (lf 878304193596047406) (lf 9002902928456405270596) (lf 122056126677134)) (node (lf 50032947060747) (lf 8264925063722461151272) (lf 50032947060747) (lf 50032947060747)) (node (lf 7852597349) (lf 1135026961187029068) (lf 7852597349) (lf 7852597349)) (node (lf 17249050873) (lf 1098989367538212938) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 90119) (lf 3244301) (lf 1099005860212703327) (lf 90119)) (node (lf 1026915284316102818) (lf 14228676692) (lf 9003002008747719229510) (lf 1026915284316102818)) (node (lf 51132727140421) (lf 1080956277062434856) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040927463) (lf 9150666037728258162766) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476770955) (lf 3277117) (lf 7231871355800711905300) (lf 11476770955)) (node (lf 33538393350157) (lf 1080980471888609364) (lf 33538393350157) (lf 33538393350157)) (node (lf 133605361344659) (lf 1135001672419475500) (lf 133605361344659) (lf 133605361344659)) (node (lf 7584210991) (lf 81370236190740) (lf 7584210991) (lf 7584210991))) (node (node (lf 10182981046450943836164) (lf 3440993) (lf 7674728330355460833316) (lf 10182981046450943836164)) (node (lf 66524279136281) (lf 117657945423896) (lf 66524279136281) (lf 66524279136281)) (node (lf 1117015867253227672) (lf 123157785346106) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 1135041812513980628) (lf 1004406082405629994) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 51129505521685) (lf 1080947480969109528) (lf 945863679390810160) (lf 51129505521685)) (node (lf 1613893) (lf 8855256896282189807644) (lf 1613893) (lf 1613893)) (node (lf 1826911) (lf 119852807848008) (lf 1826911) (lf 1826911)) (node (lf 14020102025498824769596) (lf 1004410481660166204) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 1335443) (lf 3440925) (lf 7231871351402665394188) (lf 1335443)) (node (lf 8486285992611741450374) (lf 16912769148) (lf 9003056064037875679324) (lf 8486285992611741450374)) (node (lf 114912858267791) (lf 9150539916047970631720) (lf 114912858267791) (lf 114912858267791)) (node (lf 66527500738633) (lf 9150593986731289870426) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11610988683) (lf 3408201) (lf 7674728321559367811092) (lf 11610988683)) (node (lf 91277957943850287122137102) (lf 1135030264486920288) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327135043605) (lf 8855446056262632734764) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577380161132323209264) (lf 1004423673115541524) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 5838675991) (lf 3375473) (lf 828753594659766310) (lf 5838675991)) (node (lf 94905178124558541550665754) (lf 954846689524023320) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003407855819) (lf 15033172044) (lf 138003407855819) (lf 138003407855819)) (node (lf 2039929) (lf 101161445556272) (lf 2039929) (lf 2039929))) (node (node (lf 121506572230797) (lf 1008895937198424092) (lf 1098992666072973360) (lf 121506572230797)) (node (lf 56630151028807) (lf 8265069172313467502620) (lf 56630151028807) (lf 56630151028807)) (node (lf 15101305041) (lf 1117010363385823304) (lf 15101305041) (lf 15101305041)) (node (lf 1056891) (lf 945863680263340100) (lf 1056891) (lf 1056891)))) (node (node (node (lf 13221601413) (lf 3162407) (lf 1044912086343614476) (lf 13221601413)) (node (lf 101716168335525) (lf 10939367496) (lf 101716168335525) (lf 101716168335525)) (node (lf 62128917192783) (lf 9297942734051098345516) (lf 62128917192783) (lf 62128917192783)) (node (lf 1080992019110461608) (lf 1004392886252634124) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13892706443) (lf 3457359) (lf 9003001981259928535060) (lf 13892706443)) (node (lf 1466419) (lf 7600815246673852039192) (lf 1466419) (lf 1466419)) (node (lf 134705007206597) (lf 138550143057966) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852679219) (lf 891802892548751396) (lf 7852679219) (lf 7852679219))) (node (node (lf 1261038683667218452) (lf 3506553) (lf 7674755353052736733222) (lf 1261038683667218452)) (node (lf 33539064438813) (lf 8855446045267516456984) (lf 33539064438813) (lf 33539064438813)) (node (lf 51133398294557) (lf 123159664394326) (lf 51133398294557) (lf 51133398294557)) (node (lf 141303956283577) (lf 127558314950704) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 221207) (lf 927836092177694764) (lf 8560226100085774745656) (lf 221207)) (node (lf 44535120453701) (lf 774711499985092648) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876131) (lf 981901273039798348) (lf 1876131) (lf 1876131)) (node (lf 2056415) (lf 1044943972181205062) (lf 2056415) (lf 2056415)))) (node (node (node (lf 11208417415) (lf 3162419) (lf 8560199054298754662412) (lf 11208417415)) (node (lf 129204361732267) (lf 119857706909772) (lf 129204361732267) (lf 129204361732267)) (node (lf 50033618231379) (lf 9150404810258172526636) (lf 50033618231379) (lf 50033618231379)) (node (lf 15772246187) (lf 909804096918732812) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013707411) (lf 3424599) (lf 801730896981262372) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 9150359763266782461976) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16577650839) (lf 12214403126) (lf 16577650839) (lf 16577650839)) (node (lf 68727597867093) (lf 1004403883113906214) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 6107144219) (lf 756694357796782104) (lf 7674755355251759988778) (lf 6107144219)) (node (lf 516143) (lf 9150359765465805717532) (lf 516143) (lf 516143)) (node (lf 123709890978005) (lf 963870381587365942) (lf 123709890978005) (lf 123709890978005)) (node (lf 8255135803) (lf 882806688410271800) (lf 8255135803) (lf 8255135803))) (node (node (lf 303139) (lf 1008901984982138926) (lf 8560199085085080240196) (lf 303139)) (node (lf 99740291179273090748661770) (lf 11274879016) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7852564517) (lf 1117024657037197388) (lf 7852564517) (lf 7852564517)) (node (lf 17249018097) (lf 990906273606893648) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1106053) (lf 3178773) (lf 9002677717688710758412) (lf 1106053)) (node (lf 1368103) (lf 15033172003) (lf 8560226109981379395658) (lf 1368103)) (node (lf 12249052440094493458444) (lf 1008898681950797864) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16040911047) (lf 8265123246295321624660) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476885643) (lf 3195205) (lf 765693303735009300) (lf 11476885643)) (node (lf 11611234469) (lf 1008923975214694486) (lf 11611234469) (lf 11611234469)) (node (lf 8929206032956583854226) (lf 8265069181109560524844) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16175194319) (lf 1004406080929234964) (lf 16175194319) (lf 16175194319))) (node (node (lf 86321931657349) (lf 3539297) (lf 9002893903664964468772) (lf 86321931657349)) (node (lf 12416639145) (lf 136349643374616) (lf 12416639145) (lf 12416639145)) (node (lf 1794139) (lf 13825065032) (lf 1794139) (lf 1794139)) (node (lf 8121147447) (lf 1004411579963850794) (lf 8121147447) (lf 8121147447))) (node (node (lf 51131384569877) (lf 10469269532) (lf 909835981346619440) (lf 51131384569877)) (node (lf 46734412128261) (lf 981870486714122268) (lf 46734412128261) (lf 46734412128261)) (node (lf 778319) (lf 138546787221576) (lf 778319) (lf 778319)) (node (lf 16980599005) (lf 936852082962071612) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 1409392645) (lf 3359007) (lf 6936741460621285212172) (lf 1409392645)) (node (lf 26940786663461) (lf 107214598144054) (lf 26940786663461) (lf 26940786663461)) (node (lf 131405532717199) (lf 8265123222106065813544) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129453998121) (lf 9298240000213807661152) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11611119757) (lf 3539273) (lf 9002893894868871446548) (lf 11611119757)) (node (lf 130853629149350) (lf 6346382606463792283672) (lf 130853629149350) (lf 130853629149350)) (node (lf 14295916693) (lf 9298276000423524368428) (lf 14295916693) (lf 14295916693)) (node (lf 13577380161131920359472) (lf 1099000914557960212) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 10268893319) (lf 3482023) (lf 936839987327270950) (lf 10268893319)) (node (lf 103916399648923) (lf 1080947480969445400) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029675210) (lf 116562057658446) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 13872528070710259515496) (lf 108858027065392) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 121508719730837) (lf 11275624488) (lf 1098999263142838320) (lf 121508719730837)) (node (lf 56630151012359) (lf 8265105201110486532124) (lf 56630151012359) (lf 56630151012359)) (node (lf 843877) (lf 1135026961187029064) (lf 843877) (lf 843877)) (node (lf 1007735) (lf 1044942872669577284) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1105927) (lf 3522857) (lf 7674674273965792755724) (lf 1105927)) (node (lf 15637749927) (lf 116561319460936) (lf 15637749927) (lf 15637749927)) (node (lf 62128917192777) (lf 113261241024556) (lf 62128917192777) (lf 62128917192777)) (node (lf 1925227) (lf 76972189679628) (lf 1925227) (lf 1925227))) (node (node (lf 1171597) (lf 3211601) (lf 6789149506826970382372) (lf 1171597)) (node (lf 102816619585683) (lf 8264898033328603856920) (lf 102816619585683) (lf 102816619585683)) (node (lf 9003002017000365523092) (lf 1008901980485648430) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846332147) (lf 936838888822538276) (lf 16846332147) (lf 16846332147))) (node (node (lf 101715094462613) (lf 3391869) (lf 9002956955159259398182) (lf 101715094462613)) (node (lf 1423205656064000028) (lf 92369446043676) (lf 1423205656064000028) (lf 1423205656064000028)) (node (lf 53332555767885) (lf 123159932829786) (lf 53332555767885) (lf 53332555767885)) (node (lf 17249018089) (lf 1004410480989077554) (lf 17249018089) (lf 17249018089))) (node (node (lf 778263) (lf 1008913530458210348) (lf 7674728343549600366652) (lf 778263)) (node (lf 12101532530700077023300) (lf 8264916056523206393896) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1892515) (lf 981902372551442508) (lf 1892515) (lf 1892515)) (node (lf 1153058960071049438) (lf 936859779543466058) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 1384583) (lf 3359031) (lf 8560226075896518934540) (lf 1384583)) (node (lf 8633859947400709554314) (lf 131952334995532) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102157552558725185994768402) (lf 981879282807144492) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980517093) (lf 945832893937762316) (lf 16980517093) (lf 16980517093))) (node (node (lf 12013756563) (lf 3359067) (lf 891802890870849572) (lf 12013756563)) (node (lf 135802102669479) (lf 783709903146827800) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101255893) (lf 117659958689846) (lf 15101255893) (lf 15101255893)) (node (lf 13724918087124272316500) (lf 1004413778718703654) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12550643867) (lf 10939990040) (lf 9002947950159027896362) (lf 12550643867)) (node (lf 17181409464) (lf 100066027552796) (lf 17181409464) (lf 17181409464)) (node (lf 121510733455517) (lf 1135007169977614390) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980598971) (lf 909828286174543928) (lf 16980598971) (lf 16980598971))) (node (node (lf 1351843) (lf 13087719478) (lf 9002947964452679057476) (lf 1351843)) (node (lf 120410416439435) (lf 117659019165736) (lf 120410416439435) (lf 120410416439435)) (node (lf 15638241477) (lf 8043735292514105196622) (lf 15638241477) (lf 15638241477)) (node (lf 2105585) (lf 1098992666073096272) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 1597573) (lf 3375385) (lf 6936714439023520940044) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 16107044899) (lf 8560280153176907939914) (lf 88859811084653856798556166)) (node (lf 43435743043599) (lf 7822347321140702724136) (lf 43435743043599) (lf 43435743043599)) (node (lf 15503777959) (lf 8265123247394833252438) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155085) (lf 3342661) (lf 945837291111579668) (lf 1155085)) (node (lf 103915460010125) (lf 1008926176385433690) (lf 103915460010125) (lf 103915460010125)) (node (lf 64327672045651) (lf 8855392013067104190508) (lf 64327672045651) (lf 64327672045651)) (node (lf 16040911055) (lf 1004411578487455764) (lf 16040911055) (lf 16040911055))) (node (node (lf 954848893111279762) (lf 3309923) (lf 8117477209723059650596) (lf 954848893111279762)) (node (lf 136901614297241) (lf 9297996766251510611992) (lf 136901614297241) (lf 136901614297241)) (node (lf 104576584825608357357961242) (lf 15033172040) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130775) (lf 945849386612178986) (lf 16712130775) (lf 16712130775))) (node (node (lf 85837127663781805736280084) (lf 878301993364799516) (lf 936859778536783920) (lf 85837127663781805736280084)) (node (lf 97926681115941660810297348) (lf 963856087936237596) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1827023) (lf 1008919572671742024) (lf 1827023) (lf 1827023)) (node (lf 17249050845) (lf 1004423675799896124) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 4630683653) (lf 3490079) (lf 8560054939110678544396) (lf 4630683653)) (node (lf 57727649128487) (lf 981891933365026870) (lf 57727649128487) (lf 57727649128487)) (node (lf 8781650092566125265038) (lf 9150666016837537234984) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 108807456308923179341512744) (lf 122606552866852) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 3154239495) (lf 3260747) (lf 8117477200926966628372) (lf 3154239495)) (node (lf 26941189365801) (lf 8043483061248158040088) (lf 26941189365801) (lf 26941189365801)) (node (lf 117112149942421) (lf 11677564974) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248952553) (lf 90166329212964) (lf 17248952553) (lf 17248952553))) (node (node (lf 14429642899) (lf 3277173) (lf 8560118003799113007142) (lf 14429642899)) (node (lf 138001394393243) (lf 8043708241229526974488) (lf 138001394393243) (lf 138001394393243)) (node (lf 9224371956382669815962) (lf 131955220676686) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905775554793) (lf 114354578513968) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 990895282651873428) (lf 1008898686447255592) (lf 7453367412465659838520) (lf 990895282651873428)) (node (lf 98531217821735768159698950) (lf 9298140883638609985564) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 942183) (lf 954876376337989708) (lf 942183) (lf 942183)) (node (lf 974943) (lf 909835982755938374) (lf 974943) (lf 974943)))) (node (node (node (lf 4764917767) (lf 3359023) (lf 7748515293456293724172) (lf 4764917767)) (node (lf 1044936279962468516) (lf 123156241842248) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12396716473473078771788) (lf 123156845821996) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 1958123) (lf 828739303625916428) (lf 1958123) (lf 1958123))) (node (node (lf 1204243) (lf 3162451) (lf 8560036937906308562980) (lf 1204243)) (node (lf 837769598262853778) (lf 94568200896536) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12617996332616565440534) (lf 963865983540887598) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577880243) (lf 990882084351082532) (lf 16577880243) (lf 16577880243))) (node (node (lf 12416393365) (lf 3506557) (lf 828755793683021866) (lf 12416393365)) (node (lf 103916399599773) (lf 8264898035527627112476) (lf 103916399599773) (lf 103916399599773)) (node (lf 53332555702301) (lf 131956428636256) (lf 53332555702301) (lf 53332555702301)) (node (lf 9445854497302812360888) (lf 936846585403932722) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1826971) (lf 11677491246) (lf 7748542341442337062972) (lf 1826971)) (node (lf 1663051) (lf 95668786282536) (lf 1663051) (lf 1663051)) (node (lf 1990851) (lf 1135024762163740748) (lf 1990851) (lf 1990851)) (node (lf 8658067553) (lf 990902975072010314) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 92369178378372) (lf 3178809) (lf 6125057704176870785044) (lf 92369178378372)) (node (lf 26941055131685) (lf 963883583041880142) (lf 26941055131685) (lf 26941055131685)) (node (lf 120410953392339) (lf 1135001672419442732) (lf 120410953392339) (lf 120410953392339)) (node (lf 138554573144292) (lf 1044912086343999500) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 1220629) (lf 3539291) (lf 990882084149395492) (lf 1220629)) (node (lf 828762948696850582) (lf 9150368770466037219352) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15101255833) (lf 136351656640566) (lf 15101255833) (lf 15101255833)) (node (lf 139104664576213) (lf 990883183862710310) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12550627467) (lf 107212584845336) (lf 1044932977064558640) (lf 12550627467)) (node (lf 565315) (lf 116558702215196) (lf 565315) (lf 565315)) (node (lf 139103322218653) (lf 954865381221662778) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846250171) (lf 1004418177973239864) (lf 16846250171) (lf 16846250171))) (node (node (lf 24741763391493) (lf 1597512) (lf 8560280149878373056580) (lf 24741763391493)) (node (lf 1053962173196812426) (lf 136350717116456) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1876133) (lf 8855401038958056620110) (lf 1876133) (lf 1876133)) (node (lf 3219847) (lf 1044950569250971730) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 1044957723861254236) (lf 90117)) (node (lf 10773348921001831055364) (lf 13826023502) (lf 8117504250012521594950) (lf 10773348921001831055364)) (node (lf 51132458688581) (lf 927833887450136616) (lf 51132458688581) (lf 51132458688581)) (node (lf 7047274567) (lf 9298140911126400680014) (lf 7047274567) (lf 7047274567))) (node (node (lf 5033517067) (lf 3440955) (lf 8117306064141126238228) (lf 5033517067)) (node (lf 33538124898317) (lf 1135020368882270286) (lf 33538124898317) (lf 33538124898317)) (node (lf 133605361377491) (lf 1008900880974053420) (lf 133605361377491) (lf 133605361377491)) (node (lf 138554573095084) (lf 1004392886789505044) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 83418980732527781374738436) (lf 3318163) (lf 7674692301558441803812) (lf 83418980732527781374738436)) (node (lf 1515577) (lf 10201169944) (lf 1515577) (lf 1515577)) (node (lf 16711950489) (lf 116560715481146) (lf 16711950489) (lf 16711950489)) (node (lf 1135043461982863588) (lf 93464864096298) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 15944730714125) (lf 954852741401444376) (lf 891820483057057840) (lf 15944730714125)) (node (lf 1630403) (lf 136349911810076) (lf 1630403) (lf 1630403)) (node (lf 1135030266232520860) (lf 113254932774984) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 14020102025499227619420) (lf 1098979471933562936) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 1204363) (lf 3522841) (lf 8117306059743079727116) (lf 1204363)) (node (lf 127005875364007) (lf 16644333688) (lf 9003056057440805912656) (lf 127005875364007)) (node (lf 131405666967755) (lf 8043735271623384268840) (lf 131405666967755) (lf 131405666967755)) (node (lf 66527500754985) (lf 9298167937122211463254) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 9887797121270128132100) (lf 3293511) (lf 7748461254658811691028) (lf 9887797121270128132100)) (node (lf 1433647) (lf 1080987068958376032) (lf 1433647) (lf 1433647)) (node (lf 64327672045637) (lf 8265123224305089069100) (lf 64327672045637) (lf 64327672045637)) (node (lf 62129856716849) (lf 945837291984273428) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1677910035) (lf 3309929) (lf 9003001990056021557284) (lf 1677910035)) (node (lf 1531963) (lf 1080947480969412632) (lf 1531963) (lf 1531963)) (node (lf 138003542139083) (lf 14227767372) (lf 138003542139083) (lf 138003542139083)) (node (lf 16577781943) (lf 1044957720505810986) (lf 16577781943) (lf 16577781943))) (node (node (lf 103914386186389) (lf 963877533110681628) (lf 945870276460675120) (lf 103914386186389)) (node (lf 1026937276495052932) (lf 1134992876326453276) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 12987084341976450695200) (lf 1135023662652096584) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139104664395965) (lf 1004413780731969604) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1613957) (lf 3260709) (lf 909804095509233676) (lf 1613957)) (node (lf 57728186064937) (lf 981891933633462330) (lf 57728186064937) (lf 57728186064937)) (node (lf 62127843434573) (lf 783720898263105580) (lf 62127843434573) (lf 62127843434573)) (node (lf 136905372803241) (lf 666609717040283660) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1433743) (lf 3359055) (lf 8560235087493820203028) (lf 1433743)) (node (lf 1369155862660497452) (lf 92369177608216) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 16443416773) (lf 123156980039726) (lf 16443416773) (lf 16443416773)) (node (lf 1990771) (lf 1004406082002976804) (lf 1990771) (lf 1990771))) (node (node (lf 1253401) (lf 3408249) (lf 9002893904764476096550) (lf 1253401)) (node (lf 1126003273486385306) (lf 8855401009271242670104) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 53332555816989) (lf 136353669906516) (lf 53332555816989) (lf 53332555816989)) (node (lf 16712130745) (lf 120952655151152) (lf 16712130745) (lf 16712130745))) (node (node (lf 270351) (lf 878304193461829676) (lf 7674737348549831868472) (lf 270351)) (node (lf 1035941177349128326) (lf 94569274638376) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1925349) (lf 1117005965339246668) (lf 1925349) (lf 1925349)) (node (lf 2105567) (lf 1004418178912763974) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1630343) (lf 3244337) (lf 7674755338759085572108) (lf 1630343)) (node (lf 90068884532266470469812234) (lf 113262784528460) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16175079633) (lf 7896026213243641315372) (lf 16175079633) (lf 16175079633)) (node (lf 16040943787) (lf 1004410478438940684) (lf 16040943787) (lf 16040943787))) (node (node (lf 5570453523) (lf 3342675) (lf 7305676355290286866468) (lf 5570453523)) (node (lf 1499191) (lf 7895981166252251250712) (lf 1499191) (lf 1499191)) (node (lf 14430134423) (lf 8855446057362144362542) (lf 14430134423) (lf 14430134423)) (node (lf 2007157) (lf 1099000915631702052) (lf 2007157) (lf 2007157))) (node (node (lf 1946378259) (lf 3441023) (lf 7674692304856976687146) (lf 1946378259)) (node (lf 1135011022429847708) (lf 7600833263271384809500) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 68725718491165) (lf 138555109113976) (lf 68725718491165) (lf 68725718491165)) (node (lf 8389615675) (lf 1044957721042681906) (lf 8389615675) (lf 8389615675))) (node (node (lf 2214830105) (lf 107214061273134) (lf 7674755369545411149892) (lf 2214830105)) (node (lf 58829979639883) (lf 9150368779262130241576) (lf 58829979639883) (lf 58829979639883)) (node (lf 7047258181) (lf 1080987063388209228) (lf 7047258181) (lf 7047258181)) (node (lf 17249050865) (lf 1099000918181838922) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 155655) (lf 3260685) (lf 1099005867393450088) (lf 155655)) (node (lf 8412490009117514285188) (lf 14362001475) (lf 9003056051943247773766) (lf 8412490009117514285188)) (node (lf 44535388872717) (lf 1134999473396187176) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577798375) (lf 9298239990318203011150) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624254603) (lf 3350935) (lf 7748380189865518874644) (lf 13624254603)) (node (lf 33538124849165) (lf 1117009266760155220) (lf 33538124849165) (lf 33538124849165)) (node (lf 8929206034056162730178) (lf 7822347323339725979692) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7449731119) (lf 122605479002132) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182981046451145187332) (lf 3473761) (lf 7748515306650433257508) (lf 10182981046451145187332)) (node (lf 66524279021593) (lf 119856968712216) (lf 66524279021593) (lf 66524279021593)) (node (lf 136353804877976) (lf 131953878499386) (lf 136353804877976) (lf 136353804877976)) (node (lf 1135043461982748884) (lf 882798991828877354) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 51129505521677) (lf 1080947480969371672) (lf 990899676335603760) (lf 51129505521677)) (node (lf 46734412161093) (lf 837755297698627612) (lf 46734412161093) (lf 46734412161093)) (node (lf 794719) (lf 123151745384520) (lf 794719) (lf 794719)) (node (lf 16980599029) (lf 1004411581171810364) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 1597587) (lf 3473693) (lf 7674593209172499939340) (lf 1597587)) (node (lf 8486322021408760414342) (lf 16913031292) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 131405666967695) (lf 9298113868637915480104) (lf 131405666967695) (lf 131405666967695)) (node (lf 57731139051561) (lf 9150666044325327929434) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 95118293049483) (lf 3424585) (lf 7748515297854340235284) (lf 95118293049483)) (node (lf 91277957943849737030778894) (lf 1117024662070427760) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14832804051) (lf 9150593961442522431532) (lf 14832804051) (lf 14832804051)) (node (lf 13577312605488242360368) (lf 1044916484390510612) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5838659603) (lf 3408241) (lf 882796790993518630) (lf 5838659603)) (node (lf 94905178124558541550600218) (lf 963853888912982040) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 120410684874907) (lf 16107044940) (lf 120410684874907) (lf 120410684874907)) (node (lf 66528440393833) (lf 122607894986800) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 121508719730843) (lf 1135014318951071772) (lf 1044950569250865200) (lf 121508719730843)) (node (lf 56630687899719) (lf 8043735265026314502172) (lf 56630687899719) (lf 56630687899719)) (node (lf 17248821469) (lf 1135024762163740744) (lf 17248821469) (lf 17248821469)) (node (lf 1056887) (lf 1004418178778546244) (lf 1056887) (lf 1056887)))) (node (node (node (lf 11074183301) (lf 3309863) (lf 1098955282677366796) (lf 11074183301)) (node (lf 11342766245) (lf 13086851144) (lf 11342766245) (lf 11342766245)) (node (lf 53331750395977) (lf 100067101294636) (lf 53331750395977) (lf 53331750395977)) (node (lf 1117020816129425576) (lf 747674510333100044) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11745222791) (lf 3490127) (lf 9003056024455457079316) (lf 11745222791)) (node (lf 11289668611578869858322) (lf 7822176175558769311768) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 121510330671253) (lf 819750794525327406) (lf 121510330671253) (lf 121510330671253)) (node (lf 8255332403) (lf 1004411579561197604) (lf 8255332403) (lf 8255332403))) (node (node (lf 1261038684137005078) (lf 3187075) (lf 8560199068592405823526) (lf 1261038684137005078)) (node (lf 68723570860061) (lf 9150666008041444212760) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718605901) (lf 131955757547606) (lf 68725718605901) (lf 68725718605901)) (node (lf 16712114409) (lf 134148203995184) (lf 16712114409) (lf 16712114409))) (node (node (lf 221199) (lf 927848737165393964) (lf 9002956965054864048184) (lf 221199)) (node (lf 57729259987013) (lf 7600833269868454576168) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925351) (lf 1008922871206674508) (lf 1925351) (lf 1925351)) (node (lf 2023663) (lf 1044957722384859206) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13355901063) (lf 3277107) (lf 9002920912068589207564) (lf 13355901063)) (node (lf 102815948431499) (lf 119859854393420) (lf 102815948431499) (lf 102815948431499)) (node (lf 63228026216531) (lf 9297978762848117375020) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980517099) (lf 1004413776973873164) (lf 16980517099) (lf 16980517099))) (node (node (lf 14161191059) (lf 3473751) (lf 828752495148138532) (lf 14161191059)) (node (lf 93696104730988573316399126) (lf 95667712540696) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804116164807) (lf 12214435894) (lf 135804116164807) (lf 135804116164807)) (node (lf 112434676557187077582389332) (lf 882796792805621798) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 6107389979) (lf 756688304778575896) (lf 8117477213021594533930) (lf 6107389979)) (node (lf 17248526521) (lf 95667980976156) (lf 17248526521) (lf 17248526521)) (node (lf 139103322218715) (lf 1008906378532159542) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599027) (lf 1004410481391730744) (lf 16980599027) (lf 16980599027))) (node (node (lf 319523) (lf 1008913530592428078) (lf 9002920942854914785348) (lf 319523)) (node (lf 99740291233316286277107722) (lf 11274911784) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 6778560549) (lf 1135039055815114828) (lf 6778560549) (lf 6778560549)) (node (lf 17249018081) (lf 1004423677142073424) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1138821) (lf 3277077) (lf 6125057699778824273932) (lf 1138821)) (node (lf 30239724216359) (lf 15033720928) (lf 9002947967751213940810) (lf 30239724216359)) (node (lf 12249052440094493409292) (lf 1080956277062467624) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16040911015) (lf 8855419056655101018196) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624369291) (lf 3227973) (lf 9002776801278559600660) (lf 13624369291)) (node (lf 103915460059277) (lf 1008923977362178134) (lf 103915460059277) (lf 103915460059277)) (node (lf 8929206034056095482002) (lf 9150512896649229615148) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16175194287) (lf 882786897200971796) (lf 16175194287) (lf 16175194287))) (node (node (lf 117108525703317) (lf 3162467) (lf 7674737337554715590692) (lf 117108525703317)) (node (lf 12416639129) (lf 138548666662936) (lf 12416639129) (lf 12416639129)) (node (lf 51133398278219) (lf 14227767368) (lf 51133398278219) (lf 51133398278219)) (node (lf 7986667575) (lf 909820589593149482) (lf 7986667575) (lf 7986667575))) (node (node (lf 51131384569869) (lf 10940022812) (lf 936857579513495600) (lf 51131384569869)) (node (lf 97926681115943860034904130) (lf 1008892084880998428) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1843423) (lf 954876376337989704) (lf 1843423) (lf 1843423)) (node (lf 16980598973) (lf 945859282216828988) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 2483134469) (lf 3408159) (lf 7231889365801174908940) (lf 2483134469)) (node (lf 31338833174565) (lf 927848737836482614) (lf 31338833174565) (lf 31338833174565)) (node (lf 8781650092566125297862) (lf 8855446054063609479208) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 66527500509225) (lf 9298276029010826690656) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 774704907278172292) (lf 3162443) (lf 7674737328758622568468) (lf 774704907278172292)) (node (lf 130853629149326) (lf 85772107743256) (lf 130853629149326) (lf 130853629149326)) (node (lf 134705007206611) (lf 100067235512366) (lf 134705007206611) (lf 134705007206611)) (node (lf 16175194345) (lf 1004393987374891044) (lf 16175194345) (lf 16175194345))) (node (node (lf 12282175639) (lf 3506545) (lf 1044926379994775590) (lf 12282175639)) (node (lf 138001394393267) (lf 1134990677303197720) (lf 138001394393267) (lf 138001394393267)) (node (lf 8191345281055680184474) (lf 117661569302606) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 13872528070710259515448) (lf 122608834625584) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 121508719730829) (lf 819747502097350696) (lf 1099005860212703280) (lf 121508719730829)) (node (lf 98531217821735768226848834) (lf 8855401011470265925660) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 876645) (lf 1080987063388209224) (lf 876645) (lf 876645)) (node (lf 1007727) (lf 1044957722250641476) (lf 1007727) (lf 1007727)))) (node (node (node (lf 2617368583) (lf 3162411) (lf 7305793435686459179020) (lf 2617368583)) (node (lf 12416524453) (lf 117658683621448) (lf 12416524453) (lf 12416524453)) (node (lf 101553901350691461298487368) (lf 116559775957036) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 7449960523) (lf 122604942131212) (lf 7449960523) (lf 7449960523))) (node (node (lf 1712271) (lf 3244369) (lf 7231871364596804927524) (lf 1712271)) (node (lf 133603213631667) (lf 9150341748868272947224) (lf 133603213631667) (lf 133603213631667)) (node (lf 1761367) (lf 1080959575597318190) (lf 1761367) (lf 1761367)) (node (lf 16443662547) (lf 1004417077119418404) (lf 16443662547) (lf 16443662547))) (node (node (lf 10268893333) (lf 3416479) (lf 8560280133385698639910) (lf 10268893333)) (node (lf 12685107373) (lf 756690504137375772) (lf 12685107373) (lf 12685107373)) (node (lf 68725987057749) (lf 131956025983066) (lf 68725987057749) (lf 68725987057749)) (node (lf 141303956185273) (lf 1004411580500721714) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 86441664369572614215221262) (lf 1080958479508570156) (lf 8560172059089269456956) (lf 86441664369572614215221262)) (node (lf 1477224663142154308) (lf 8855211866882985787432) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1990891) (lf 1008923970718318668) (lf 1990891) (lf 1990891)) (node (lf 2105473) (lf 1004417079669555274) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1253509) (lf 3424567) (lf 9002947933666353479692) (lf 1253509)) (node (lf 8633913990596238000266) (lf 131954482479180) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 102158438002440724053245970) (lf 1008900880974020652) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175112365) (lf 1004418175020449804) (lf 16175112365) (lf 16175112365))) (node (node (lf 14161240211) (lf 3391835) (lf 909817289648767012) (lf 14161240211)) (node (lf 100617327796375) (lf 7600842268271616311320) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711868629) (lf 119858981978166) (lf 16711868629) (lf 16711868629)) (node (lf 13724936101522781798484) (lf 936839988334166054) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14698127515) (lf 10201096216) (lf 9003001993354556440618) (lf 14698127515)) (node (lf 2097340) (lf 10469572636) (lf 2097340) (lf 2097340)) (node (lf 139103053766813) (lf 8265123229802647207990) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846315739) (lf 1004413779926663224) (lf 16846315739) (lf 16846315739))) (node (node (lf 1368227) (lf 12483584058) (lf 8117513256112264724548) (lf 1368227)) (node (lf 1053962173398212802) (lf 119858042454056) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15638241445) (lf 8265096221399022469198) (lf 15638241445) (lf 15638241445)) (node (lf 2105569) (lf 1099000918584492112) (lf 2105569) (lf 2105569))))) (node (node (node (node (lf 1138823) (lf 3408153) (lf 7231862344203410636812) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 16107462768) (lf 9003002010946742485066) (lf 88859811120682653817520134)) (node (lf 100949364644900102929465414) (lf 8265069178910537269288) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9076870068535266164902) (lf 8855419057754612645974) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42333143932939) (lf 3162439) (lf 990873288056373268) (lf 42333143932939)) (node (lf 12684992677) (lf 1080983768276009050) (lf 12684992677) (lf 12684992677)) (node (lf 51132995624981) (lf 9150539918246993887276) (lf 51132995624981) (lf 51132995624981)) (node (lf 16040911023) (lf 909808494965243924) (lf 16040911023) (lf 16040911023))) (node (node (lf 954846693886673028) (lf 3342691) (lf 8560199067492894195748) (lf 954846693886673028)) (node (lf 12416524441) (lf 83567984574488) (lf 12416524441) (lf 12416524441)) (node (lf 104576584825608357357895706) (lf 16107044936) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130743) (lf 1004418177033715754) (lf 16712130743) (lf 16712130743))) (node (node (lf 85837127663781805736280076) (lf 878304192388087836) (lf 945866977925742640) (lf 85837127663781805736280076)) (node (lf 97926681115943859833552900) (lf 981870486714155036) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843297) (lf 1135020364117164104) (lf 1843297) (lf 1843297)) (node (lf 17249050813) (lf 1044957721713770556) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 4630814725) (lf 3522847) (lf 828739301008605196) (lf 4630814725)) (node (lf 57728185999399) (lf 1008913531129298998) (lf 57728185999399) (lf 57728185999399)) (node (lf 8781650092016033906830) (lf 9298275998224501112872) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 108807751456828358694338600) (lf 14965792816) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5301723143) (lf 3342667) (lf 9002920916466635718676) (lf 5301723143)) (node (lf 62125695688749) (lf 8855139800492854706200) (lf 62125695688749) (lf 62125695688749)) (node (lf 134704470319253) (lf 113261375242286) (lf 134704470319253) (lf 134704470319253)) (node (lf 16175145169) (lf 122606552743972) (lf 16175145169) (lf 16175145169))) (node (node (lf 12282159239) (lf 3309941) (lf 7453367402570055188518) (lf 12282159239)) (node (lf 102816351084699) (lf 8265069170114444247064) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810525) (lf 136353267253326) (lf 1810525) (lf 1810525)) (node (lf 16712130805) (lf 114355585286192) (lf 16712130805) (lf 16712130805))) (node (node (lf 990895282651873420) (lf 1080956280485314600) (lf 7674728341350577111096) (lf 990895282651873420)) (node (lf 127008023109831) (lf 8855446047466539712540) (lf 127008023109831) (lf 127008023109831)) (node (lf 942187) (lf 963883575726948428) (lf 942187) (lf 942187)) (node (lf 115457138689183988937637950) (lf 1004413780866187334) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4765048839) (lf 3457327) (lf 8117450174931155845132) (lf 4765048839)) (node (lf 1400875) (lf 123158389325896) (lf 1400875) (lf 1400875)) (node (lf 12396716473473078771784) (lf 131952938975276) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 2056427) (lf 1004403881369075724) (lf 2056427) (lf 2056427))) (node (node (lf 1543675923) (lf 3195219) (lf 9002758795676143108132) (lf 1543675923)) (node (lf 1089973376620322978) (lf 6715389545532692463640) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12618104422856248672278) (lf 981880382318805038) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846315731) (lf 1004423674189283364) (lf 16846315731) (lf 16846315731))) (node (node (lf 1253525) (lf 3539325) (lf 846770192460939306) (lf 1253525)) (node (lf 139100906021021) (lf 8855193845887406506012) (lf 139100906021021) (lf 139100906021021)) (node (lf 68725987057693) (lf 136354475212896) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056315) (lf 1004417078058942514) (lf 2056315) (lf 2056315))) (node (node (lf 1237135) (lf 13087653934) (lf 9002920938456868274236) (lf 1237135)) (node (lf 50033081294923) (lf 6715398561528040243240) (lf 50033081294923) (lf 50033081294923)) (node (lf 1990819) (lf 1008926169741606988) (lf 1990819) (lf 1990819)) (node (lf 8658034801) (lf 1004423676739420234) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1138699) (lf 3277113) (lf 738671705970737172) (lf 1138699)) (node (lf 33538393350187) (lf 981897981551394894) (lf 33538393350187) (lf 33538393350187)) (node (lf 133605092925651) (lf 927836086473424940) (lf 133605092925651) (lf 133605092925651)) (node (lf 1135039063198040236) (lf 1044957718492545036) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 15944596496403) (lf 3178845) (lf 1044925280483147812) (lf 15944596496403)) (node (lf 1107986675685277862) (lf 9297942723055982067736) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 16711868569) (lf 138550679928886) (lf 16711868569) (lf 16711868569)) (node (lf 139104933028069) (lf 1004423674323501094) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14698111115) (lf 89620398833688) (lf 936849882931986480) (lf 14698111115)) (node (lf 581699) (lf 117658213859356) (lf 581699) (lf 581699)) (node (lf 139103053717661) (lf 981886979388571706) (lf 139103053717661) (lf 139103053717661)) (node (lf 16846119099) (lf 990893079467360312) (lf 16846119099) (lf 16846119099))) (node (node (lf 55528357437477) (lf 622659) (lf 9003002007648207601732) (lf 55528357437477)) (node (lf 8634058124478159274122) (lf 138549740404776) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443547845) (lf 9150548944137946316878) (lf 16443547845) (lf 16443547845)) (node (lf 3260675) (lf 1044957723190165586) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 155653) (lf 3178765) (lf 1098999263142862940) (lf 155653)) (node (lf 10773348923200854310916) (lf 14227767331) (lf 8560226107782356140102) (lf 10773348923200854310916)) (node (lf 42336231399437) (lf 981877083783888936) (lf 42336231399437) (lf 42336231399437)) (node (lf 7047274535) (lf 8855446074954330406990) (lf 7047274535) (lf 7047274535))) (node (node (lf 9597722763) (lf 3506491) (lf 8560027921910960783380) (lf 9597722763)) (node (lf 33538393350181) (lf 1008922875703066708) (lf 33538393350181) (lf 33538393350181)) (node (lf 120410953375891) (lf 1080958476085723180) (lf 120410953375891) (lf 120410953375891)) (node (lf 1957999) (lf 1004393986301149204) (lf 1957999) (lf 1957999))) (node (node (lf 10182981046451145187346) (lf 3375457) (lf 7305793448880598712356) (lf 10182981046451145187346)) (node (lf 31339772715033) (lf 113259898847256) (lf 31339772715033) (lf 31339772715033)) (node (lf 136354475983060) (lf 117660227125306) (lf 136354475983060) (lf 136354475983060)) (node (lf 1135043461982863572) (lf 122606955397162) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 51129237069845) (lf 954870333587488792) (lf 909834881834975280) (lf 51129237069845)) (node (lf 1663171) (lf 138548935098396) (lf 1663171) (lf 1663171)) (node (lf 1135028616763703452) (lf 116553870311496) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 114852675792889672658288700) (lf 1099000916973879352) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1335435) (lf 3375389) (lf 8560027917512914272268) (lf 1335435)) (node (lf 6715398561535624495238) (lf 16643981379) (lf 9003002015344788996178) (lf 6715398561535624495238)) (node (lf 114912858300559) (lf 8265096200508301541416) (lf 114912858300559) (lf 114912858300559)) (node (lf 57731273269289) (lf 9150666042126304673878) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 81000834017453136196747268) (lf 3342663) (lf 9002839851673342902292) (lf 81000834017453136196747268)) (node (lf 26941189349415) (lf 1117015865977405536) (lf 26941189349415) (lf 26941189349415)) (node (lf 51132995510293) (lf 9150566939844758159404) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129454063665) (lf 1004418175557320724) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1677910023) (lf 3342697) (lf 9003056033251550101540) (lf 1677910023)) (node (lf 33539064487979) (lf 1134990677303164952) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733373595) (lf 14362001484) (lf 121510733373595) (lf 121510733373595)) (node (lf 16577650871) (lf 1098971775352168490) (lf 16577650871) (lf 16577650871))) (node (node (lf 121506572230805) (lf 981870486713819164) (lf 990906273405468720) (lf 121506572230805)) (node (lf 1630279) (lf 7896134290838605381660) (lf 1630279) (lf 1630279)) (node (lf 106390194929471084095471648) (lf 981902372551442504) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 16980353213) (lf 936856481008582724) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 10000375941) (lf 3309861) (lf 936825693676109836) (lf 10000375941)) (node (lf 10920940896786378440740) (lf 1008913531397734458) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 53331750412361) (lf 8264925065921484406828) (lf 53331750412361) (lf 53331750412361)) (node (lf 1117024664621465828) (lf 1004384090159480844) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1695887) (lf 3408207) (lf 9002956945263654748180) (lf 1695887)) (node (lf 1369155862660497448) (lf 756688305114120216) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 14295802005) (lf 131953073193006) (lf 14295802005) (lf 14295802005)) (node (lf 8255348851) (lf 882795693293994020) (lf 8255348851) (lf 8255348851))) (node (node (lf 1261025489527685140) (lf 3424633) (lf 7674737338654227218470) (lf 1261025489527685140)) (node (lf 1126002723126591642) (lf 8265123213309972791320) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 51133398294605) (lf 138552693194836) (lf 51133398294605) (lf 51133398294605)) (node (lf 141303956283625) (lf 122610311200816) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 516129) (lf 94568939323436) (lf 8560181064089500958776) (lf 516129)) (node (lf 1035945575395639430) (lf 6715389554328785485864) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990885) (lf 1135020364117164108) (lf 1990885) (lf 1990885)) (node (lf 2056439) (lf 990900776048754758) (lf 2056439) (lf 2056439)))) (node (node (node (lf 11208351879) (lf 3260721) (lf 7748542315054057996300) (lf 11208351879)) (node (lf 102816082665643) (lf 116561319460940) (lf 102816082665643) (lf 102816082665643)) (node (lf 131956429430990) (lf 8264961094718503436332) (lf 131956429430990) (lf 131956429430990)) (node (lf 16846250187) (lf 891789698409218060) (lf 16846250187) (lf 16846250187))) (node (node (lf 10134659219) (lf 3359063) (lf 7674611236765148987428) (lf 10134659219)) (node (lf 31339772796967) (lf 8264916047727113371672) (lf 31339772796967) (lf 31339772796967)) (node (lf 16577650887) (lf 9150593962542034059310) (lf 16577650887) (lf 16577650887)) (node (lf 68727597867123) (lf 122606686961702) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1946378251) (lf 3506559) (lf 7674728333653995716650) (lf 1946378251)) (node (lf 516155) (lf 8043555121041219354652) (lf 516155) (lf 516155)) (node (lf 105181121531399715726983244) (lf 100060658991158) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 8255332411) (lf 1098976173398679602) (lf 8255332411) (lf 8255332411))) (node (node (lf 6509830173) (lf 927848737299611694) (lf 7748542345840383574084) (lf 6509830173)) (node (lf 99740291233317385855918146) (lf 100066832859176) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7047258149) (lf 1117015860944044108) (lf 7047258149) (lf 7047258149)) (node (lf 17249050849) (lf 945870277333106768) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 155659) (lf 3293453) (lf 666609713886167052) (lf 155659)) (node (lf 1026913085091496068) (lf 14362894422) (lf 7748569370736682729546) (lf 1026913085091496068)) (node (lf 51132727140365) (lf 927833887450169384) (lf 51132727140365) (lf 51132727140365)) (node (lf 15638257863) (lf 8265105231896812109908) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476787339) (lf 3547567) (lf 8560036929110215540756) (lf 11476787339)) (node (lf 11068316686594672508940) (lf 1135023667417153620) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 8043744303020015894674) (lf 7896134299634698403884) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175194347) (lf 1004400583371014164) (lf 16175194347) (lf 16175194347))) (node (node (lf 86321931657363) (lf 3490145) (lf 8117450188125295378468) (lf 86321931657363)) (node (lf 11511308765289750265880) (lf 123155503644696) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 136354475983000) (lf 136351925076026) (lf 136354475983000) (lf 136354475983000)) (node (lf 8121147507) (lf 1004410480452206634) (lf 8121147507) (lf 8121147507))) (node (node (lf 33537050976269) (lf 1135014318682636312) (lf 1044942872669356080) (lf 33537050976269)) (node (lf 42336097181701) (lf 85767007830044) (lf 42336097181701) (lf 42336097181701)) (node (lf 778331) (lf 131948912148552) (lf 778331) (lf 778331)) (node (lf 139105067245789) (lf 909830485197799484) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 7158066364012550996100) (lf 3490077) (lf 8560036924712169029644) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 100066497462326) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131405532717255) (lf 8855401018067335692328) (lf 131405532717255) (lf 131405532717255)) (node (lf 66528037642313) (lf 9298276025712291807322) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10537246853) (lf 3457353) (lf 8117450179329202356244) (lf 10537246853)) (node (lf 131403384971431) (lf 1135043456478969976) (lf 131403384971431) (lf 131403384971431)) (node (lf 14295916741) (lf 9298167914032467279916) (lf 14295916741) (lf 14295916741)) (node (lf 13577380161132323012656) (lf 1044957719029415956) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 5838921751) (lf 3441009) (lf 891803990382477350) (lf 5838921751)) (node (lf 94905178124557991190806554) (lf 981868287690899480) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 138003407855771) (lf 16643981388) (lf 138003407855771) (lf 138003407855771)) (node (lf 70926621122665) (lf 107758515421232) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 103914386137229) (lf 774711505823563816) (lf 1098993765584617520) (lf 103914386137229)) (node (lf 47833655336967) (lf 8265096193911231774748) (lf 47833655336967) (lf 47833655336967)) (node (lf 17248821457) (lf 1008926169741606984) (lf 17248821457) (lf 17248821457)) (node (lf 1056879) (lf 990899676537126980) (lf 1056879) (lf 1056879)))) (node (node (node (lf 13221666949) (lf 3326247) (lf 7231952416195958210572) (lf 13221666949)) (node (lf 12416524455) (lf 113262784528456) (lf 12416524455) (lf 12416524455)) (node (lf 62127843418185) (lf 11543314476) (lf 62127843418185) (lf 62127843418185)) (node (lf 1117024664621465768) (lf 1004393985764278284) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 13892706439) (lf 3539279) (lf 6272640672762163413028) (lf 13892706439)) (node (lf 11289920813158002606098) (lf 7895963151853741735960) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 134705007206549) (lf 9150404811357684154414) (lf 134705007206549) (lf 134705007206549)) (node (lf 7718199347) (lf 909817291058266148) (lf 7718199347) (lf 7718199347))) (node (node (lf 1261038684137005076) (lf 3219847) (lf 8560226090190170095654) (lf 1261038684137005076)) (node (lf 68723570745373) (lf 6346436651858344083484) (lf 68723570745373) (lf 68723570745373)) (node (lf 51133398229021) (lf 136353804124246) (lf 51133398229021) (lf 51133398229021)) (node (lf 136905641238713) (lf 134155384815664) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 778267) (lf 981891932693938220) (lf 7305793462074738245692) (lf 778267)) (node (lf 57729796874311) (lf 7822194198753371848744) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990887) (lf 1080980466318344268) (lf 1990887) (lf 1990887)) (node (lf 2023647) (lf 1098987168514957382) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13356032135) (lf 3309875) (lf 7748569336651822268428) (lf 13356032135)) (node (lf 6862972516324592599178) (lf 123156241842252) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 50033618214931) (lf 94563100852268) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175161517) (lf 936825694683004940) (lf 16175161517) (lf 16175161517))) (node (node (lf 12013723795) (lf 3490135) (lf 846766893926055972) (lf 12013723795)) (node (lf 101717107957927) (lf 6715398552731947221016) (lf 101717107957927) (lf 101717107957927)) (node (lf 118211661586583) (lf 113261912113206) (lf 118211661586583) (lf 118211661586583)) (node (lf 13724936103172250681444) (lf 1004410480183771174) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10537361555) (lf 783715955561054232) (lf 8117504234619358806058) (lf 10537361555)) (node (lf 1540280) (lf 783712102170083356) (lf 1540280) (lf 1540280)) (node (lf 123709890977949) (lf 1116992771199664182) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980599019) (lf 891813887665029176) (lf 16980599019) (lf 16980599019))) (node (node (lf 352291) (lf 1080971124630487086) (lf 8117504248913009967172) (lf 352291)) (node (lf 99740291233317385788735498) (lf 113260972589096) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1908965) (lf 1135043453861691468) (lf 1908965) (lf 1908965)) (node (lf 2105593) (lf 1044949469739343952) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 1204357) (lf 3293461) (lf 738667307924226060) (lf 1204357)) (node (lf 56628540203047) (lf 15033172035) (lf 8117513259410799607882) (lf 56628540203047)) (node (lf 1695823) (lf 1116985074618302504) (lf 1695823) (lf 1695823)) (node (lf 16577781959) (lf 8855446078252865290324) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624500363) (lf 3260741) (lf 882786895388868628) (lf 13624500363)) (node (lf 12684992683) (lf 1080981571400237142) (lf 12684992683) (lf 12684992683)) (node (lf 1744981) (lf 9298086849239174463532) (lf 1744981) (lf 1744981)) (node (lf 16040943823) (lf 1004410478975811604) (lf 16040943823) (lf 16040943823))) (node (node (lf 702645114753925252) (lf 3195235) (lf 8560181053094384680996) (lf 702645114753925252)) (node (lf 16711622839) (lf 819738699897421848) (lf 16711622839) (lf 16711622839)) (node (lf 67626206978131) (lf 14362001480) (lf 67626206978131) (lf 67626206978131)) (node (lf 16712130803) (lf 1004413778987139114) (lf 16712130803) (lf 16712130803))) (node (node (lf 85835946946058649289785356) (lf 10469531676) (lf 990900775847247920) (lf 85835946946058649289785356)) (node (lf 97926090784102505085681668) (lf 927827290380402716) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1827035) (lf 963883575726948424) (lf 1827035) (lf 1827035)) (node (lf 17249050869) (lf 1004418178241675324) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 4630618117) (lf 3440927) (lf 7305676342096147333132) (lf 4630618117)) (node (lf 57727112241189) (lf 954863187500105782) (lf 57727112241189) (lf 57727112241189)) (node (lf 8191291231262545068174) (lf 9150593959243499175976) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 108807751488355205487820872) (lf 9298276037806919712880) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1171471) (lf 3195211) (lf 9002902902068126203924) (lf 1171471)) (node (lf 130853629116558) (lf 702645109854011416) (lf 130853629116558) (lf 130853629116558)) (node (lf 121510330785941) (lf 102266258800686) (lf 121510330785941) (lf 121510330785941)) (node (lf 16175194321) (lf 1004396186398179364) (lf 16175194321) (lf 16175194321))) (node (node (lf 14429659287) (lf 3539313) (lf 8560090982201348735014) (lf 14429659287)) (node (lf 103916399583387) (lf 7822347312344609701912) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956933029675162) (lf 119860592590926) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 13872528070710259417144) (lf 111057050353712) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 846763051944411276) (lf 92369916067880) (lf 9003001997752602951730) (lf 846763051944411276)) (node (lf 98531217785703672605851654) (lf 8265123215508996046876) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 942181) (lf 1117015860944044104) (lf 942181) (lf 942181)) (node (lf 1007711) (lf 1098986069003329604) (lf 1007711) (lf 1007711)))) (node (node (node (lf 4764852231) (lf 3326251) (lf 7453367388276404027404) (lf 4764852231)) (node (lf 15637749925) (lf 117660831105096) (lf 15637749925) (lf 15637749925)) (node (lf 12396644407632502292552) (lf 117659287601196) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 8255266891) (lf 801717705861644300) (lf 8255266891) (lf 8255266891))) (node (node (lf 1712269) (lf 3293521) (lf 7453232293481722200100) (lf 1712269)) (node (lf 133602945163411) (lf 9297915701458217795608) (lf 133602945163411) (lf 133602945163411)) (node (lf 65426781003847) (lf 1116988373153153070) (lf 65426781003847) (lf 65426781003847)) (node (lf 16443662515) (lf 945846088077295652) (lf 16443662515) (lf 16443662515))) (node (node (lf 12416393367) (lf 3441021) (lf 9003001991155533185062) (lf 12416393367)) (node (lf 12685107357) (lf 756690504405811228) (lf 12685107357) (lf 12685107357)) (node (lf 53332555767837) (lf 136354072559706) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249018041) (lf 909824987639660594) (lf 17249018041) (lf 17249018041))) (node (node (lf 1269911) (lf 11677319203) (lf 7674737350748855124028) (lf 1269911)) (node (lf 1477237857751474246) (lf 9150359772062875484200) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 1925315) (lf 1080981565829988428) (lf 1925315) (lf 1925315)) (node (lf 8658067577) (lf 945866978798223434) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1384581) (lf 3506487) (lf 8560280119092047478796) (lf 1384581)) (node (lf 8633913991695749628042) (lf 138551552344140) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438020455122562727954) (lf 1080958476085690412) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980517037) (lf 990868890211549196) (lf 16980517037) (lf 16980517037))) (node (node (lf 14161436819) (lf 3440987) (lf 936838887815643172) (lf 14161436819)) (node (lf 135801968418983) (lf 8264925054926368129048) (lf 135801968418983) (lf 135801968418983)) (node (lf 14430150809) (lf 123157516910646) (lf 14430150809) (lf 14430150809)) (node (lf 13724936103172250566740) (lf 1004417077253636134) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 12550627475) (lf 13087473688) (lf 882803388063301680) (lf 12550627475)) (node (lf 2097336) (lf 10469605404) (lf 2097336) (lf 2097336)) (node (lf 139103322218709) (lf 9150593966940080570422) (lf 139103322218709) (lf 139103322218709)) (node (lf 16846315707) (lf 936849883938816056) (lf 16846315707) (lf 16846315707))) (node (node (lf 1400995) (lf 13087752250) (lf 8560235113882099269700) (lf 1400995)) (node (lf 981897982089117834) (lf 123156577386536) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007269) (lf 8043744299713359953998) (lf 2007269) (lf 2007269)) (node (lf 3162371) (lf 990907373118521426) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204359) (lf 3424537) (lf 7305649320498383061004) (lf 1204359)) (node (lf 100617059377319) (lf 16107044931) (lf 8560235120479169036368) (lf 100617059377319)) (node (lf 100949364644900102929465358) (lf 8855364989270316662824) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1908841) (lf 9150566962934502342742) (lf 1908841) (lf 1908841))) (node (node (lf 42334217805837) (lf 3211591) (lf 1044916484390125588) (lf 42334217805837)) (node (lf 11611185293) (lf 1080983770423492698) (lf 11611185293) (lf 11611185293)) (node (lf 64327135158341) (lf 8265105209906579554348) (lf 64327135158341) (lf 64327135158341)) (node (lf 16040714415) (lf 1004413777510744084) (lf 16040714415) (lf 16040714415))) (node (node (lf 954848892909928580) (lf 3178857) (lf 8560226089090658467876) (lf 954848892909928580)) (node (lf 16711622825) (lf 927825091357114392) (lf 16711622825) (lf 16711622825)) (node (lf 121510733439179) (lf 16643981384) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577880279) (lf 990885382885965866) (lf 16577880279) (lf 16577880279))) (node (node (lf 85837127663780156267462668) (lf 89620667236380) (lf 990902974870536240) (lf 85837127663780156267462668)) (node (lf 125358554259650) (lf 1008892084881031196) (lf 125358554259650) (lf 125358554259650)) (node (lf 70925010313249) (lf 963886874261880904) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304224522429) (lf 891820484734795844) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1155205) (lf 3178789) (lf 846753699786522636) (lf 1155205)) (node (lf 31339370061861) (lf 1135014320695902262) (lf 31339370061861) (lf 31339370061861)) (node (lf 1712209) (lf 95669054717996) (lf 1712209) (lf 1712209)) (node (lf 132506789404841) (lf 122609103093823) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5301985295) (lf 3391821) (lf 8560226080294565445652) (lf 5301985295)) (node (lf 62125695688745) (lf 9297861658262689251352) (lf 62125695688745) (lf 62125695688745)) (node (lf 14832804037) (lf 116559910174766) (lf 14832804037) (lf 14832804037)) (node (lf 17248952529) (lf 1004400584444756004) (lf 17248952529) (lf 17248952529))) (node (node (lf 14429642887) (lf 3342709) (lf 7674728331454972461094) (lf 14429642887)) (node (lf 138001260044443) (lf 8855364980474223640600) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332555817045) (lf 138552290541646) (lf 53332555817045) (lf 53332555817045)) (node (lf 136905775554745) (lf 122609505796144) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 990895282651824268) (lf 1116985077504344104) (lf 7748515317645549535288) (lf 990895282651824268)) (node (lf 118211393151111) (lf 9150593952646429409308) (lf 118211393151111) (lf 118211393151111)) (node (lf 876579) (lf 981897974504865868) (lf 876579) (lf 876579)) (node (lf 2105595) (lf 936857580520210502) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1171591) (lf 3506479) (lf 8560172032700990390284) (lf 1171591)) (node (lf 32438747504683) (lf 131952334995528) (lf 32438747504683) (lf 32438747504683)) (node (lf 132506252353743) (lf 136350985551916) (lf 132506252353743) (lf 132506252353743)) (node (lf 1925323) (lf 846753702135431180) (lf 1925323) (lf 1925323))) (node (node (lf 3422724115) (lf 3227987) (lf 6789167521225479897124) (lf 3422724115)) (node (lf 1089971177395601554) (lf 774702703623634968) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12618104422856248573974) (lf 1008901980485681198) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846315699) (lf 1044925280483532836) (lf 16846315699) (lf 16846315699))) (node (node (lf 12416393365) (lf 3359103) (lf 882798990016774186) (lf 12416393365)) (node (lf 12684992669) (lf 9150341751067296202780) (lf 12684992669) (lf 12684992669)) (node (lf 68725718556749) (lf 138553498501216) (lf 68725718556749) (lf 68725718556749)) (node (lf 8389615731) (lf 1004418177570586674) (lf 8389615731) (lf 8389615731))) (node (node (lf 1826967) (lf 819750800632234030) (lf 8560226102284798001212) (lf 1826967)) (node (lf 58829174317131) (lf 783718698971414568) (lf 58829174317131) (lf 58829174317131)) (node (lf 8929278100447367282850) (lf 1080983764853276748) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034785) (lf 1044946171204460618) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2885787659) (lf 3309881) (lf 7231862348601457147924) (lf 2885787659)) (node (lf 26941055131661) (lf 1008919577168183374) (lf 26941055131661) (lf 26941055131661)) (node (lf 118211795902611) (lf 954857684640301100) (lf 118211795902611) (lf 118211795902611)) (node (lf 131957100675244) (lf 1098955282677751820) (lf 131957100675244) (lf 131957100675244))) (node (node (lf 15944596496389) (lf 3244381) (lf 1098968476816900132) (lf 15944596496389)) (node (lf 1107986675685277846) (lf 100065759117336) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 16711950549) (lf 12482838586) (lf 16711950549) (lf 16711950549)) (node (lf 139104933028053) (lf 1044957720237375526) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14698373275) (lf 107212584878104) (lf 1044936275599491120) (lf 14698373275)) (node (lf 614467) (lf 119857237147676) (lf 614467) (lf 614467)) (node (lf 1135030266232520916) (lf 1008908577555447866) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9298289549712696230074) (lf 1004423675531460664) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10773096719422698307588) (lf 1597516) (lf 9003056050843736145988) (lf 10773096719422698307588)) (node (lf 44535388921925) (lf 9297978760649094119464) (lf 44535388921925) (lf 44535388921925)) (node (lf 16443547813) (lf 9298122896727891165262) (lf 16443547813) (lf 16443547813)) (node (lf 3285391) (lf 1098993765584724050) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 548869) (lf 3195149) (lf 1099000919389798492) (lf 548869)) (node (lf 774711505958748292) (lf 14227767363) (lf 9002947965552190685254) (lf 774711505958748292)) (node (lf 51132458688525) (lf 1008898681950765096) (lf 51132458688525) (lf 51132458688525)) (node (lf 6912794663) (lf 9298167932724164952142) (lf 6912794663) (lf 6912794663))) (node (node (lf 10403029131) (lf 3522875) (lf 9002749779680795328532) (lf 10403029131)) (node (lf 26941055082509) (lf 1008922877850550356) (lf 26941055082509) (lf 26941055082509)) (node (lf 133605092909203) (lf 1116987273641558060) (lf 133605092909203) (lf 133605092909203)) (node (lf 7584211023) (lf 1004396185324437524) (lf 7584211023) (lf 7584211023))) (node (node (lf 10182981044251920580612) (lf 3408225) (lf 7453367401470543560740) (lf 10182981044251920580612)) (node (lf 66524279136297) (lf 116558433779736) (lf 66524279136297) (lf 66524279136297)) (node (lf 123159665344664) (lf 119859250413626) (lf 123159665344664) (lf 123159665344664)) (node (lf 1117027414004498644) (lf 1004400584847409194) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 33537319477269) (lf 981891931351760920) (lf 936856480001851440) (lf 33537319477269)) (node (lf 1728707) (lf 7822239228152575868956) (lf 1728707) (lf 1728707)) (node (lf 1135030266232471708) (lf 117653516157000) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 14020102025499227422780) (lf 882808887433527356) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 1597579) (lf 3391773) (lf 747674507178983436) (lf 1597579)) (node (lf 8486322024707362447522) (lf 16644595832) (lf 9003056058540317540434) (lf 8486322024707362447522)) (node (lf 131405666967751) (lf 8855392010868080934952) (lf 131405666967751) (lf 131405666967751)) (node (lf 66528037642341) (lf 8855446081551400173658) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10537246859) (lf 3375433) (lf 7453367392674450538516) (lf 10537246859)) (node (lf 91277957943850287122169870) (lf 1135030262339436640) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327672045589) (lf 9298140892434703007788) (lf 64327672045589) (lf 64327672045589)) (node (lf 13577380161132323209296) (lf 990873288258060308) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 3691192343) (lf 3285391) (lf 765703199339659302) (lf 3691192343)) (node (lf 67624059232299) (lf 927825091357147160) (lf 67624059232299) (lf 67624059232299)) (node (lf 138003542139035) (lf 14630469708) (lf 138003542139035) (lf 138003542139035)) (node (lf 9150697582724241866934) (lf 122607492284464) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 103914386186381) (lf 981891931620196380) (lf 1044949469739221040) (lf 103914386186381)) (node (lf 47834058006599) (lf 8043708243428550230044) (lf 47834058006599) (lf 47834058006599)) (node (lf 12987084341976450596896) (lf 1008923970718318664) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 9445872513900345000124) (lf 1004417079266902084) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11074117765) (lf 3326245) (lf 990868890009862156) (lf 11074117765)) (node (lf 10920940896786848227364) (lf 1135014320964337722) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 62127843434569) (lf 9150368781461153497132) (lf 62127843434569) (lf 62127843434569)) (node (lf 9150666052579048063144) (lf 738667311078342668) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11745222795) (lf 3440975) (lf 8560280123490093989908) (lf 11745222795)) (node (lf 1369155862660481064) (lf 756688305382555672) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 16443416725) (lf 136351119769646) (lf 16443416725) (lf 16443416725)) (node (lf 7852679251) (lf 1004410480049553444) (lf 7852679251) (lf 7852679251))) (node (node (lf 10330428900450345598996) (lf 3449251) (lf 8560181054193896308774) (lf 10330428900450345598996)) (node (lf 1548349) (lf 9298140881439586730008) (lf 1548349) (lf 1548349)) (node (lf 68725718605909) (lf 119861129461846) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249018101) (lf 127550328922160) (lf 17249018101) (lf 17249018101))) (node (node (lf 778273) (lf 107213927022636) (lf 7674755362948341383224) (lf 778273)) (node (lf 8486466157489704943750) (lf 774711499716657192) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876163) (lf 963886874261880908) (lf 1876163) (lf 1876163)) (node (lf 2056431) (lf 1004423676470984774) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13355835527) (lf 3326257) (lf 8117477196528920117260) (lf 13355835527)) (node (lf 96218878664843) (lf 117660831105100) (lf 96218878664843) (lf 96218878664843)) (node (lf 1728595) (lf 8855256905078282829868) (lf 1728595) (lf 1728595)) (node (lf 16846250155) (lf 1004411577950584844) (lf 16846250155) (lf 16846250155))) (node (node (lf 10403094675) (lf 3408215) (lf 8560054952304818077732) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 8855211858086892765208) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430036119) (lf 102266795671606) (lf 14430036119) (lf 14430036119)) (node (lf 68727597867109) (lf 1004400584578973734) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 3959660571) (lf 3539327) (lf 7674737340853250474026) (lf 3959660571)) (node (lf 516151) (lf 8264916049926136627228) (lf 516151) (lf 516151)) (node (lf 105180088500219139439820828) (lf 927841584031531062) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 8255266875) (lf 1099000916571226162) (lf 8255266875) (lf 8255266875))) (node (node (lf 6509830169) (lf 963877534318641198) (lf 8117477227315245695044) (lf 6509830169)) (node (lf 99739700883462732043010058) (lf 102265856147496) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7852564549) (lf 1135030259721961548) (lf 7852564549) (lf 7852564549)) (node (lf 2105597) (lf 1004418179583852624) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326221) (lf 7231790286609372577804) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 14631329882) (lf 8117504252211544850506) (lf 1026915284114751620)) (node (lf 51132458639373) (lf 954855485617045544) (lf 51132458639373) (lf 51132458639373)) (node (lf 15638257831) (lf 8855401042256591503444) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624270987) (lf 3178821) (lf 9002758786880050085908) (lf 13624270987)) (node (lf 95119232770189) (lf 981902379597906006) (lf 95119232770189) (lf 95119232770189)) (node (lf 8929188018558074372242) (lf 8043708252224643252268) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175194343) (lf 1004403881905946644) (lf 16175194343) (lf 16175194343))) (node (node (lf 117108525670547) (lf 3514795) (lf 8560172045895129923620) (lf 117108525670547)) (node (lf 1405189058262794264) (lf 131951596797976) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 136354475966616) (lf 622664) (lf 136354475966616) (lf 136354475966616)) (node (lf 8121147479) (lf 891806191083634730) (lf 8121147479) (lf 8121147479))) (node (node (lf 51129237020685) (lf 878297595318222876) (lf 1098986069003108400) (lf 51129237020685)) (node (lf 55531042086981) (lf 963856087936204828) (lf 55531042086981) (lf 55531042086981)) (node (lf 778327) (lf 136347495530568) (lf 778327) (lf 778327)) (node (lf 139105067245757) (lf 1004413780195098684) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1089541) (lf 3522845) (lf 6789167508031340363788) (lf 1089541)) (node (lf 1384489) (lf 107214598111286) (lf 1384489) (lf 1384489)) (node (lf 113813078204559) (lf 9298122875837170237480) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528037642281) (lf 9150666047623862812768) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11610988677) (lf 3490121) (lf 8560172037099036901396) (lf 11610988677)) (node (lf 96218677297294) (lf 6198808653873847435288) (lf 96218677297294) (lf 96218677297294)) (node (lf 16443416787) (lf 9150666019036560490540) (lf 16443416787) (lf 16443416787)) (node (lf 111225898279995991730552880) (lf 1098959680724262932) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10268893331) (lf 3457393) (lf 909818389160394790) (lf 10268893331)) (node (lf 103916399648939) (lf 1008889885857775640) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003407790235) (lf 16912449612) (lf 138003407790235) (lf 138003407790235)) (node (lf 66528306077753) (lf 122608700391472) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 121506572181645) (lf 783718705078321192) (lf 1044956066809086000) (lf 121506572181645)) (node (lf 47834057990151) (lf 8043744272225569259548) (lf 47834057990151) (lf 47834057990151)) (node (lf 1153045214564942032) (lf 1117012562409111624) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 1056863) (lf 1004423676336767044) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13221798021) (lf 3457321) (lf 7453313345080875483148) (lf 13221798021)) (node (lf 128105521160359) (lf 116559171977288) (lf 128105521160359) (lf 128105521160359)) (node (lf 62128917192781) (lf 11543347244) (lf 62128917192781) (lf 62128917192781)) (node (lf 1117024664621449384) (lf 765688908842614796) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 13892968591) (lf 3178833) (lf 747687701318516772) (lf 13892968591)) (node (lf 11289920815357025861650) (lf 8043537104443686584344) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 134704470204565) (lf 95662612480046) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896691) (lf 1004413778584485924) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268893333) (lf 3375485) (lf 9002947947960004640806) (lf 10268893333)) (node (lf 1423205656064114732) (lf 6420223628153316507676) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 68725718605853) (lf 138552827412566) (lf 68725718605853) (lf 68725718605853)) (node (lf 16712114361) (lf 882803389875388466) (lf 16712114361) (lf 16712114361))) (node (node (lf 188431) (lf 1008900885470511148) (lf 7453367414664683094076) (lf 188431)) (node (lf 57729796874309) (lf 7895981175048344272936) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892547) (lf 1135023662652096588) (lf 1892547) (lf 1892547)) (node (lf 1958111) (lf 1099000917913403462) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1253511) (lf 3326259) (lf 8117504218126684389388) (lf 1253511)) (node (lf 8633913991695816810658) (lf 123158389325900) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 102158438020456222141603906) (lf 954857684640268332) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980467885) (lf 1004417075508805644) (lf 16980467885) (lf 16980467885))) (node (node (lf 14161207443) (lf 3539287) (lf 882795691481890852) (lf 14161207443)) (node (lf 101717107859607) (lf 783709902878392344) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 116560447045686) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13724936103172250681428) (lf 1004411579695415334) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10537361547) (lf 878297595049787416) (lf 8560226092389193351210) (lf 10537361547)) (node (lf 17181409464) (lf 8264925057125391384604) (lf 17181409464) (lf 17181409464)) (node (lf 139103053766869) (lf 1008906378532192310) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980599003) (lf 1004411580903374904) (lf 16980599003) (lf 16980599003))) (node (node (lf 417827) (lf 12215148598) (lf 8560226106682844512324) (lf 417827)) (node (lf 129207314800843) (lf 116559507521576) (lf 129207314800843) (lf 129207314800843)) (node (lf 16443580645) (lf 7896161339924160348238) (lf 16443580645) (lf 16443580645)) (node (lf 17248952545) (lf 1044957723055947856) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1335429) (lf 3326229) (lf 6789140486433576091660) (lf 1335429)) (node (lf 88859811120685952419553314) (lf 15033983072) (lf 9002956974950468698186) (lf 88859811120685952419553314)) (node (lf 44535523139655) (lf 1134999473396219944) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577781927) (lf 9150593983432754987092) (lf 16577781927) (lf 16577781927))) (node (node (lf 7453250302387237781643) (lf 3293509) (lf 936830091722620948) (lf 7453250302387237781643)) (node (lf 11611234445) (lf 1135024766928781398) (lf 11611234445) (lf 11611234445)) (node (lf 51132995625029) (lf 8265096202707324796972) (lf 51132995625029) (lf 51132995625029)) (node (lf 16040943791) (lf 891794096455729172) (lf 16040943791) (lf 16040943791))) (node (node (lf 7822122132367603810436) (lf 3260771) (lf 7674755351953225105444) (lf 7822122132367603810436)) (node (lf 136901614297257) (lf 8855256894083166552088) (lf 136901614297257) (lf 136901614297257)) (node (lf 67626206978123) (lf 14630469704) (lf 67626206978123) (lf 67626206978123)) (node (lf 16712130791) (lf 936842187357421610) (lf 16712130791) (lf 16712130791))) (node (node (lf 85837127537679366701088780) (lf 13087506460) (lf 1044943972181000240) (lf 85837127537679366701088780)) (node (lf 97926681079912863791333380) (lf 954848888547278876) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1827031) (lf 981897974504865864) (lf 1827031) (lf 1827031)) (node (lf 141304224719069) (lf 990895278490615868) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 2483200005) (lf 3473695) (lf 7674611223571009454092) (lf 2483200005)) (node (lf 31339370061863) (lf 963877534855512118) (lf 31339370061863) (lf 31339370061863)) (node (lf 8781650092566125297806) (lf 9298167911833444024360) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 108807751488355205487820840) (lf 122605479125012) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 5301723147) (lf 3244363) (lf 7748542319452104507412) (lf 5301723147)) (node (lf 1071952929991475342) (lf 7600761203478323494936) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134704470319301) (lf 11677532206) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507192074449) (lf 90164181729316) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12282159251) (lf 3178869) (lf 7674674288259443916838) (lf 12282159251)) (node (lf 138001394393259) (lf 7896134288639582126104) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224371956933029609626) (lf 123159127523406) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 13872528070710125199416) (lf 122609103093808) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 990878240020267148) (lf 963877533915988008) (lf 7305793459875714990136) (lf 990878240020267148)) (node (lf 98531217821732469624815622) (lf 8855419025868775440412) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 876647) (lf 1135030259721961544) (lf 876647) (lf 876647)) (node (lf 974959) (lf 1099000917779185732) (lf 974959) (lf 974959)))) (node (node (node (lf 2617434119) (lf 3391789) (lf 7674728317161321299980) (lf 2617434119)) (node (lf 15637881001) (lf 119859854393416) (lf 15637881001) (lf 15637881001)) (node (lf 12396716465226540220488) (lf 119858310889516) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 7181262891) (lf 1004400582834143244) (lf 7181262891) (lf 7181262891))) (node (node (lf 13959807116) (lf 3342673) (lf 7674593222366639472676) (lf 13959807116)) (node (lf 133603213598867) (lf 6420241640352802766872) (lf 133603213598867) (lf 133603213598867)) (node (lf 12618104422856248672326) (lf 927837185985052718) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577880275) (lf 1004418176631062564) (lf 16577880275) (lf 16577880275))) (node (node (lf 1253527) (lf 3473789) (lf 9003056034351061729318) (lf 1253527)) (node (lf 16980091067) (lf 8043537106642709839900) (lf 16980091067) (lf 16980091067)) (node (lf 68725987057741) (lf 138553095848026) (lf 68725987057741) (lf 68725987057741)) (node (lf 16712016057) (lf 1004413779524010034) (lf 16712016057) (lf 16712016057))) (node (node (lf 1269903) (lf 11678277678) (lf 8560181066288524214332) (lf 1269903)) (node (lf 1477237857751474244) (lf 9297933724652820332584) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 1925283) (lf 1117010363385823308) (lf 1925283) (lf 1925283)) (node (lf 8658067569) (lf 1004418179181199434) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1384601) (lf 3522871) (lf 9003001976861882023948) (lf 1384601)) (node (lf 1417261) (lf 954876383787122766) (lf 1417261) (lf 1417261)) (node (lf 102158438020456222074355730) (lf 1116987273641525292) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980418733) (lf 1004423672578670604) (lf 16980418733) (lf 16980418733))) (node (node (lf 7748434236364146507923) (lf 3473755) (lf 945846087204601892) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 8855220865286147522584) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711950551) (lf 131953610063926) (lf 16711950551) (lf 16711950551)) (node (lf 139104933028083) (lf 1004418176765280294) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14698111123) (lf 89620398800920) (lf 936846584397054000) (lf 14698111123)) (node (lf 1597507) (lf 113260167282716) (lf 1597507) (lf 1597507)) (node (lf 123709890928797) (lf 9298276005921082507318) (lf 123709890928797) (lf 123709890928797)) (node (lf 16846250203) (lf 1004417078461595704) (lf 16846250203) (lf 16846250203))) (node (node (lf 1466531) (lf 1335368) (lf 9002956971651933814852) (lf 1466531)) (node (lf 1053955576127045770) (lf 131952670539816) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1876165) (lf 8265105228598277226574) (lf 1876165) (lf 1876165)) (node (lf 3187075) (lf 1004423677276291154) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335431) (lf 3473689) (lf 7453223273088327909388) (lf 1335431)) (node (lf 127005338443943) (lf 16107724912) (lf 9002956978249003581520) (lf 127005338443943)) (node (lf 100949364644900102929432590) (lf 9150512894450206359592) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129454243913) (lf 9298140915524447191126) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 9887652997285959254020) (lf 3227975) (lf 1098959680723877908) (lf 9887652997285959254020)) (node (lf 12684992653) (lf 1135026965952036954) (lf 12684992653) (lf 12684992653)) (node (lf 46734814781461) (lf 9150548925446248644652) (lf 46734814781461) (lf 46734814781461)) (node (lf 8855513644349823500462) (lf 936830092729516052) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 954848893111279748) (lf 3211625) (lf 9002947946860493013028) (lf 954848893111279748)) (node (lf 16711622809) (lf 963853888912949272) (lf 16711622809) (lf 16711622809)) (node (lf 138003542139091) (lf 16912449608) (lf 138003542139091) (lf 138003542139091)) (node (lf 16577880247) (lf 1004423674591936554) (lf 16577880247) (lf 16577880247))) (node (node (lf 85837127663781805736230924) (lf 107212853280796) (lf 1044946171204288560) (lf 85837127663781805736230924)) (node (lf 116561454579844) (lf 1080949679992700956) (lf 116561454579844) (lf 116561454579844)) (node (lf 12987084341976450695248) (lf 981901273039798344) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 16980549853) (lf 1004411581708681284) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1220741) (lf 3195173) (lf 882782497342357516) (lf 1220741)) (node (lf 57727649128485) (lf 107214866546746) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535523156041) (lf 6715398563727063498796) (lf 44535523156041) (lf 44535523156041)) (node (lf 136905372803301) (lf 122610311200831) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1171595) (lf 3457357) (lf 9002947938064399990804) (lf 1171595)) (node (lf 62125695672361) (lf 6346436649659320827928) (lf 62125695672361) (lf 62125695672361)) (node (lf 16443482325) (lf 117659421818926) (lf 16443482325) (lf 16443482325)) (node (lf 141303419314385) (lf 828752497765449764) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14429905047) (lf 3252619) (lf 7748515307749944885286) (lf 14429905047)) (node (lf 1126003273486450858) (lf 9298086838244058185752) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 53332555817037) (lf 123159530176596) (lf 53332555817037) (lf 53332555817037)) (node (lf 16712130793) (lf 115455096930352) (lf 16712130793) (lf 16712130793))) (node (node (lf 270363) (lf 11544059948) (lf 8560172056890246201400) (lf 270363)) (node (lf 1035945575865442498) (lf 9298239962830412316700) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 106994141370981130044981282) (lf 1008919572671742028) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105591) (lf 1004417079401119814) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1237127) (lf 3178801) (lf 9002893890470824935436) (lf 1237127)) (node (lf 90067113590792198824411146) (lf 138549404860488) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15101206735) (lf 138550008840236) (lf 15101206735) (lf 15101206735)) (node (lf 1925291) (lf 1004406080392364044) (lf 1925291) (lf 1925291))) (node (node (lf 5570207763) (lf 3277139) (lf 6936741473815424745508) (lf 5570207763)) (node (lf 1089973376418857106) (lf 774702703892070424) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 14430134471) (lf 8265069182209072152622) (lf 14430134471) (lf 14430134471)) (node (lf 16309182643) (lf 1044957720103157796) (lf 16309182643) (lf 16309182643))) (node (node (lf 1515673) (lf 3383707) (lf 936842186350526506) (lf 1515673)) (node (lf 16980091053) (lf 94568469331996) (lf 16980091053) (lf 16980091053)) (node (lf 51132995575837) (lf 136355548954736) (lf 51132995575837) (lf 51132995575837)) (node (lf 8389615723) (lf 1004423675128807474) (lf 8389615723) (lf 8389615723))) (node (node (lf 1826959) (lf 878301994572759086) (lf 7674737355146901635140) (lf 1826959)) (node (lf 58829979623499) (lf 7822203205952626606120) (lf 58829979623499) (lf 58829979623499)) (node (lf 1876069) (lf 1117012562409111628) (lf 1876069) (lf 1876069)) (node (lf 8657969249) (lf 1044957722653294666) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 5033271307) (lf 3359035) (lf 7305649324896429572116) (lf 5033271307)) (node (lf 33538124898341) (lf 1008919579315667022) (lf 33538124898341) (lf 33538124898341)) (node (lf 133605361361107) (lf 963864884029259820) (lf 133605361361107) (lf 133605361361107)) (node (lf 138554573144236) (lf 1099000914021089292) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 46731190542357) (lf 3277149) (lf 7674674287159932289060) (lf 46731190542357)) (node (lf 1107986675685179542) (lf 102264782405656) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 15101239449) (lf 12482871354) (lf 15101239449) (lf 15101239449)) (node (lf 136905641205973) (lf 1098969576328912934) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 8043618171440365453450) (lf 927831143637172248) (lf 936852081955274800) (lf 8043618171440365453450)) (node (lf 680003) (lf 123155772080156) (lf 680003) (lf 680003)) (node (lf 1008927827197329564) (lf 1080966172667117626) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2072701) (lf 1044936275599810616) (lf 2072701) (lf 2072701))) (node (node (lf 10773348923201055662114) (lf 13825064995) (lf 7674755370644922777670) (lf 10773348923201055662114)) (node (lf 51132727140427) (lf 8855274917277769089064) (lf 51132727140427) (lf 51132727140427)) (node (lf 15369543845) (lf 8265123242996786741326) (lf 15369543845) (lf 15369543845)) (node (lf 3293443) (lf 1099000918718709842) (lf 3293443) (lf 3293443)))))))
set_option maxRecDepth 524288 in
private def p38722 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4aca267c049099d0e8e02683a2a7370d4c686539985720afc6af8cc7272f1a4c36053958aae34b29c9c1472723242440ec94710394e3e112822b0c260aca9c6c5631a594e2e34982b2a713030c15753878a420782419c83303a54e1601c8398a70704249c0d2fb07314dfe06f91508c8f17bc323937d8b9a1c0a9bdc04d022923b648788ec90e7251c439537980ca07829b8d3710de14dde0b881b4a6eb1bc49b9c39926e3225c49d514381ba4542844d08922854dbe2608118a6db205449d536b8c2e183c3ac53698cd619c42ee536782f6047a9b2c06d0c320f1a9b1c0cb018e00b21ccc379073148d609982fca27f05e491a508b8ede15cc3d3448f870e123a844d089211612a489f5089894212748445361818649e29afc4a123e547d625484a123e94d760bd80bf03c1239e3ee858f266211a447888f312be254c48288e70b46070426d535b8bda192a9acc7dd0aaa4d340f28911033220be446882ea66305ac3b484690a310cfe3b8833ea2174cc4885907d093644322d3c58b0b4d4d5e2cb85930a094d56307864aa6a71a3c34685dca6a304cc17c534f921225164a38944a69b162c0f285550b454d2e3078646a69343248fd849f244945461bc8039020e4bec1cc448f8dbe123a055c16f015606d28a1d08f22a2127c8a153479d623ffc24f8fb6a35b463c84f849f2359123e07a848ea68b0e1433485dca687011c14e820a90ab222c42a534181d6124299fd33726754cf62cb85930a114cee030822aa67316542cb848aa66f185c30987d0859b07bc1665335870e03ac24753338ee20d02998d3312102125c8415331894a127c89052b98fc64ae2997c7e706e14cb61c3848ea65700fc0ad8078a6530e0c30683c2a64f47848f5841723e1497e0f9860f044d216692f8858a64b05c40dd53238cd2025413953218162035a107c1f10bfa083a98fc5e30c75097e0f6807d04bd4c76158931b8d361a5c2ee439586f20e52131c1ed00fa098a98cc7f306e94bc66af8d5525e2358a98bc40d081610048f353159bba37ac2a08de2a62707b40418262a62307c414c9304912f240c44b530f8bfe013c106530d8bfa1c0a985c0df006e12849459285020d20564818814a613011c10348df8bd207a446f88d9124e252c421893704064c1e18586f0a60b011c10753038bea1e8438153018f464bfe25f8704a5fb0de4207818f25264abc97dc899102f222c40b52f98b9617343be52f78b8617143be52458c32491221bc59308be031421b52f58fe60dc2979c7f306e54bc63eb87610a961e1c35692ef92a2254c49552ed8186035a975c36125d31f9c1b952e790a620f2972c86910214b8e3b587e10fa14b861c185990b2e0f1a3a9c7410ea61f42130c08304c121a64a58868a5bf177437b8678a5bb03d424942e786ce0b9a96dc5f304154b66016813b05aa0bf296bc5f3051e011c10552d581160fd2969c17302de0fd2968c5970d0600b40b681e0a59f257c42c52cd920e209e4a988268ed71db43b585dc841707c4105422983e608a2965c08b07ed49160f99244a5931fb418a8374a58f05a428d52c58d120af435742a98d12084c15452678b32033c93352c381160fe2960c77308fe14d295fc5ed0cba19f2486c90f12194af602292bba4d600b295cc68d0fa14ade2ca877b0fa14ad637e87a6a5671b7c07a82dca5631b3c2ee87170e0d4abe25480dd02114ab62f28202a557181c02d83b6a55305d401652a783d220f410152a591ca257c40c52a38fee223a950c7a50cfd4a7e11f8279246d4a762e385c107854a6e0f4827f04094a660d381e0a52f1c9409f82fc916722cc4a5888ea52b22cc4a5883c840300d40f682810bd608020a7c14f03c14a4e2f3803909520e6a948c6b90d661f42947c6dd0ef60b7a946c4a101be0422945c5e904094a260f281d30b4620c44af8904a50f0424942c8431027249c40952839166252c40247398e721d143e846ed8efe19bc37686c30bb94a06094870f24ff052c39a927d9042243c4a4527b898e046293cc693056949de1b381270e220ba439a887112be250208fc76f0a69046608f8015023149d632292738e7e49c63a887d0a4df0e149374151a4d607840a88114a4df19a404a83f68ef31de419f526d8bba1a7c36887d0a4d7039c07281e0a4d321a44a58936a4cf1a7421b52658d3a0ad2931c5990d3a10ea91ec1f7247921362cc84369007200c426484b9096228e48188a2a4c31eec357895d24bf257c494489b929622ca3fbc7f71135497644d894b123922fe49888be87470e041d148539296214a92dc89d1169247e09a81e08ffb1ff446f4007800e000430183b48ff31fe448f486b8ffa21aa44ec7f9113949661c084c5073d0e861c085ff0741495e45b893f11b90e8e2fd83a2899f0e042f883a08747133c1d152558fb61cca929c15d02294946262924f87020e8a424c94b109149361c083a0a49707c41074683827204f4016467f8d06170c33f413b827604dc0164131826204bc01652498ede05cc29a52478bda1b02922c06d0455490e1aa8372a48321fc4af894ea47f03a416e470b80e201d401647058e161714382523d81d21b5416e523b82de05cc1fc523983ae06ea91bc1e9040148d63de826b068548ce3de8171068148c622884471b7d48be226844f08863662916c06500d20782915c0450239) (ReplayFast.packedGroup 6 0x26e04d930f1a3a2fe45888b8303c6358c95690f70232350c07f909b029a42542d4881f212e213c1e78246a1ef34745fc8b1103c613c46a681290296207c42782470c62357c87b939b88c616ba956c59317f22c440f18347210616bc87b850b1a8604fc07f814d1036209c0cc816103c203040208078a1ef078c1a384f10ad235346aa8d2d025205a40a5881b104e066c04e93a4a1070d1c2318d5f057e4ebc62e87632735026e5c18d63271a420c68e8bf916222e0c0f18d63068e43e49568d5b0fb24e7c48489070a1a143c980936f09562074455882712721c9409f849521fa41ec87b84ef02961b1c07e80fb074a0724092809b03354ab687c8b111706358c9d9936f2559420e68e8b111706078c6b183472106356c3ec855b273e24244828907103a23c4413814b029a04840e4812901b6049407e80ff033635346a18725276a4ee427753bb8ffa22529dcc3a51622156c0f187d9273e241c49c890911562fe41a393b781361d743c3409b944a2884696855b0fb2112c04d83d50fea18ac49b86f10f114ed623384791aaa1d8428c50839706358c9c68d1d17f22c445c181e31ac60d1c9d981191a8603fc841814d0b52206c413819f033202640b392ed1a1a331c1a982b918b94ece5fc8b1103c613c46a681290296206440d881f11e2209c49793b30b5e10f4231845f1abe34ec3eb86310d0e1a9a9d9c5a9097a15a46aa8d2d02d21d844a5819b08024ec62029108a75f10f4231845f1abe34ec3eb86310d0e1a9c9778786a75b24e44ae53aba73e4ea63c393a79272241a9d2c29b18b94e8e42a883aa74317cc1065395922e24129c7c05d00be078241cc7ff10714d763488438a67f179c9ba5331924e16fa985c6910d814bf60208206a5bf4e546ad52c78fb24ae62ad939ea56b127484a52af8d260ac2956cd4301fe41ea94fc2b9057e331c9b08d5ea537221c488528b81ea1b7c16f5289903a052a376c6770dd949de2fa92de92cf162c944496583e64e3a473c70f11cd258e0f9933e8b471f742d142a9857a0aa24b0c30924ed257e2ca935c92a71634998476d8eda4ae24a8c1e92615253601c92fc84c3195c130494b8b1a4b1a4a3c7ef06e924fe01b928a926317a494d490f83d24ab2481c039255d232e3f092b4911b179494f42cb83de0b2a0fec1e903f90a9e1b482a687db0df41f645a58b1616921d9c37b07650ede1bd83b685d30d9c174421b83d6086a10bc1eb042d08660f5821887d30df41f442eb86ce0baa155c3690555080e0f4820283ff07a40ff420583d20812167c1ef059d0e5e1bc839687270de41c9439b86f20e6a239c37f08e50ed61bd83b487730dec1dc446f86fe11ba23bc37f08ed11c61bf84708a37163428d441d8b22107241ac88d1069221e446888690ef223443b4851911a2142411c88d1045074e48781d2905b243c41648c1921e2302457c90f1195222e48788ae9043243c410400f9116003a433c88b10cd211e4458846901f222c407486f911621ba3ffc9030ffd235648188d4901b240c40648e192062382497c931125d232649888c8915b24c4456485b9262216a427c931109d23a64a388e89157251c455493992a62542479c95311e522f64a988bc9103254c440485792a6215a48bc95f122d20064af880091e3257c47848e592be2392461c95f118521fe4af887e90e3257c4384927924e24e247fc92711fd2226493888890f7249c43d48fd927e23f2469c93f11a522de49f88b690c724fc4314809927e2022468c94d11a121864a688609227252c48947f592961fd246cc94b11b11eee4b387ba92bb25843dd491b92ca1eea48cc9630f75245e4ae87ba8b7f245c2df4915922a16fa489c9130b7d20ee48d85be907324642df41d39072074a41bc83703a520d641d81d2906320d40e948019062074a007c801001d1ffe3ff800e8ff71fec00747f58fea003a265c04d0996493a196c36506590ca61b2832886570d9419545198b1a146226bc58f09ad136e2c784da89b3163c26c44dd8b1e137220dc5910835107e2c8841ea463113491843e786fa0f9a1f5c37d07d50f961be83e488eb0dfc23a539f8b16168a2cfc58b0b3d16862c585a0a6cf16549b3411f8b2a047a99dc1f326754d160fa9344a6830e1c9a0530583e24c12984c1f126114c4e32b9312a5a70e1496952d5870a4b5296ec6df25b94b0e1c292c2a5270de4949529d80c64a72947c1f7251d4b2e1c292caa5570dec95552c18b2a4b029cec049249949462f89250a49315cc9245259809a4962106c1f10419081e0f88206841307c4104443b8b3210ea136c1f504d909c60fa827084df07d413745318b2a14c21cfc381073d0e761c0839c87f70e141fd43f5870a0fd21f9c38507e548fe0fb923e886b166421a44338b3210ca21cc5990871122e1c3848a845707cc115422783e6089a116c1f3045909ce0fa827285b307dc16c42dd83ee0b72249c387092512361c3848c844b07cc11243c587060f12277c59709dd0b860fb82e085b707dc16d42df83ee0b7a13ac1f504e90f1e1c183c687870e0c1e143bf87060efa1e0c38307810fde1c283f687f30e141fc4491870e124229cc5950a7114d62ca85348a67165429945378b2a14da91dc385247516be2c985aea6cb0e0c9b253438bf24d0a99cc38726714c8e0fa9322a61f07c498752b383ee)) (q (ReplayFast.packedGroup 6 0x1fcc4ad539981864a7e13282b292b7357c33f8d2d1ac62e0c3eb856301360d1c1ba835306060c6c1888d0d162233e43b181e3024e1e1c944895490af1e1c417c82f12b5206e04d8d2d259e357c3f7843d128e347421f8d3b0d221a6e12b86c087a310f406b80c51a7610fc68e409b813634b434d881b1ab615640f2929f07a2026c1a3835f06ae3174686809d02ce066c412882710fe241c2d287a910ad0ec6696828d889634720fdc12103c107e60619320839704cc17f409b9ac60a3494f809b07a20d7440d8d5b039631743f88d2d0aae4e648d241cb86aa0d745fc81b31a1a317497680d7198e02fc15c825d04da457a04dca21144a0d1c40d8d5b1ac64a7c5c181e50fb2156c2d283d10fe2026c87b8c5d17f207ec0fc8d2d02cb1f640f2855b0b4a241c49c88bd104e2414461809d2786104c0cd819f08221e243d9875f0ec21d740e5816302ca12a437889371136244c3fa83ed0762107a984c06104514a7e1e88d2d0fe24c22146cd63253e0a329e1c7d90aae24d2146c43d1036356c3ec83d1068e11846968d1d1a76155c1468b8306ba0d5462e8d0d0ec61e1c4ac894f121a21fc2d281bf10af0cac12d825d27850a3640d8d5b0aae0f443f8809b0fb22fe41a38a25144207942d28905120e43dc461882710ae22f449c8c5d03f602740cd828d0f0e104c20887890396195c3d9875d0716107c37883a926614a7e21e83d10fe2026c40d8d5b1ac61f641a383751a5a155c94f835d06aa317468682790ec61e1c4ac894f121a21fc2d281bf06554a7e40d8d5b1ac6155c5fc83d10fe2026c118823d0fb20d1c5c181e50b4a242448390f710e6209c49c8c5d06c6027494f82b90336331c3c381c902d21a4c3d88d55256e0ba41788cf89037206c9e783d10fde0d7c1b08c5d17064f542d793990aea350c6968d1d07160274822918727b300f41cf53d7873e0e2c8c3494b8c1e08a240dd3d5279e0f443f785af10360d742bb8d2d18ba350c9cc8d1d0716461c40fc5f70739206e6b18d2d17064f541e887ef0b5e4f3c04d8bf9068e0dd41818d1d103e057c588936f212e03fc6a184bd0ad213c48c38d5502d21d8440d861d046a0f2c360913123261a449b2481f9a3a0f443f7837506064f542d793cf01362fe41a3823f273231741a98d0d02ce1d8c0af8b111037078c29d881b1a860e2c07f83d7033220bc458481b8a7615a42788d551a9a04a40a588191036207c4788827115a252c0cd840507ad4f5623183d0a7a704a40a553d18af216ba9e7d3cf1a594e665fc929f05724e649aa8cc70d26491a9e7c3d10fde4c2621e8d1d087e34ec34880c50d82491c9848438a77305cc29b52f18c320f12967c44d1a39255e08981b69253420c35647ad82fa1dec29b46b181fe06621e8c95707a21a6e1b08b8287a334b41af8c5d013a0d7c62e83571a1a0d1c5fc8d5f277234b468e8631089a1aac4958857051a0974663825b12524b3c1e882b30d2e1a7434d864d20921e9433e92cb235e17dc8cf840323191aae35887ad0d55255e6968d1d17f2357c22686311ac6255c3eb86b112662434460892b12724bc45c193cd86ba19fa978cd5f1ac61f5c22683470ac61e1c3ad87b30ec64bc4686817d06a6317404e841308220e2c1ec8d430a6e15a46ad81e50b49255e3eb8347057e0af462e8cc701860d741a98b831a1a158c0b387630f0e253c4ab887f125e0cac353825b0d0a0aca1e8c0b50186331c344825d054d026e04d836107a14f2e06182b2a793010410653c7a59a066a9e1ccc7261f030c9c543d197060f446ad8d1d27860f446ad8b83261e026a9e2c16703354c3e0f293c5261e16829e2c1e5068e241c413835f06ae317468681670336027469653c38ab234b29e0d18b0816411a9dfc03d277b022c05950f983364b342d243d187a243e29dbc687074e107a1e8c09b17f234749de85af09fe13e421e846308be350c6a68d2d1abe34ec1c5863127721a1c1d393b707a14ef63d2809aa1f32e0c04d8bf921f214ec2d7843d08c6117c68e8d2d1abe34ec2af863127721a1c6a184f11a9a0e9c1ea93b7915624b435550f997062c4468e8bf901360d1c94c93b70b5e118c6af8631277243e48d793a180824e829dcc2bf06be31729dbc1e30aea15ac6a18d5501fe05a40a6819925bf209c40d529986060dd2841d3b30b4d026e04d8d6325be026c29d8d1d1ac616bc5fc843d08c6117c6af8d2d1a761f5c31886870aba350c35384f1125a353445583a707a924d69d485a48137026c123c15f06e9026e6b182471ab61f6458881e7273e241c49c809b068e0d5449a4247813634745fc8d6306ea0c0c19090830b2634745fc809b1ac6091c2d781ab0aee4e3c6a18d2d00f20e2c020804321dd420e1ae8c5d0b264a7c15c82ef198e420c061929925d94ed60b4876108d214629d9c90d12654ebe06182652715026e04d8374a74b1a74159538d8c1e4cea987c44b1a594c26306864aa55b17042e58680a1ef241c49c834706a624d668686a98ec61e1a04dc15f0135091e231845f1abe34ec3eb86310d0e091c35488511269213e14c930881b717c41ce409b86062e0c6b18321271a34745fc8b111706078c6b183470136356c3ec939f12122414483881d115623c441389390296053409081c90252036c09280fd01fe066c6a68d430e4a4ed427783a5276d) (q (ReplayFast.packedGroup 6 0xa5c0cd816102ce28921a6d39901364bcc9f98d5b069a357a9ccc09b03ca4f8294fc0410bf2492a42cc09b25e6356c1e893910246026c97693f306da331c42c8d5e9aab04c409d832099f323cc4834c5da7b60e62512c3431a1928863f293d087630ec41b946ad920a169a086c073005a05b408681b48247048c04d93f2855305b40b7870a82474a7c1548d5b1abe026c1b683730f821f0c09181e503ce2e0c588831b17f20af415f8cc718ba030c15986ad0569048e04d82a906e61f041b68d5f02460f8662e82bf05762fe466381258186500a056c0ad25a1048e6af8d5b0fbe34b404d82a925d2358c2ab85a5120e24e448288f110fe242440e83730f861f041b68303144e288c5128a2127c62e0c67c8cc701864e6415982b51a1a096c133824d00c21d8c3c186ad16220c8417182ef03c205840b9816d065a355401686c90a3600bc1f0814b024a048c16693e790d61fea356c24d0626491435653e38fbe026c9748d630aae1694482887f06e61f0467c8cc701864e641598d0d04b602d60b380b499f31f7c04d92e91ac6155c2d28909103a0db442cc303057a2fe43d9c31b06222c44a008cf88553356c3d981e7162207945c181c50386357c3ef809b06da4bac1b9831306361f043e18cf917f20aa466380c305660ad4922867f0d5b030c0aa826903c24f9c23242a98d120aa442c86ac8f67357c6ad87b31a5934ee0b6816f0059247e0ba81e08f670d345c187df01360db497583731ac61f042ab85a51212242c439892f0d5a1aac3db86870d1234ec66380c5056a4f8c68e434d8fbe15642d28907121624e4497809b25d20dcc6b187c10d5a1ecc34386890f0e34ec663834b069a031448f5403849a0ad205ac34b01695006093814a918b23cc46253ff8b4e4ff69c8814ca7f713e408d5047a08e40fc2019042a7f31c743e853f787b64fd6345841c8db31b643e853f38fe20dca9f8c68b054d4fbe025924aa7c718c49f18bf8a7db18ec9f5c7f9107d4f9e91d843aa7c70c0c108821d063633e4588812705d14f869798d5aa79b4f34207840723094f368c5840523394a7e04d92f29a9b22ac1ea491f98ba4a7c68643d18ab61f642d243b184ca1ef43e0834303ae4a7a146c167016b1d8c195409b816a0ec404d843d1a5a0f440d9891f1a5a0a3404d491f9ab620a63f785ae904b197c137409b905202d41d8809b068e0d843f883550c3e358c6868b110ec634b448f81b30b5e20946ad491f816a0d54686835d18ba0ec404d87f106ea20a497680d7198e094c05f825d04da43948af88bf850e40da415c597123d20a61d88d2d08c6356c04d80b5068e0d843f883550c3e358c6868b110ec620960f393c289b31fc4360441b915a242a088c111021a00b2208c8e909b90ec605a8361279905962d39391029502d605a83b11ab61f940b2843d27c1059605a83b11ab61f940b28d5f08c64f820b2c0b50762356c3f293e10762356c22f8d3b0d0e02d4696816518ba2e0c04e83470fca347404d83570c3e4c646868b1106060c440f18cf9024e4f9c15d8cc701864fac208855f0a9a350c6aa84f10ede35341d3871309ba23ac47788c910ee106c17483d9042214dc15782b502f64f8a208c1e327d6059c1b28591033620a4412882b103a23a44788801117e051c40d841101fe35541ec84191a861dbc29884f108ce13646a653eb82ce14ec2b5819b1aaa2094478881aa7cf026c05a83b11ab61f9430f8b1126320c4467c81271706078c181845f1a7634b40b28c5d013a34742d493e70abe350c2788d4d074e1c4c26e93e991de208c0a553e781aa411a1d8c3b1016a2e0c0f2816518ba0d1c1ab8d0d02ce34b42ac809d27bd43e62ac809d21f14f9615782b527c71a5c13953e18f4a16ba9efc19b104e241c2d053dd84064f6e423889892b70e2c1ed91e290371da41ed851a8eeb04ec17f42eb817a107a0b2c35f016b358c5c1809b068e02d46ad881b18ba0d8c1758d5f0fe2187c588837506060c4467c812712b6059469684411a7603143ba416598ba156c3ec81e5068e289451085a5120e209c45e89391a5a0274209819f0f1200e42f38164a7ab1dec29c495b9706358c6ad855b0fb2079421e895b0b4a34b466389092786030c43987b124f20844174461f86360dd2175c2eb061f114468e42eb868e156c19187d903ca16944848907121620744398827127224bc3c387890f621ecc3af87610eba1ab43538d55057616540be8cc7018607840908d1d0bc2079404d8a251442187c48985bf10f224dc43586f105d60ad43e0837506060c6c58880ff028d0bae04d822f068e084410e8cf905d60ba4167830f01f6058c0cc481b9ac602d46ad881b170543de33985dc815f02bc054802c92b710f42308d1d1a762e0c6b18d5b0ab607943ec85a5120a230c696868b017a107420f83d907b60e9c6aa8d4d0ef605f44a3c5390a6e11e42c3481b8ab61f640f290f7273d1a6e09684dc816b206c04d895b016a0d8c4a383111a5a31745c1809d0fde118c3ba80c3017e1a6c346868104e217e406893cfa04240dc13c90448eeb035c03a825701661b04011817901121f1c34683450d02171416e40b592b602d45c142d78eea05d416b8344816b026c4a3831b16220c4467c812703c60d4c686816706ca0c0c231829f01ae02d4062814b1a7620642c8880092b7) (ReplayFast.packedGroup 6 0x142aa9ec725286154ee2e185c108420f0ca9cc01b07ed54de01d8204aa4b038c1679525040954d601180b2aa6708c491b55318a3a4d02a97c2cf120654b61a586f2aa57245ca94c9410e69549e2f486c904060b34a92c86910794c063a79300aa471b4c3a58706aa371e8414f951aaa43038c3668474aa3f52f448d551d8f3e17d4384551b8bea546632e868081031d3c3834053859e21bc41d400f83d60204029800ea5cb037401c810725ca0b32a8bc8031131545630694acaa2700e4084550f846e543aa88c7a50d01543e15282c0aa1b1274378550b8e5e1bc2a84c847121d541e28983eaaa0b180c1e695038d4a18e2a80c6030c71496e92d83e8a9ff1b4c99654fd81be041aa7dc20327b60e5aa7cc1ad016553de3a58644a9eb1ca437854f38542197c13a54f1895e4cb29d1c65727464c4aa77c061045953b62e58678a9d717d438085d30cf153a6094942b24fb49f40a354e78d4218e2a72c65d2595538e2fa879f0e01538649386f0a9bf147424551438952450aa67c03b299e080aa6ec75929b71cbc04d54d98f3e4bfaa6bc4c70e1153562e98702a9a71b4c07584bb265953469f58636a99f20fc3fc9482a99b317410154cb80fa028aa64c7290e0d531e334809504e9531632b83e8a987005492754c18a262e6aa5fc5e527da243aa5ec591017a074a942c0dd250952ee4708844a9731864036822ca96f197496154b5892a493aa59cc5d040952c630183b2a95f147496154ad89be52ae03183c4a95301fc05254a78d8611d2a52c4bd073d1326264839ca9471b4c38054a18d9200dc102883d10d203741668843124e12844a886f30de21f544b0549f81ea1b7c170549d8cba19e2a4dc5f128e149460269250a93320240515497809e17fc92753078d920374a4b82cd10da21a440a8937260e041aa4bc305060e5256083936d0de1524e2fc829d2609524603e80a4a91f16a42c3480990122102a46c495073951dea3b8202a91717bc383522b835e48aaa44c79f0e094a160839285121d521e2fd839ca90b00dc08392850405520e1e58603263d520626f9334a8ff03ac08d547d961a2c2c2a08b12a8f717ec261839ca8f30814a3bc6f128eb249c42154738b8a0054106547180864932a37c6c90de151b63699340a8d701042fe820ca8d30184112535d88c24d72a33c3650ec6245aa32d3db246d121e2e683c3090d518e0fa81f30561121e24384eea8c31fc430f46d98dba1b62a2fc03703f951762fd939ca7371fbc9cd426985660ad4134821f0bb94fd605e93f4a8b71c3c09484dca59f1f649675459817e0304016416d82de05b4a2bc07300de00b2a2ac1670ec60ca2a29c723060151461ae8372a89f0c74a1f544d856a4f943e09242a897156c0cd544982521c3c26d544790e6220aa22c88112b9510e423883aa88317ac1cc543f8fda0dd242bc34b10ad50f62a08ddea87724244858945125e1cd43db86a69223169ca1c887790ee244295ec08903ea4af29e3d3c7273d50a61849428a8730c24093871105d150de3198960a86b1c3ca158949121a23b42d381c109b550ce2a0855b16c950c609f84eea85f1d8449a542d83ce052aa15c70f0e65318e093812918c550a6093940ea84f05b40da542581e603bc0f054238c620f52a10c4790a192ee62ab85590a7e2ee2a0fc04300f15076090814aa837506c2ab855b1569506e59985591579506627184d0a82f10ec2325415807e045a091c7df0245504e557809d157d5046009801b00f12eee5ac8b67057e2eeaa07c7dd02cb079c0b2540d8022006c059540b82e207828adc56d0b5d43b634e80cf087140f6876903d0502456aa04c089280d04360868396a80f197c138540584e20234704c08901ad0c3e1878de908823822327c1712665193632685c10c9d4f469e8817705b1500614b8342a7fb17d438153e3852a19fa6afc69d1abd4f4695993d105b54f863338272a7af1d843c34bbda7ae2ef42b18de4a7af156c2ab8ba0a7a31b7429a528f8f8a4a3c17e53a7826e0be29d2c8c91215043e0b6810f036d4e662a981e7259d4b7e07482d8a59f4e7c9d387848f7721dc3dd52398926134249ac7d91269358e1c383850a65357e06782b49a1b34340a54195a5be0652208c411118d233641a88cc9ab705dc0f04d438fe616ba696c7bd0f8214dc68ec1d71099087618883750f7e1f0410e485782ce1d8c42b819a9a1b20744184cc78bc60e5a5fcc82f0f092c460eb8536843b087415a81db05fd0ec61a983b0944f033c9d24a258146203c44c410d8c761fe4448409b813604349f98d5e9447025413847b3807e4e3c01643e1a74e4e7a086cd2d259e0432091c1e501fe4ff49a6410d8246026c9f9836d06e604346af87c107c1048e091809b069b4ba43d94123869a048c04d8a27144602c499081d7017e03040da803f005a043c512410d81360d3405881232642075c0da8a271446030405f810d162203e491c853b25e60dcc1b68d5b0fa60c0c0f393fd0b492e0e0bc92a8944b350c696812327ae347242cc5c30ba61c1a1a6c34d01364ba21a6c09b069a1ece9f9867e869b2e0c6b18d2d069a4e642b1809b10b20d2c68692f306e64fcc1b683b11ab61f4c6af8303198e169415e890917f220743d948599706358c696834d2732158c04d92f306e621646ad87d30f7a02642d28907104e)))) (q (q (ReplayFast.packedGroup 6 0x3fea4d2d5852bb2131c801958d1fbe144c55b809903b2255c24a8fb3006a01fc1be8dd50b2e16542cc8ead031e037c4d28ba702062e4440883a70fea3f2c02883c0abb3130cac285f52b1a3f7c80184070132165c0ec8595249e0e8c00a8ead036e12340c794c11ff556163cf84bf2bb12cd63cf85930b2a13342be480ba016202c8018b352bba564c7fd84cb1f661274ac68fdf2bc63b7c2f480332b0a57a6202839aab0b00cc2f495931ff61b1c2c98595113222544238927040a1bcc145877f2b0a3e6aaf1d5931ff61b1cac68fdf00fe164c2ca804b0bf20e7c7d98405006a179c24e839b1132225440789270de61dfc2c0818127de09dc05255dd89822cd6af48ead2bc6577459a55e98132579e2c981d90b2a15fcac481b4abcb165c2ca8495095212847d98ffb073e005424655e3ab1a3f7c2028fb32bc317dcaefc4bd073957762c98595030206342c187a51f35202e805958d1fbe01fc20395e32bbe5784756818f014a202c40995dcabc3578caef958d1fbe101c805807f2bc23ecc2f384a32b8e22644078847014a064c7cd9591040a3b7aaf1c031006a3ab4af08fb2abbf09dc80585970b2a577caf095e31ff603ac24985c527de3d22af1d00b1f66128c2f395c7111e236444d958d1fbe101c03f8ab71baa1654363851307ce11d4a9080d91ec60574af18fcb074e345aaf1c1dd0b2e1f342cc9365077e0bfc2e682dcabc3563480584b91ff6131424c8fdf0f92558a25cc4b92b25577e13b8ead2bc23ecc2fb95df1e933d2476f55e1894e063cac68fdf080e25349498f631132573440b8ffb01be040aaefc04f24955776018818f094e042aaedc39b27b654daaa0d541113157662c985950af9575e2ca8599012a19a41fd55c58f461602ae0c6d505bd569e3d18582968f1dfc2c14b41ab263fea59ac495098212f425584bf1d5a3ecc7fd900b00724a4c06f95a6956f1654ae08593156e1dfc2c181810afa12542cb84c1097a12ac25f8ead1f663fec80580390bce037c3638103102a24ec598d4f50a190e8602783a0965311042248b3081772c9c2278b3c816f02dc05d87f49573251439a4ab7956e57042ca8ab9168e1e7c805925909823eccac98b41093a3fea55cd58d1fbe2adcae084c11baa1664ac98b2908d23fea55bc5950b3256347ef8ab7168e2cfc1ed8b32956f3ab4ac68fdf2b8216542cc879f0f4a402c55b8ab927b23ecc2548b4116532ca41ed8b349573402cae08495097a12ac7d98ffb0072179c06f86c72b892ade7cd8ead03b216542cc8e7b036a063455a8ab907b62ada982c5fd260951f62c9859528f9575628995d3a5aa3f7aae8c5930b2e573e394850cab9b165c2ca958eab9700eca32839aab930134262811aab8f103c1cd4f49850e3d22ae2c1072b874db437955c1a006164c2ca8b0d161614fc58155bf8f860dd2aded4931dbd4fc605e93f0ab77165c2ca8dd10a823762adcc5970b2a351c2a18b7a841f012c10744cb8bee132aadbd58d1fbd569e97d81029bab3754ad387cf0f861b04adb85950b2e37442c98dd30f8656e433a8dd90a82400ca288582ab73165c63f80d51e9239ec03b828705123b7c9e68f9aab6f56347ef95b32b6b56bc7d955b3880a0ff473d95b181aa3fbaad7c5f728e156a61d18fb29bab37542c985970b3256a46fb8dd3088656baad4cdd50b2e1664ad485930b3256ba6eac5930b2e16647108df91baa1104ad7c4651fdd56b69d986aeab5707042d355a9889211446ca55a78b2e2c22ad2c3c1077e00442e0924c84330a9410c55a381d6124a72bce7b0f86395c1b955a18f860dcaacec79f0af9564e2cb85952b25566e24a84a9093e39fc73995958da64ce2ac9c0eb0919563e1c392dcab0f17e49e44e579cae08bc9e68e49047e394aac2c1b10b014f3614d92fc9caf564cac285e32b36563cac6888f113222449e68869102e211c3fc8e772b0e565472b559bab2656142f18397111e22644488869102e211c3fc95872b36395e7228e571cb65674acf82031c91567e2fc82530411567613b829b246e392272bc7290e5e39fc3d093030e0a1b0c36986d5092a39cc72b80df059a0c24083559bab0a564c2f1839711221fe4ac385930b2e1ca4accc15b0a19565e73393651c9956562609588ab2700ec01c8e491c8a564614d85f927dd563eac693cd1cee562424a84c1073200e4722558d8b2a1664ac5c65d07e556262c985950f4a15f2ac2c5970b320f2cac255878b2e1664a4195859cce560e03183c0a79b100c2078e6aa08f4f3482346cb8d961d8c1675581863e0dd2abfc1f303e20962978c06d25e155f62c585530dd2168c9a78732a9e35094a78557b864609caabcc05b043155de3079542aa0f01fc2039506aaeb16ec23a55698cbe55a2aacc28b2ab155ce06f818f0a26524423a88d9100955c646c8810aadf2384436556d8cae01f414083eb1176203c051556388ce14ecab1556b85160812ab4c32f04e5559e3d2955eaacb1dbc29855638a62144c2038dc8aac3144c6e4555f8cbe0a54340555d8cbe19f2aadc7210bb955660c692870409555e32e83f6aaab09c42e58228aaa719a41fc55518b521192aa7c50f2a8a55363f487d0aa9715f40b98586aa9315f42c3954782e614e2aa2c50f0e32141aaa1c2ed045554fe08386f108e6050ca9f5541902e041aa9fc4d30e52) (q (ReplayFast.packedGroup 6 0x56547528513080e1f24ab185930b2a12de2aa8dda814b026408181d9092a131c7548e9d036e101c03f8f6316ca12dc74a85e3006a571c4478899101e211c05281931d223b7c14a829b1d0e3a2c4468e8296cb3aa404c81d9036e101c2ca8ea50a262d947ef8e831ff63a440c98b9a9ff700cc14a956d1d0d2d962c9859516ca328c0c994331d221e846534fdf8f860a6c1b94fb3847e3a2a7c0c5e5006608127b1c4c71d3a3e044478ea9013207640db8fb30f4209dc2fa849506c612bc7528f631d1a0cbc7e5ce8704fa3a2a7b1c51304ee548446e88b72a0e16cc7b1924b005e013cae38e949f033e047d9ce9105123a2a7c0c277013207640db8e9d1dbe3aa27b1ce831e930a1c7454f238a26548276fc7a111b2226c24a8363095e3a9428995072a42195c746832f1d0d3ab630092e11f8d39ee36a8e4181d20b7a365c291041d0a363d0955e82070a347e58e7b1dbe09dc0818ead041e3d22081c6cb1ec63ecc7e58e7b006a040c24a828d2ae6400c7c084af1ff6037c7ef839b111e226444d88d9101e11d4a2485bb1e46541c7204fdf82060a343658fcb2ae612bc7fd80df200639ec24a85b30b6a11d446e88b72a0e56da76fc103051a574ca488f631f663f7c76f85eb1f9639ec01a8103092a55cc80195e32b8d55ce08184bf05193f7e081828d097e5754aee8ead0d963d8c7d98fcb1cf600d40818495051a07642ca9003036e3e045b284af1ff6578cae385b52b1a0a447ef95731e45578e7e595dd20063e047568f631f6639ec01a8899101e51240528f2300fe3902aeec103098e0a32aeac103051a5244ae9c4c71d5952467e58e7b02060a340c79490ab6b094c9e455378bd654daa48c4bf200551267c08fcb1cf63d8c7d98035051a063ca48827705023b7c2fa8fef8082492a365c103051a12bc25f8ffb0d96400a7e5c103051a16542cc84af097e3fec8018fcb2baa51227e5c5972b6a3d8c7d9859907823f2c06a83c91fdd5126ada94490b2a16640318fcb074e34d2adac103051a12fc80184af1ff6573c7ef85132b69573e2ca859925a956d6081828d097e400c7c085951b1151262ca85992892574aad9c945123151261468103097e400c7c084af1ff6165c2ca85131ba1402e2c985950f3e160a7c0cf631f66100cadb4f638206130c1464e41abae3f7a5a3c05b0c0e0ed2146d5af1f660a34ac695b31fbd0a3614695b496830124a5248f587e6170ca3847fb8ffa1fea081c103028620c62c985970a0d0a36805828d092a2d02146c28d11ea20c47c048f58206050c3e185930b2e1f34181884f8eb21432418c03b1dbe00d473d87c304a6213c1b9428da016179c1cd8895124e0a3436386f10206402c146883101f2119c1c481430e524cf447a84d091f34d3c39a48f58b261b1c2f3839b112a249c44c8817110f165494686f303022d1a418c28d1062040c0a18ead110e1ca436595d92005221e805828d0d8e20c42f3839b112a249c37586cb1d5a1dfc80185930b2a13042be46cb8a2656da146c8312016179c1cd8895124e223c4348899020639042cb85890b2a3fec1c392dd1ec6003cade8eac801f1b2440b85e706f2240c06e86f30de2078c0b486cb059e0b342a785190696049c47a88f910e6221c41a9439001e0a32418d00b0bce0e6c44a89271132205c447886906f2040c72085970b2a573c7fd838725ba3d8c0f786c92bba400cade8ead1206037437881e3030a0b34418855b0de520c62c985970b1216542cc8e191bfe04b4a2480b711d220c2aeed00b112a249c44c88170bce57743bf84ab0b2e16541c392dd1ec6164cac985811d5a060448155dda016165c2ca838725ba3d8c36486f2abb3130499e55cfa016179c1cd86c7112a249c0818b318286164c2cb8b30ab87573c37555bd8962564aa61c5c304e53e6e03192e0968312a424e8b411d5937560ae8ab78eb24d5a4d2c4ad0b2a165c24693390b8a530a405c5970b32560a081c9a51baa040c2618fb2820737544d28495101639ecac68fdf098e12fc75690030072100c081839b0bd656f2081c9a51baa12bc7fd958d1fbe12fc8018513098e3ab401c80df156e140424a888f1132236440b847502061b0c0c893031f3556c636086789bab26946ea90030982375480189a50956202c73d8ead1baa400cae18fb32b1a3f7c7fd80df2bb20ff4ad855d99baa400cae18fb30072402c4d284952a824a4aae1c4bd134937564058e7b1baa3eccad4c5f72739375629d89a52b1a3f7c55b85930b2a0e242018dd502264db66948b750a86349a6eacfb3201612542cb85951d5a134401c9293070e4b7444c8f63102e037408349a5901639ec2cb8595134a3fec1c392dd2b26123499c95951ec63ab400a80d9003a173436185c520164b847e5936d2006129cac68fdf1baa16649278fb30bce100c8a883a71b714db62c9859527b257942be857f1f661dfc0c085e70de64db448149a5901639ec2c985952b52402c36389a520064f642be857f1f661dfc0c081af0bce127475680392b86042a4d2d5a9201656347ef85950a261264aec85f7134956a6ace95a9200556762c985952b3956a62fa958d1fbe144caec849b092e56a475655d9901639ecac68fdf0b2a4e744d2cdc908063eca405d58d1fbe165440595852006101caec8fb3134a56547fd8513092e37224d2c9a5095e) (ReplayFast.packedGroup 6 0x2cd47a28595296e1d3c74685951ef23dcc263849708065582a2ec03b0bca080c422883f112e1fe41cb863b2b6e2cd42018b649f6705747d94e919d2224527d9c4c726793a462c98597098e1412746c4bb2b253a1e72b8e62922b575405081031c8a3a0c74689150bca3a34a2e8e9500763a4444887f91132211c2fa8fb31d0e22347454e918b2a52dc74e83970732100c24a959d1d513a36ae195a91d29245675880a11c8a040caea8e830bca56bc74a803b122a171474695eb07313a3624a849d26723a9248ace8300763ac4af18595296e3a741be85e503d23f7c2cb95ed072e0e642018495093a3aa47529589070e4b742468e911d1a0364af7891500a61fe41929502abdf16542cc83df07ba34d2af6c595296e3a741be85e503d23f7c447889112261fe432b95039f663a1aa73c5e5047e540a7d9c5e51fbe197c14b8fb329ce19f2af5c899108e3ecc10155e58b2a166404583faabab524caea55e38b2e165436386c92bbb3a94ac78e8c897312e4aea81af0b2616542bf84c10971575625c80a10996391292cc15b2bb1132e72b84cb1cc5397e16e83448973028425c94931c8912e672f84b92ba9397ea498e570746398a25cd5910f921f0c3d395dd24b21654a498e571cc6397c73f84b90f0239cc2898de0a4b34964aeed4931ced4966aea84032926496473155d5ab1a524c7354e2d8a7e38b2ae9c4af2b2957162599594ab87202c1e58e989bab06ec08a40a1ab1a0282052c4651d4102860528dd5014156961a383729bab130459a8dd4ab3300cc2f28287047e48daa24c4651f4d3d8e2608f629c6f1e942c147fb88ca3f4a396c417168d1cae2f292368b3b178c2ce46eb8362164c2ca84cd2b89194e38889168b7b197c139459d872e145e1e583cf10163efa26bc4b52b2511b630286031d664d9476544198daa1334a8e418b87960e62050c0a51d3a062c04c95e72b5e3a5401a81030bc610141e58397112a249c44c880f00fe164c2ca8495097e12ac7588ea50d8e1064375877f0142160a20cc7290e5e3a3c1f5c5930b2e04ae0af850c814b040c052846d1d523a743fd812b0317202c74c412b9d623aa474a84a30bc200d4ae3888f1136101c03f809903b206dc26b83eb0caa194c2de85bb07ce0df42cb8595079610640c58da50946178401a95c7111e0ebc09587f483173ac47548e950946101c2ca846709a23722095c12b0946178401a95c7112a23fc4938e370b2e16242ca8ea5070e4b7474680e103161c3c378418b89b623bc47488351232062c2ce856689af3f7c25185e1006a571c44a8927111e1fdc1be8e370b2e16242ca85130a2e3a941c392dd1d1a07bc364946f0e561cb4489865307c6246c476944909ae136c1e58059076951262c985970b3237dc2a18ba49fbf165c2cc86050c063a149b28e988ff7101c2cb85950b32269475285130ff63a646e88dbd074e36223fdc5970b325692236c0a508da13146ea446d88da029408195bd0ff60de42f18035081e5124acc8fd71fc6125c363839b111e56dc48981e903da3b3c7ef8f14ab6f165c2cc86050c063bc49b28fbaab33103c01a81030bc656642078035092e541c459839aab33040c2f195bd0b26165c7ff84a302b6202c1cd8fc311221fe428695b70e523bdca4182391e81512623680a50ff6103c01a81030bc60de4ade94491ffe128c1cd888f1132203c4058fc32b32016cadb8ef6ab4720640a55599ab7a3f5c03f85bd0fea0364ad148cd919a1072a24c0a52b323f8c23687fb081e00d408185e3092e0e6c44a89270b76164c2cb815b2892202c7dd83cb2ba61504ae155d38b26362aadbc15b0f86164c2cb87cd0a1a55b43ac5449881e00d42f1849707362264407888f11b211d400680d92891568e03f9448ab3316ec052846d0ff6125c20780350206178c1cd888f11b2144c23a80d900fe22644079449807e056c08a80a1830202823fdc1030b26165c7d18fb70ff61ca439794491ed555ce2cb85990c0a180c77693651f3d4e8e11f8f2e8ff73edcade8fab09321b1c08185e1080e01fc3e187cd01361d644058f9f0c0655b477681eb00b64e8c7a887fb00663b1c1299586a74755b477681eb007e057403f809903b203a408a8181037655cc2e293a305b20c5cacc93c900663b1a9d1c37d06460d6419793ef27455666171831727923b1c0508235100a212410d557381d2057408a8eed03d60df416f923f06460d641978317040e4e8e7868ec705024e8a3fdc37d1e46038c3fd556d807e0564ab1c24d29eb018403c54918b2e166478093651f9d3fee2cb85952b4511b62368eadab7a3fda236cfdb014a11b408190071d5a13147d784050bc212541cd8895124e1b1ca7a8ffaa89305742864ffb8b26165cacc4ead806a13147d7446d88da00d40198faf292e3b6a236d0072b263fdc36381030bc23f6c03f8ffb28663ebc24e84050b2e16542cc8dc71b9236e41cd846d07c63ab44475433809a0e7a6eac7c30f9a37544185003850e3d127fdc1e903da3b6c78f8fdf8bf20a449f74b658b2e166430286031df64d947e340a5814a3d8c5b2405180a2165c2cc83c09d5b226c1be83e90fea244c02883af1d5912de2c985950a9212da7b1c5930b2e3b7e0ad85069757197c33d4b65ab2a02640ec85951d523a740db8ea50a262d945d58497290e3a525b2ce9d1d52))) (q (ReplayFast.packedGroup 6 0x52d43784fdf9dde1bfc2e0824b27911bfe3e187cd0c3a3e6c777925316ca3f7c74894d71d964a9c37f54d7a4a62d947ef8e911f361f0c3e6861d29ae3e7c96f86fea9af494c5b28fdf1d2209042f295cd109e3e6c30e803b0406211444b94d71baa028493d958d1f75535e01d8f9b0b2a1664a6b92d51f760ff406a8fbea9af03542ce536589421bc293dc49f2bd1494e7cd8eef00c211b43e781df03ba1f340f782c924a60bf4115822d045e092c7658f3305661794aeb8fbb06fa4d94a48927b01ba00dc101883d108a2034ae9884f0d9a244ca3e8dd5050e01fcaf780a2a8fb575c7dd837d059207bc044947d052621a40f78913059e1944abd527b9dde092c76585e51e6608bc16481ef08da187405089151baa3a3442786cd28fa06b403b927aa8fb0224aeb8fbb06fa1f240ec8f8b06820a140ff883d1226194414b8272a6cb3a443e187cd0c3a1b8ca6e52539f363bbc73d936524a63b2a9bdc15f00f14d969bd80dd05c63bbc12680610b2e16542f280371e6608fc1019527107a2114a488869102a4d9436186cd109e56542498495002a041c0a18078a8ef30cc2228c1ca80308fc79953dd8bca08fca7393eb04054dee777861d2ada24527efcf9b1fbd4a9e125946a96cb165c2cc8b648bff164c2cb84c30e9e1422236c6030c0a18042ff846d2ae63e6c777862582be010cab1446d8c061814312846d092a12a424f94912b2a213a236c5ff0c06181423694910e9e4a9a9b2c2e305da3d4c06e82cca54f0fac2ff446d8c4a00e430186050bfe18042cb85990c4611b41df92539dde057c129804129e9188e2d885b90c45189630186050bfe16c42dc861d2baa245423695bd1f6600ec4279491093a188e31293750732188c9ee46258b6216e4310862528ed48fea3a820296171f243e185930b2a51f45868b0b0f4e150c0d68ab29fbf3bbc12680612a853b960d7857e96cb3d4c9b28ee6909f165c2cc8ef726ca3f0a37fd4dd292117fe3e185930b2e1f3430e92a7109e4a9c91f95cd0c06202c7e18ee51fbe494c2ff80df0b6216e42c985970c3a4b7cab986ff107a211446c8815112e11d4084839b0a9a141c25f8b648dff5734301880b0dfe3f0a988c24104051bfe92985ff01be1814301880b1dde01842d885930b2e143428386ff0dfa12fc5b2937b021206440c78f8b1baa00f4988807908da08bc101537b8b6216e4408881311b2225423a839b0a7e152c6ae52a7a47e5734301880b1f863b947ef92530bfe037c3028e910b6218740a1810710262054421889512764a9ca4892df2ae60e64312820308da01dca3552df89862ada953c5b10b72542a55bc7c30f9a521c55b52538c06181424a849f094255cca4394908bff17fc01b846c8bff1814301861d2baa00c401c8dd52ae617fc9ce523f8c0a180c30081dd0f9a0bf47728fdf24a63bbc91f8037254d48fe302860324a63bbc0ee87cd05fa180491f92a788da4a16125933aa4a718047cd523f8c023e6c30286031d2209042d88203108a225c772923f03ba1f3417e86050c063bbc30087cf03be018411682b32bae56dc2d887c30b26165c3e6861d0a1a141c3ac8495098612fcab98b6508060e6a91fcfdf03ba1f3417e86030c0a18043e1861d0286202c7778f53267608bc125846d250a12549ab87592b2a521c7e1849f2ae53b960ad85930b2e3b9426385069dcb18743e185930b2e1f344274e918b2e16647b793651dd1395e0f48053122600149534dd58b2e1664acb44cb8142040c2cb85990996181430195970206132c30286030c02245407480451baa3a443e481d906864b7c1768e569bab040c30286030c02375472bcf9b1ddd20ee14b82b52811132e48a80e901421f3c0ef883b05da48fc96f85cd02ba132c19782b3045a004408a811b035a131474344cb922a0bb496f80e901421f240ec83431baa132c72b8e6303764dea73dc24d26753756176923f0ba60a5c73d483b922a0574081883b0bca245407483710f921f0c0ec94d72802011408a81af035a1e9c6ea8277052e3b941a182df0ba6171433c86a10c72249442381fe9bab2454074940106e237549295401922a028472b95c91cc5494e07487c90f8607640228115035e06b41a187a705be48f62e985c50d01375648a80e90142076432f940904de09c4265832f0026375259ac03b299920ee48a95cd06e2575405081031c923b8c76b85e10d8e2cd4236883b0cbe39ee0448273065e5682236c5970b3211b241dc595296e3b3c75a865703da1784ae68ed70d8e0dfc02280e91076215473d8e91835a494a73dceb50b2a52dc76787c903b23b0c1a192df05da3acc75d81ed04f60a941304b358b2a52dc76795cd1dae0dfc3e481d9053e0a5c75d83431d6a4b7c0f6865705c60bb4759860504720a9441d8803042d0dc648a95d50142040c3e481d90b2a3a347488ed71c9252dc1d18b351d9e3b1c76d85e30806125c1c9888f11b23c8c75e8e7b0daa48f41b895032b120a7ca0055898f920764a04834325924c0aab0c08904e1540e91e82ed29af1f3c0ef82b486e3245436a87c306e217d43d094d6a8bb245405084cb1ced3ece3a78fb29dcb08fc11a8ee49d2324540818e9128ba1ca42f285f5074655cc797823f0c76249442381ff050a09e47c4828d1e1951767488729122a028408185951cae52dca2e823f0482) (q (ReplayFast.packedGroup 6 0x8fc7954dd58b9609ba585c5bf06fa0f2c2f1861d161600ec6ea8e5b014211ac1cc8899108e56647954dd5961600ec1be83cb0bc618747d9891508d65332585c5bf07c62c2c9538e4896170f8c58584ca96cb06340844b0b86fa0f2c23685e30c3a0284018846b073222443fc863b0e520faa4d2d2a707c5213e2df837d0796178cae983e30c3a39cc050803108d60e6444c8847109e56647a0484fa54e3b5a2dfc37d2ba616fc427846b007226947a083cb0bc60e6444887f908da164c2cc82430c7254143508ab788ca3f9a4d2c5bf2ba63de4443c74f07d5213e1e5861d06e116fe1be83cb0c3a0dc41be83cb292616fc42795851db5213e2ca94b71d223b3a2dfc595296e524c427803906fa0f2c2f1846b0732226440b888f11b2037c1f1823f048204240c0900b1e6e3d147958f230b7e3c9a427c03906fa0f2c2f1846b073222443fc8899108e205c44788d908da18ec3948595296e037c084820303023b3c8058edb109e144ca539302909f3b6c0c88ec289974a9c76043e386fa18741f180a1122a3934ade8ef70996213c4438eed07960dc2443c61d07c6028472684cb092a4f62427cf01093a12647768b411df5132e30e83e3122a028472695d51d6656f477b85e503d20df41bd846d134a3c0444386c702862adc5858eed0796213c9ba83990e52223caec88d912263bec32895e51de2132c7918ee6961713149ec4ab7934a221c0a18f010c3a0f8c48a95d51d6617941be87c30f9a1d64774933d04821cbc26294cf1dd9269630e83e3122a575475985e506fa3ecc7748241134a3bb41e5884f2999269630e83e3122a131c05093d91c99221e30e83e3122a028472695d51d6617941be8f01110e3ba4120872f299e3bb42628ab6910f0574583815d09822c2c77d43e386fa11ac5b295af1dda178c1e5915107c63c04443846b06fa56bc77683cb0c3a213c2f1839911221fe40ee87cd02864cf4394874f29063ba417f830519dd0f8e443846b06fa56bc77683cb0c3a213c2f18399112a249c4d28ef716ca1b1c8a886f102860f8a443c46b06fa56bc77683cb0c3a213c2f18399112a249c44c8817134a3bdc6ea8efb097e3c043638593110d37561be95af1dda0f2c4d28ef71baa3a462ca851308063622746c5132aea541a6ead58d1de12696235837d0c3a269477685e3109e0f2c4d28eed0b2e16541c392dd1dce2d942c98dd5095e3c04364915106fe4dd26eac9a51dda165c2c985052b2a4ce43948f010d864dd25b2c5970b2a037c06e8ef72b1e3b9a451c25300f1213e01c803b2baa3aca1dbc3b700020e6237fc1e9127e4b9c13045bf8f86018412682ed2a86173416d837305da077c5b2446b892a16fcaca86ff0bca0df42c9859708d6127c4518f790482213a312c443183511ae24a85bf0dfe00dc2f2862506fa164c2cb88a31ed60904101846b107e1fe42f2846d0b26166431d8637079a1a84a2448a38b26165c3a7815f0a1116fe37f80370c4a12542cb85950b7e3bb47db84a11f560e1c96e848d26723d4406c85cd114639ec17193a32a4d228e7db87c30f9a18743ac94db1ed516fe37f80370bca07a4312849501f20df41bd846d0b26165c2ca859909520f2c9a38f01070e4b7424693391ece0364011801d0b9a1b0c2e983fb1fc616fc16682e3045608bc427c46b299d16fe436886b112e16fcaf783968dff189437f884f11463b1c2548ee29147125407c85970b2a228c74684a9268e37547804e8d892a165c2ca8eed1f563756124848d28e64ce2451c49503ba165c3e685951baa3bb44518faa9bab125407c81dd0b2e1f342ca84a9268e3c04451c38725ba4ce417e85cd2509213e37f84952b2a3b5c9538ef68dff189424a849f093612847db959d1f5d1bae2fe80808c4b17dca4645ff91462112235c7290a090f8e394933c86ff1ca40a1850c86fb202c2358f8b07c63b2c1be8fbf06fe1bfc2e585c10b2a166430e80d51baa3ccc050828700625664422880d0f420fcca38955f1f763e7c7888405299511ae40583e31d960df47df85ff01aa37521f1c80b1fbd0df640586eb1f163ccc35287c3087a18743e786c11dde0dfc37f85cb08da4a9c76585e50bfe08fc1428dd52bca3eec1be862512290df61be81e90b2e16542cc8e8d109e34e46a58d5303fe0f8c23594428dd7202c79986a50f8610f430e87cf0d820dfc37f85cb0b2a3a4405089151baa3a3437595e5109e3f1c7dd85131aa53a46405837f1dde4a9c76587c3087a18743e786c11e66189601b862496cb0cbc4b246258d4a11b42c985991a72356422293dc8bff202c1bf86ff0b9a18742f280a10c4a00dc145818d2ab2081424a88452b2a20544278101093e050c7cf85ff25bd18962cb859501b2037c249884e86ff1bfc2e794910c4a202c1bf46258b2e165436386c9109e4b745b2437f9fbe3b2c0f48eef00c252442f086ff0ba2173c2e685cb08da1874929862501422454a008dd5007e3fecaf2884f1f760dfc48986571e22022401680d901d23ccca3e8b648c4b52443e187cd0c3a1894a6e8e908c4b3f7c7659491006e3bbc2f08f33047e080c42189270c4a0fac7cf872909521bc2929ceef0bc220f4447893724a600dc10182411d2218947cf84a9073252d631986f0a4a724dc41e8eef0bc21bfc2e0861d122a500401f820300763e7c3128e910e5e) (ReplayFast.packedGroup 6 0x459c1e59164acf7482c8f85113a2264422b39c1292ce559e609382e6a78b07941a493c4acef14dc2988177265959d61c5855f082524463ee8910ace70e9cb38c70f09b924460f38910acdf1f7c2d3566d8fbe167a0cac1e3032a051aacbc7db2b2d59ae1c5855f01fe42b2998d3310de559a62b58536839f073c20f56678c5a24bab32d5e5289a02cab31c03b073559869358140acbf0cec0f0565d8e220c2439a492f8fbe24bc2d3565b8aba1e22b2cc0f103c1593e062964eacaf1f7c2288164acab114462c5653824e1f7c0b25651a852312ab27c08701163e24b088434ac9b1124a145421a842143ab25c7c106e9592630383b8ac8f0a941305645827e0bfab21c4ad073d59069758704ac7f1304af4563d8076080a445c88b1265247e01d891eaaf3181cabc47ab90321eac174c87105d158ee078960eac732f443ef8303062a0c7cb028abe9aab218441f9236923f5194a6b41bf8066532c4049236833f00b46aa891e833b06740df819eac6f25649eb5635806e48da0a6c14d038205225e7c4f1179d58ce0e48198ac6321cc17340cb8786032c157562fac2a01b434e9284ac5b134c286562b8a1e143425584eeac5305d43855627848608dc86c5625813633dc1848b0eab8f170c2e092ed2b8e035ab11c05f09dd588615f8be8ac3f1f3c3e58079064200749c7960f2c1557fe01e95f8abef030caff95f6ac3b030c3e387cf0f8200f4afb896300c20c6403c561b996e0aec68d4cd3ac32302415c8cd2ac330aec15f8bdcac2f05f41a2561580da08a2a3bd477181157ee03495faabcb031caf255f383ae57cc157561382fa05cc1b1561180d6139c1e2560f86620b7a857d0af218e432ab06d085047241e2b05c06100be0c02b04c7dd03ce169aa8bd5171615581e56b82bd157d5816b0282bd187e580c6225605978a2f44b01c12702c958065e182bd187957de3e793892bee01e40aa95f303c157de3e7801b2bee4e3aaffc7c70f9e1f044b18061062601e2afbd5f7271157f61528bc0abf70bbc11555f9810e069c05955f7866a4f926a6cd4d118d57be5e595ef178d57d620d85a6abe70cd404893e4abe30cd413955ef874e2f3aaf6c7dd11f157ae184830b178957a60d88118abcb022415755e3a726169aaedc3a709b957661ab82deaba71c4439955c9a4d60452ae3c0c50d3d570e3b49394ab7b509424948f991f2169aadbc4bf0a1d2ae655c85a6ab4f1c4439a4ab992121c4455c532980c64ca29a7d34f0b4d56863ed95a0aa571c44a9555a18e22565e35387352b272514496492f921624bc353558997a62f543168bc6aafb04a40b2557b80c60f0aabac0dd175d55ce15e8c74aa4b1b34a9254f1aba653c2134d31b04d14ffe0f393fea5b3176496c550b8bc2542a311c03b0c4549ee01c927aaab300ccaac556d8faa55f2a17c541285d533e2f194cea8970794a2553998fb24e62943c609250d3cbe0f28f2e9ddb17ac7764e918a863a42ab1c0370405541e01a95e89617178c58554bd806a571a9fbc36929794ede05e93f6903705ac40d53b5888e4eda2a4c5492769168e2c585a2aa071f744b054d78bd6535a9c2c251270952063f883749ed71c947b544b78abe12daa2ac34b28a951b6258948087a307941e8426183da098249fc1e9127d4b6e02092daa8130a5ca0444b981f212e29aec4bb28d94926062935c9dfb165492443e387c63bf2a6bc03b072d53360f981f5294f45bc152914ca923075c06b51458c0618148a2547d9402284c22289f6a2c70a1413c9162a20b0f341e7910492ff25ec4bb843f12fd51ce28e83f8a8874f94136543183620472a00d26b02394f6601f815b02354e8e031932aa743178c01d9310a70b17bc3a59354a707182430587d0a68f15c49a342e78e220b9a9bac5a5274a107a9a3c47926794b6e12a92daa67b05cc29a52e78f961f1c3709352a5bf173c2e38644a5bb01ac1e04487803a04e424352878cb217b42ee52858c220f0a929c06703c1431e25184a9218d444e1e583cf2225482e90583cb0792488a905d20b079e481a7fdc0dd16c93f7e12a93a09f671b6416f4f898b3203140f04f6b895e50c2797c543273d3c8e47e88dc9e230d7c9744ef18d2a1772777c0930a4a0fe2776c03b2bb53ba604482729d8f257ca2b8d5b8b2a356a761c7ed2b013b0623180d69d2305a40f2819a9c9b1f74a154baf8d920b32585c3cb270926962c985970b2a2e645d7853f1761213e2a08b328997251439943718b26165c30e8e9128f60dc44d28ec70bca574c7d584cb08d6037c01b884f1cc655647c487a116162d9601b928704052c2e2c985950302063c7d784bf0b01213e1b889a528f63b1c01b837d08da03547d383cd27ba3cba2dfcc19184a112461344cb87c64a9c1b8947b27463b1a1b8c37d0c3a178c1e585bf109e132c5858371048226947618e49014200c40c6846b01be4e0a1b8c3e3254e2c2c42785bf06fa0f2c30e837106fa0f2c2f1846b0072037c1cc8899102e211c1018ec316ca3922585c61d1d822694726884f0b7e0df41e585e308d600e406f83991132205c423820316153b062c985971d2324542638ede9c9b0f8c95384cb0482213c2df837d0796178c30e8e49014200c423580df0732226440b8b0b8212164c2ca81812b4e2c2a265c88709952c2e724818f1db5132e1f184cb1616))))) (q (q (q (ReplayFast.packedGroup 6 0x10fc6454bcd957e2f2c5e48bc7179a10fc4758bce95db08fc5765399816e258c966c6e918a52ae60f28ab8a4fb31442228c4ca2e311e4a9e50dd816e1ad42fb85f90bda1a4434985c10f824fcc1ba8347060643749849171157e2b845728add088218cc911d11d046245328b8c0b70d6a1a442f685f90bee4fcc1a387c106ea0c0c86e87d518b22f0c6288c4d0aae079c2208633126a1ec447c50dd979231ec6418c6d15be18cc6b58445223a3bb48f749638d6a17e42f685f50d42177c4b18d6d223e0b1c01d8d54a1af08fc11c90d6a05f1f54374965a9adb17d42fb86b523e135ae0f3956d0dd21ec49cc4cd58ae64ee2666d27d0e65332e38894668997132c4aa4bdb8fba169a5ddd65101352dbe9c985a095f304fc1804aef8a7212ac2c34aed8472436a557d171054a453a4b1d223047e447a05bc7c1155e02dc30f8aed1ada1f041ba83130c3e258a576caaf18b52b364a295d2816f02dc5578b0e9563581c15f82bb15812abe2f685f5155e2dbc04d8ab10f820dcc33f87a51a8610f4557837506220c0c30f80b70d0a2c045c38afc95631f045578ab1057617d42f68b6f0c3e02dc5668ccd15f12b3655787c106ea0c441818ab10576187c05b8685199a2bbc57a90dd15d92ac63e08aaf0c3e02dc56c4aaf816e17b42fa85c30b821a14558931906062eec15f8ccb0d3e258c1898d6b0cfe2b1c5628ad325d61134a0987db0c5a2abc35389332b2e23043879675159a13c45654bbb95624c6405b85c30b82332c34f896306262b62558c0b70f821a141ba830315620afc15d8cd51d860c4c8178bbb17b62f845f190dd88a22e1a66ac7c106e60dd466a8ac095631f041b98375060602dc2f686850cfe4bac3d28ab11d860c4c8178bbb2caa437415e8c47170e30fa86ecbd5170e2f12558cadd157e2b9456f9607156218c422885590d3a1194910502f8f820dcc1ba80732bed405e5c080ff1a8135d65af80ff18a535ae3e087cb1a970c543ac48efa59a4e7a41ad601057e0aec5ec41518fbe55f207ec0fd202e09e481740fd850e09f486e40b782a2346c0a887c106ea0c0c1b985f50bda35ac5b783111aea170c2e08ccb0d3e19fc1b08c5b06ae08bc15182c510be0d1c04d8cf7143234e450e8d2b1702342c1b381270b2202740f18167032a03f407d80ff016e350441a84f111de59cc6a54d758f820dcc2e093e5087a571c03a867f06c235d4b2780b2a7cb17d42f68b6f0f820dd4188809b1ab23ba6a148cf69aeb1f041b9835706ea170c2e0869f08ca030c12695c71dd20aba6b5c1511a3605446b587c106ea170c2e08ccb0d3e258c18a8c5b06e619fc3d281431aea10f41b083030bee1a1406a809b1a7234ac5c088eb013a5a0c6a584f11a8136d613e901a999717046654d6b82a235ac6b68c5a9aeb1f041b983750b8a571c01e961e9adb2fdc15c8cc49ad71f041ba837319ab1a746b54b878c5a56821ebc6a72b261cda0a8c1510b8617043e0837507ae0c545c3896319961a7a4b1c7c106e619fc1ab80c30f820dcc1ba87c70f9e57dc4b1801327c92e1e3e083d706ea05441b98cd5170e2eea66ac15119aa0afc15d8d6d17b133563e083d706ea05446b69655062a0c0cb1c9605057a1f7c6224b878d3a587466a43d78136050c0a887c106ea1ca4190815107ae588462643d7970e1f041b9867f0f4a350c21e83750fb60c0c0a886850c5a565c353870f125a207445589450e6e1f041ba8303029a0f5c2548d75057e2fc42788bee9aeb31542788c52970f2e1c6b6c69d0f820dd41b981511ad757dc01e8cd588ca571a5c3c1510b86170434f8bbb170e332eb40845f007a571a5ddd619178e0af46204b878b821f041ba87db0e520dcc18181510286171434287cb0c5a5a1cb0f9309002a00f4ae3843d0d4e19fc49683612bb220745dd830103c650725b7c7c10f960c743ac430f8792443a0fdc4512ccd05460a185f70bda170c2e087c70f9e1f04342807100ea0dd4a278303049a0c441b981fb2d021a7c06193892be6078433f926f02420d841ab95e50f4a14dc0a88273087a008c0a084f109c6026c187862d1a22344c5b98d0f1a2e151407f83db21710c3e3ed95970d4e1c44496881d128a05240a5873723ea078c5c341fb8f820dd41888303289e2dbc0fd8c771b6a35b415d87df024e335434e830f02c907ee3e08375289e2dbc1b98311049a0c0c66582bb03f6049cb2b8ce5199b1f041ba869d049a01d46b541fb8f9e33346ba80c32be607ecb2b4ccb99565a446344b6f8f820dd4181824d06220dccb4982bb16de332c03a8d6719a21a746b5c46501865994ae34d67824e1f6ca14942d0d4a20844a495a699971f3c6658d6b0d3a030caf98d6703c21124090940e96df5a4c15d87db0f820dd418883030d0a18b4b439695024e1c44ad395971292111c410814b03c62dbc5d4d2eb0cfd2dbe5b7869d17515a56342862d2d0e33d2b49c7c106ea0c441818c4d0d0a18b4b438c650e22565c2268c82ad0f1144b435691824e595a208c411083d23ae1d396732d1a23ac0e188c9083d5a3e889911cad1b04a49f49672ad170f2c85a568982be1d62b43c1e7125d5a1607c84d0a76b049c1d3871309ba23ac47788c910464ed40e1814aabcb4bb451095e501655a0e1c5855f20b55a06062845f01ae593c0598a210cfd59fe88982792cfb) (ReplayFast.packedGroup 6 0x2c545668954955f1ba458349d585724c245648ac715962b1456986e9087e0f724b9c38d13aa02da417d10904f20a1c4b9916483331e14417819893b317dc2fa8c9e92e7558482b4577887e504a1c6c0b70292118c2f886910f821a141ba838d0c7e513c18a84f70aee0ae45f48bed12e62f945f888c1817a049c20845778d221a4c5ec88c128250e3605b86b30f820dd418180b702924e6c9f99301068e118c34886930b821a142fb838d13b20c44abd88c10136132e1b4853b0faa132c5e686e9158213c42b4857715a210fc5574ad19a422dd46458d249583348c21f8d3089971f546878d1119d2049c3888ac11a261ba4265902e958316441b485690aee345c5b9876102d2078ca8f49d9871a02dc2f886910d262762505ccd919ae322c5b649d991820ae44b9cbe917d610fc5f648c1996e32ec21f8cb8871b02dc0a484630f820dd4181939b27e64c041a385f10d2217041c6822f062255ec126809b016e17e429d86910d261a842e186850faa23044b9836907ba1b9437489d909e215a42bb88cd14162abe6998d350b1e1c3c3b093ad27ad282e3ea868511d6282c6a383a92c6d23361b48d1119d2345c5b98591017a049c46649d986d21f5434885df0d0a344c6988cef140e43741d48591017a049c388827910ba21d44a4895912360aac17395a70d521d7c3028e5692e70b1442f884912e6453cabc920692e71ba465b8cbb197a23ac2788cbe918302dc2fc86910d26170c3428c9307ba1ba46878d211a4623ac2788d24871b02dc0a484630bf21f041ba830327364fcc98085f10d221a4c2e185c10d0a4c24a098ca507ba0e3404d43dda23e2abc143956120e50e363748bed17d22fbc27888eb17e105260a4920b0be202dc349838d289e230431f83dc871b052458680b702921a441c686218c4211042258b1c8c432c6c2228b26871b02dc90581490c4219043e0837506221704348957b13aa1f642c5822f0be22c0c2ab8b0112e6026c57e859f120e22f458290dd04f21c441b48685017a0ea442e891b05561d7c10a838c93ab1a4c57548c195a20ae457a4621816e052464343dd87ba0ae456143dd8d221a4c5608af10c422bca1d4c43f0d0a22bc46082eb27ea0ea41ee838d8bbe437463d86e50719052690585f1016e0524a2789d513b20ae45fa49d98c7e1a443498cdf17c23374a09843f19a1275605b863f0f820dd418a944f06061a444ea82b917da2f945f5844124452756348869317b232e465d86218882504a0a4c7c106ea0c0c05b93f3241617c43bf86910bbe17043e386850c42275415c8bf50c820c4404d8d3719ea17e42fb81271a5255ec68c843f18f65a3c47586e91a9234fc4ec88c7103a21cc0a5814905ce078c7fd5171acfe529a64fcbcd18f527563498cc28c431f041ba8303016e4fcc1a3920b0be21dfc34887c70fb2079c3108c9f0aae45c4188809b1ad64e7c4848905120e20744618939285a4f5c093812919da33bc678844113a945c62ab82b903ce1f649f983470d22177c3428bed017a11049ba93c30b4a0e941bd875d0ebe241c45e8be907520e3435990dd8bf217dcb47438d83d20a1c4898413107a0e3410143e187c21aa264fc5f105721f041ba80b70d222fac188809b1a4233aca1484451a1d18863e08375060602dc9f9834724161a4434986a10bbe327c65d844121ba08bc3108cb6a1bb1a4c3488cbb08821acc652c69328262f6264fc0b719271a4c65c49d9a7ea4edc1ec8d512c2611e429c49d599da33cc9fa96130e6b11e41ec85388c43079c3ec85a712122514162885f19724f0c3d8875d0ebe026c4ea89d90e6a18844894c878be21a4c623cac305722baa208c3a70e2610425e7c4ab0a712da628691710a1d1cde5f482b9196d17c605b8737273217c456c84632736513c32085f70bf208bc34886930d42177c2e08685188e324c6438c7706d202f421f957b16d25a3c64d838b23de477c0ff860329a117c69cc87370be202dc2318691157e2ba431f941321ba2b722f8c0b72732118c34885f10c7e2f3c05b9413178517c605b939927361704349846326121cdc348868517aa311c6498369017a31dc9f285f10be6321c21f8b6919360e2c884823122792da62c884f10ad215dc64f8ca516d204a4466c3db02d2078c46653e5816e1a446498bd5282610fc64353998e6e4e649f254138bf21a4c2e0930918f94f962e080b70d26482c98487370d22026c31f85f916c631f45e15399a89e026a911c12723c1482e35a80b6a3c31f640b251c387be244a86ecae1087e2b7a86bc75f1adb08540294c7fa392470c1e591ba98f717d49058d6c95db037c5b24963895a13ba39bc0b70e6e1904117869115da118c4b18bcf989a313c21f8c5092c702dc2fb85f90d420b1c430883f0d22177c2e08963259a31340ff84f1223a0efc8894aed816e1a445b18aec979b482c8fe83cd23c12d8e93e8c5895db1cdc3e0837506223164b288ad88e6f17b405b86b50bf217d43ea86910d2617043e093f306ea43741a383030b5e4c2429d8b6312c61e244aa89450e6e2bb45e58bc9087e2f1a5b1c0b70d6a1f0486e85c10d264c242d78375060617e43ea86910d0a1ba45e68bcf0aee13c463e8c4d0c662b6463d843f16c632340f1928098f731b463d8c7f16c2322e0f1968c98fb435c9114bcf816e1a44637939918fa)) (q (ReplayFast.packedGroup 6 0x1f1c4eb89db19762dac2ee87ab19723304220942e858b1f041b98375104e1a5c66282d303020d1c18188270d2e02dc1b18321045e0b1442f886919860c8c0f187dd1992275c4ed8cb30ab64d4c093939f18f61b0c48480fb059e58c2169c7c106e60dd41818b25198633240f18209032e32f43ee868f030202dc3e5855b13ae276c9cf82d326a6242440e8cd727a632fa169c9db05a60d8a41ac55b11de512a0cbc7dd032d209e04d869704121f0441a8b250f820dd418182bb0d0a209a41ac6971069209e6598cb9194a32da12fc66304dd07263318a22832f079c2aa825f01fe4d345578289120e072441381969caf0c245c34dd980be050258ec7d51639366e07f8b7493a3121c23d89d0994f111c2268d20963b078c07f86e91a9d1b862b7847f27a21b8257dc449163923ae47584ee95e701e401e80d684bf2abc0e4825e8f5715c457d425f81fe4d62104c25f289e097c7618209194e02dc9f9868d15e63162104cad90f820dd405b825f04121a5c653868f1b36089c18186910eae2f0c2cd87ab16c631f23d5c43d187a312c093821302ca1eaca164d9b862a097a6bbc7a10e11355e22283a71aae169a6bac6090c91355e9d282ea99bf007c1e1412d817a1114096425f8f82091c12f4bcd979a59ea579d5112735097e56c809b04be329c34680b725d61a02578c5cd0ba61a7a479c59110361da4479425f95e22bcc12f8cdf0aea350c35a8c5a99bf2bcc62d8c5f8d1a02dc34048718faa23920b1c711024e0da43ea81e310e2200448b943905ce058c86b425f95e24bcc12f8ca70f4a4e6a12fcaf1194e1a3c348868d25e64c645798697016e04646ba870518be0d8c1918463280a424c66f822f058e217c429931321764b2c808825f049a0a948474cdfa612082466f95fd211d353e09387111999351e2b792c085a70b4c9a94d3382f209c2578cad901362bc462c4cdfa10e08c48474cd7827e11ec18096152a792bc65798c5b15e21a445b14af1aca22bcc5788cd718b533660ed80d699af1a4493e4bdba6ce555c2984af18f820dd43ee81e706061a5c05b868517b624144618ca70d1a1a443478c51187a2bc4abe82eb18aa0e94475953c994f2bcc62d41998ac20662579caf30d2e513c41a4c8781fe3332579c09b0f820dd41818c870d0a313c579844d189932962268b8698bf4b3462f4c9f808a0452649c6590cf5322e0f981f705f5321e34b87c1164a20d263dc1e3273e2424483881d104e58cc0a34c2f929e1e12479c8f312b93086a2c81e0982f0f0ca9e4bfd8c121912599c6590cf92c96188837496371a647784b158faa1ba43994ad3827e2b4ca9e4b098032009c0594afb88fe4cf257ac4870e152bce6258b8718992396472967295e327044df85dc95a71b7c1804ad188fe1b82567c47f0a612b36022811693a30b6437049c99392272c2ee49cf939e27442ee4acb835202ca564c03d00f12abe0f380ff27264d32472c70f11ca54a234bc0b70d261a5c33e48eb88f6143a462c62d0c662f4a460c1f503e64e22417c7a30e09190634b80b70cf918fe3ec85570b3d17c6a308bc2816f02dc0cdc7c1048d0526a27850e816f17c40cd8149016e1a4434985c30b821f042f685f90bee19c435a8b3315f62cfc15c8ad506ea5014592957b049a10fc8b845f183362b622bbc08d04e10f76b3f968f04f245ba1d4c38b227a0a948b2419b829202dc34887c10d0a0dd41d4819b08c60f7431f944f062a13dc33885f1118a23042bb843f057230821eec0b70ce20f72208cdd919162e8a1eec685016e1a4c34881490f820dd418183a90336118c2fc85f707ba0c4462f84111a5e347c21f8d3c8823170c417864109e2347c6a781291a7a02f447584111aed19066978d1f071635121eec5ed016e1a440a483a90336118c46285f10aee0ae4610843f07b915de05b8691192a15dc5eb43dd816e0524a09864117ad066e1d487c106ea0c0c0a480b70d221a4c2e185c10d0a482c0cd863f289e0c5498485f50bf217dc33888c5155e504c5eb8c3717fa20bc1ee8127159230ac27988c09593079c2a884a916dd066e05b8671029202dc348819b13aa36dc703843f1bcd27564ea844b088a37124eacd910882366a0cdc1491aba02dc34881490752347c28789d503364fca557caaf057230dc2208c20955f32b42208c94918317c455782b9185e30844608bfc955f32546318c6b194202f420848c5982e0ae46444735903623149db419b8a1a0d1c3e381e703364d1c6978d570a7e168448288c3276e34f20cdc1e71a5e2e142ac809d0b42241448388c3104e3a440cd8d3d1aae058439a93f493ab1f1c34287cb191232c46568c950fba079c2d38909120a23a44619673276e0bac9fa8ca1194e0e941ec847912e714e40ea84ee8c830ae45fd45f198f20ae460543a9829202dc349867119910e360f3812716dd052605b85f1071a25cc15c81490c822b0a0a4c0b70292118c4b9838d273614ec2f886910b821f0434293f306ea0d1c4ea84fd09e215a41df83a9062227665808b0516062c2457e843f12d702f4096c12d08210ea615c869112d62b245638ac515a62b3c1d487d52c6d27562f8897305720e344ea944f1585275605b8149071a17c44b987c106ea0c0c9f9834708c617e42fa939b0a761a4434985c30b822754188957b01361f5455789d90f12) (q (ReplayFast.packedGroup 6 0x2c163e787cb06020784582960e984330840708c4716fa259c32c8c5e98f719640708c5f9e2219e2623c29f25e5308661080e10f82026c1b98375164a0a7c1818d590fba311c774843d29223e2469c84451a350f862ad83e098431f041ba80e10f820c0ca288c20988f048466c843d02c930863e0868501362c9461087db19ea34645bf8711024e18b40f1927e9843079c0fd8d6719d12ff62fa8678960b1f3c076965895fb2acc57e8b1315fe2c141b38711016a1d8c2c8944493b3026c3ed8b0d15662bf44ec8b00977b09ac04b4bb782f258a25bec0c508be035a5bbc2fd049a0c025b7c13f0a192b46afa83d495972b2c5684b6b83ee03c4385499d933a293a568cbbd1c652b2e5de8ded177a38b255cc0eb022d0f5e31687db07ad288e511931494bf297c29c4aaf818a10d252fc5370902161a52dc2a52af128b6034825e9447156429f8bb6943b1f3cae44a198a8615546cf4a158bde2ff2508c611077d259e2e08966919b32dc4668d0e940f04a40938d68933b28b44ce8b1d14bd28164bc8981087e25f2475c50d0f9613bc475838726a528062d491f893b318b455c49d18bda2ff24b3c5c30d3d257629c8872928711142208a4a923329bc53f843f14b523be2b1854f1bb5097e3e387cf0f82097a463c66107ed21ce2c184d0904f1b54986441f874e107c46388c311d22414ad595da810f021c04281e089bb03c419882d880cf019c1e141cf8e1e0e9c0e784dc8ecb021c565475d82be4c6234bc7a525d1198e331827081c3066c070425fa66e08b2070c25f0412038434b8aeb05762c3a12fc20901c21a5c62380e1160203843e093f318be0d5c34b83750eca2c34348862104be2bac05b868f0d2208243e387cf0f964a4435a875d28e255ec12691708ecb1a5c9f98c5f06ae097c05b869101c20824231939b0eba1d945808b05087e2c0a3d5c9d915d5038605b80e116651ea607581148f13011405987678046045a373c68f0d221f2c760949103b602fcabd86e68ecb1e948b1910304f643923aec07524951b9e27783870d221f3c3e593530d06121c61042d3897e12ac97342c596ee2dcc21f8b7485570c2458e42158ad64e6a070c09b27e603849cd87a518bd065e2ba939a82c7490435440fb8aaa2dba070c2090f821a141628369057203843bf92eb042a1a441ba92e906060d1c1ab80fb16fe34dc50a8a1117ea34240f18591017a2c9412e816719ea049c9fb8801110a206419581470f5203fc0b140fb81c24ba41ab87c106ea0c0c10a869125d6082416282b9016e1f741698b2501f62dc45bb896716e503ee34286910dc209743ee81e70b161dfc1b487c70f96065c0b382ab0dce1c440c2875d1402280c69a93530ade4f4407d475d824e079c2c58369017a200440c942c8dcf1a443e386850f9633a467689f113de355c9a98cf10df22742155ccef140a281c1558d308dc31f746808ce712ce33f2169c7dd03ce2f9c5a88beb013a156447793c48557049c0b1421581c208241628827016e356497483570f820dd418192eb0efe0ae41b487c70d0a1f2c2c581e70fba2e0450e8bf7143e286c50c8d0b032e2c9412e81671a8233dc388812702c634e458d86f9030a1b846a941858b16570c79741638e220da405e93f710ba252448d82ab2b4e1ccc3b28767042a178499840fb8df22b42070c0fb058a03849f983470f820dd4181869106d2082405b87c70d0a0b4c0b19243142634dc6ae8a171a1233d42c887d526a609743b1871112ba2464440894506562c540b58d3f0f5635420b1c3631aba0c8c1a383030d221f545bf8d3719ea078c388812702c6353c399894912864fdc49c81850f11058e5098a1726a61b0c09386911a6e02f42c881e31422285434286e702c6568a169c7c104120ae45928bf481f703844138d5881c303ec3ee82c5104e1f043ae869106ea4fcc181834701c20d8c43982d319f6347c69e8967824e1ab6222816485a71a3c348868d0fba079c2c58369016e1f1c3428d6b12ce1ab416989ef13e651f43888763132b4e542d346ad8fba162c4f88a0313ea1ab44fc42d38fba162c2ee87ab13224e7c482890712720b4c6838ccb19e526462ab85411a4d259e3ee858b19de340c6988d130d5b1c4422294670d5921ce41382c501f61d74070820905721f045928bfb0f822c949f983470d22079c5f38bed0ec62fac23fc44127850386413875d0d1a1a4434793f3068e1f041ba830304120ae405b87c70d0a490c4b38b8506461f740f3858b06d235ac5bc8b7716e2264c4ca8991132e02f438881270bba1b0c23f939f121224144398945122e2004a1c96792b4e1ccc3af80e1042a1784029447f8a7615045be817d08fe14d24b3c7c124862c945a8475d84120ae41b487c11702490c5fb8b251ac21f740f3858b0d0a342c67b87630e22245c482939f0aae34aa07dc209058a0ae441380b701f61a3434042e78a8605a44b342d38fba4f5a07dc1810f820dcc1b18323068e0dd418187dd03ce162c1b48685143a28646b08bf70ab62c949cf8c7b19ee242448280fb0e22049c4398945122e1ccca1c82e70eba1d7c3738d6c858b1a5c66182c525d61a5c5b58697104e0b143ee81e704124ba41a38357198a1a4465d8cb502ce32e422090f8858b1a5c6618697104e0b1466280b70a1e33240f3868f0d221a343e08373068e) (ReplayFast.packedGroup 6 0x1c9456942eb8d160baa243c71d090d33563b78cd4a2e31c94b22464f8c3258521adc35b0c9d014e0f78052a2df018cb11514f807a03548a74233a26608cc87d516d8c2658ba8b1c427250932ce3598cb2a2a3018c02f8a04a25308d4894514f944202ca88fc72f2351440e00a801d00f143e620483ff23092a2654a8a9d08d22a2286ecbd117962f145ea8abf2c9a2f4a860cc09180e113c6004d6d98fa35b26e0d0c12462428c2228dc0803f005c00f8078a1af018c94250c38bda19f2860d2312146378a719ce331dd142b61e483cf23ad428e918844b087e3812850c611085a55ea114c061045142662b2908191fa224a831c40320c540be2a685591c21409e049852b02fd3fee2f5803b29f53bc681083fd203d3ba6913849f21953a4697682289c9b00eca594e33893a12a47198235218538ce24e84a9210133262f3803909524dcc37a49d1999227448d64e2da09208d48134d67881a103c8c346259ace113c3124de99bd2427c25190949bd3129c252918e9adb43d48d382352261201e46888069ad7184c1134d69978a2f4455f942917a903ee0f280ff01f5359e60884491819355e4b38b329aa718b46a7c7db11c927664ec8d8c9a7b020ca624d35a7b654da699c3252a4934c69b395569a1741248d9918d213a45e44a691ae96af14f45ab4c5daa6e17ac01d8c5c9a0f179c9bf4d0181be179c24e915099e7179c8924cf1a142429424e90a299db037c24f915099cf54dc9ed94d68453184c1144cd799ae12a424f91ca99af470425091bc9073016c0f580831071332e02284b5157133268d684a109524622660c0152a6932fe36386f29977300c2208c06996b15640f293de9967182463dc5ed0c913086a9e850c9697143c282813509dd29765388a4914b2113c52e4a719696112c2288a70969729b42268aa0967b1a549618aae9647111c6064b218aea16ba4dcc9b908a226ea58ec6330c6237a258bc03909524cfa370c6df0dc107f640481fc933b2c5c4ce918d0792465a58bd18723260f2c8d34afda74a4fd257bc5431b912bd607f8b2c92c7143c4b1850c957731fc1e783cd236d297e1848d4e945b005c01280b2945359bc31695ac9417430424e90ac923f17ac48f4a0589de14324ecc4491b05274695a9098933b0f341e79182932b378c1c58e148d5759b49d986aa92531f7c494498b806652fa0dfc281037d262619f8d3326652616287847d0a1925fe1e8929b016925de0bb8a5e92e7259c3d5496d880a471a4adc70f1329250e3ee934f1c991986330842307e524663748553259d23ce02d821a91d7130428746b18ac21ac2466c7d52571058e0b180b490bf151447947ab8cb219e237fc6770bb91b9e3e78a2d26f208b2370c0f509211b1602d96488d3f1acc4e846559a262dcc5808b1d1a3d132e15286fe833b20b40ce44118d4a540a05ec0e1017a1f04a2843a9837613040da425f923208064a18a4d0896298a05ec7c1164a104405e820101c201c412f869f273601d4a5284630d2201dc27884cb03ea25b44bd8977130625fc1d444cb89e24e6c03a94a508c619cc0388691250a1a3403b86e701524b2c32a84cb130225f45028979130e256c4c2469f8d0a01dc05e86910f5610463e08b250f824a64208809b00e2038405e820100ea19cc34892850d3e3c44278939b08c61a343488585133a1954373469f817a080420884f1013603849cd8075294a118c33980710d224a1434686a1045e09dc3e0837306ea3c4416382532602095c2c28861179a195441f86e70d3e2b045148993163a27ba34fd68f0bd207fa32ac7cf01a24b2c31084e3270d18863e387cb12e5132e34887cb15ea4d4a208c7c12532104405e8201273601dc28584bf032e026c03a94a508c601c434892850f8e1f3c3e086850f9618849488373068e32dc2658d1e8c431a449cd80770a1615a434288cc88231f0494c80bd04024e6c03b850b097e065c04d8075294a118c0388691250a1f1c3e787c10d0a1f2c310929106e60d1c32a843f1416132c20846559976132c69e4621817a1a440708201273601dc28584bf00e201d4a528463250a1a8411782770f8e1f3c3e5929118fe2f34129968f0bd20b1c430883f03fd0b163108b21167610fc597420184021f04592420181c202f4162809b0d4201c403b822f04ee1f041b983751e220d4c163825304ae218441f8b0d16021a4494287cb0c42506c32a86b50ce60a7ca388cd92d1e58ac837916d040247b232ac7dd0d0a096c57e42c580e202f434892850d4201dc11780e104ee1f1c3e787c10f9619d433992910d6a51c41b9837506a60b1c1a3829b053e0c0c4308cd9107e026c32a8d190d3e275416287dd03ce0f84370469fa85233a232ac09b01c209dc32a8a1311d5195634887dd0caa112c2228d208cab5a3ca2f93fe817b03843e09451017918a620185a7881e41a205ec0e1017a311c5be896718f502f63e08b251842196403b822f01c209dc3428cb30d3e180465a89d915762d2c591898b15ee262458b8b49167a0da4388858b0fba079405e844511f2169c3148909120a251446189170e66107436286551226217c1634cb58f824a624ecc077184232cc4ec8afb996a2bec5904cb588a2111c59d4cb3984232cc03b8b0e99671f041ba80c5184201dc07087c106060dcc14f80d7087a2762652c0f52a79)))) (q (q (ReplayFast.packedGroup 6 0xf3c1e48fc92af6584403194ab09be3fe424e86c708de1ff444a80c5278a0e6c949802f006a3aac73c808725754f16205840907fa39e48008fdd1f12149496153bf8b1e1b1c2c6849d08de238c40b814302b63aac01c94fc9c2f17b47d883cd1f3a039c73085c12956137c7d484590d8e55ec0319611018a385c79693bf11c6211cacc85f91d894efe2c6858f08ee11bc06c80df092a505474953b3a96a243a70bc6c70b92171c2c685890b1e06040f08d3b005e00fc74984a108de55c494644598b16056c0af84fb09ea13e47498f6909421cbc70b40e7807a1704a5584df1f521b1cabd80632c2217242e385c30b2216342c4858f0b16039c7d6849908de236c4688f891e5a021c352802d08b205dc1ff92c31f41039e01e85c12956137c7d4957b00c658442e485c70b8616342c4858b087a4e940628f89109a3cb404386910d4a00b407381771d26389c25084f11c254e96961842f0a4a07829ccc93f26de3a4a932c08b00593abe0ad8cca800f001c75793a51f6a0f3c9cc4eaf9d5e4e947da4eaf800e49942c483cf0792102c20483fd20123f3473e90051fc21834994842d29561974a5b84e50a461f4494887990cf1001e93280071d5e16342c793a51f6a00e4205840907fa39f48028fe10cba52bc7fe80df093e11c43fe8895073217aca498ee0a74b17dc932839d273a12f473e840d2009499693295af1f694e4e2c8858f296149969c99265273317b48045265a732162c2c880071d5e00e49c985df072e22444689264a73f0904ab15393800e3abc9cc80390b22162c9cf9005094a4e4c1ca539f800e3abc9cc939f1ffa16442c593a51122234422986a10b1a16242c7858b1b12362c6c3851f0ad616ac27087ab0fa14eb603f83e6a74b001c7579399273e3ff401c83970bc640242c685890b1e162c6c48d8b1b0e147c2d584f709c24a448e5539f8072127c1ca93bb26f14e660038eaf2b5e3ed401c83cf079240247e6860d00c652ac26f8ffd093e4de43fe88950736177c2f58ee104aa010432584fb00f14e5624a839e9e47063c9bc8f230acd4dfe0c78566a6f316342c780df08e1499622986a51e95001e0038fb52866001c2628fb49ecb06b49de49dd8b22162c9ca4007800e3b842c8858b13ba39f4205939513ba10f41e783c920123f349948b6b818a035a4eecf4b0b1210f49bc900926fe0f247e693a30706018c994860d2c2252ac1288257018a45c477f92651f06593c95e926b03c23c943858b6b054a27741728f64a6ff001c77085910b164dfc9cad4d7272722444688454a6ff162420483fd200a3f840d794b70cba4b2c29280c5029e49ac64f5379800e3b8401d85eb0b22162c11f83cf0d4a331c20483fd200a3f840d793bf04ee48dc94dc45b11a7234c4204cc78b22162c94d40078b2216342c7858b03e2012c6638e7d26f24dfc9c990090bc63d2c3528453119e23443fb889b11b222441cb8003000a001c1f38fcd1fc20e0c031808b005a03ac0748ffd1eca1b3423b5393998e39f49c3c29d25b5331e663937f879e0f248048fcd04aa4e8a663c0350816012c2c8858b08aa4dfc46882551122331c804537f806a102c2c8858b08aa235c407820704ee0a44a658f24a6f3012c20483fd200a3f8414e81af27794dd636682cca6e717aca9953678fbe16929b1c56b1a851bde37b86fb16354d6638d87d0a1ef19b487b533d812a554a93cc461018649e4036c06d26794d3e38c8758a69b02dc923522da45a08b2918c7f10d2648c423186c0a68f17542e38680a67b18641e15333866e4f82063c69324f2031c15853318b96170c325530d8db20b6a973cd1f2582344a967c5e928f14b36a3a8204a58b28ac50492c18dd2026a6d8cdb1074e380a95cc6db0dae1f4295ac71d0fa21b6c27751218946127489052a58bee4932063c0c704e54a6ea6b889308a549f66c28db9074e371a925c56907e9224e4698892a4831b4436787d0a4634bcc98c86930bda1aec6a187572462559c1585231849e4d52913c5fd0e111c562f6864489b703fc0a392a509b51bfe38b87150bb919be33786fe86330c640e5520b88ba1a44903c7ef0d81420e84192c4a3eb0fc421d51df86c24fca894c461018a035c23080c524921a4442687e30d8252dc30694ad1df91db63f1876d0fa21dbc96150cf8fe21a4423080c5248e54644264489891214e2119d1290466090411d90ce94230efc50891d78c2a1f428e5d3830c89471e3f99450a273518c016936300c20ad266fccdf23ea42ba499c62d17ed24b6118823d2271217612e885c8d5f1a1c3ed862d0d5e24b449988e9238d308e61190bca38f22bc0e751b18da6122a84dd187234a129484b4ee98b9a191266fcee923f9271e2e88cde938b27144e3802c80cf17340334de99bd2462c8d884a9213547162e085cb0cf544a68be912921d530a62a386e92691309e614862d184d28a63ed8451145121769f893f5115e21721b8c3710205042e2f5849f01be5212082c10b000a04128e0c60d0c91182630494f6a37f552c0da8586a16717dc33c4c23a1520f2c8594b5796ae30ac2a08c22855b0ab41144b578aaa2d5a8dec4a918b946568d791950796462a63fd18d209210148cf4abb98fe2aec8df83c9238946de11b82432299239e29e88e6999706bc6654b218fca2c828d6c76f2cd14626184967895a7) (q (ReplayFast.packedGroup 6 0x2e4c7d6865d0ae61a0210ac591042a196432e8fa1080210dc6c1421590ce163433e8681113e08546c4489f887a28842c6809d081a2e442b58fac90cf16342c58c6d18e231cc200840d1f423eb432e856b0d01201e01885910b1609dc148829b1e5a3c2c7c386a500fa063422d8807013d1b9607285910b16012c9f782771e5a1a9422d88d710ce083411782c68c473b1400680e5000e227c7d483870c463a4c450883d0fee4e4c7ce8063295a137c94d86190c2212542558eeb1f5a08d449286e51ed1228601b85e1040608fc796462389624a6c311489f800e16342c786c71c2e3a4c44f8f9d272622843fe93c508ee12549a64e178d8e17842c8858b094200dc9e288e311b6236442388d1126e080c378862f08b5227e00386c70b1a163c21e889f08ee036470b489f8b22162c46d88d1113d385e01f806302b60e0c0718f4f03ee00b4a2c8115014e035a22cc5cb0cf9003607280070b1a163c1e783cd28e23e7489084591d8a4a6c7d486c71c2e12642508fad1d264e8c0ad803f2576045c0c081af036239847c380330bfe0a2c41e884511b2203423b800d013d4aee117803f0d8e17842c6858f01b2008c23b88e3108e07fc2ff82771cc206bc059529ba95a137c2e6958309164cb40bb80ef1f11116603185e1087a3cb435292bb1ed21cbc121929b08b218dc48e886911b24dec7d494ad09be173430c848f265a3bac7a780d927a14dee2c6858f0d8e128423b8e93269b03649ec44598082018c3008605078a52b47758fa90496116403c529b80c64aec7b4861d25363ea495ec6c7278a236449b950aa577057c451529b8b1e162ca5684df0c2238349038e0ea2430f3c1e680e528e23e740318383000e178424a91211f5212ac25894ad09be3eb474986010c32184477589251ed21cbc11d86e5273e3b1479686a50c6e248449386f50efe1e04956829b1f0d1b9639785e1108620fc49387f92a161b9437a49258ba20394003858d0b1610f40af88a31d8a00dc11a890f108e2404492893d25361b247a780f50dca159420683ff1cc23e84564808b0e151b9630085cb0bc21dfc37286790d4218da94dc5cb0bc2187437986f10efe1ca433c92070a19228e02088a2a243125403186c7278a236449b91211c2e3b14a858f6904a64dea70bd3c511b224dc47188470d8e018c1c185e10b12385c74993a3045e17fc73080d11e5a4af4785827903fd44869e288d9126e238c42386c70bc200fc0208e931c2e3b12072c5f701c93d9626f8fc89d03137c7fa4e17806e4eca46ac8d11169039e074811a81cb001c07280e71c2e17b47d885f91d8a23547308f2d0b22162c352929b2b31235621e88d51f0e1e9414f867f1e5a1fc49a648d38b22162c352823f050a234c22d48d58bf23b142f68fb11c2e177c796823f050a07fc46a883c913f227c22d48d391a607fa2ffd5991e59039e07280e70bda3ec2073c0e51f5a001c2ff840d0bf23b140738f2c93bb01147b240e79cc2177c11f89dd2a0a039a4eece17123a23563fb939301cf039c7ce45ff9c2e3eb42c8858d0b1e162c2ff8fa90d8e126423788db11a2114c44fc6a51e5917fe70b85f91d8a277446a8e811cc2227c26f8f2d1f3a56642ff93929d0352dc44f84791b09235670b85f91d8a3e8479685910b1a162c3528453119e235444d892307ca16dca7349dd8b8a385c7d685f91d8a129c749946d0c473e7430193930fee2474a738f2c81cb001c95d80e51c2e17142e185df087a17e44ee840b08120ff476c8fd91cea00ec96593d31fea2234a368ea70952188c9ee8f42911b00ec7e290ed272650244528f1d108e22347a149dd8bf2385c2ef8cc7111e1fdc9c989dc998f535c1c984a31db127762fc8e1713ba3b2466386a51e6127762ef8e170bf2277474091211daa4f149dd83929d0300ec66393d30d4a3cfa4eec4df113f163c6c340e5a576001c70b85c50bbe2774072840b006a4f4c1cb888f0fee226c9c993ad0bf23b547648ecd0a3a137c255848a81cb277495d80071c2e177c9f0889f093a4f4c9e2802f0072236c3fe889d112a4e4c1c983fd0bf217242e385c30b123a047648ecd00c6022c965802d01ca4e9244fc0071c2e4aec4ee93e10b8a170c2ef85910b1a17e476a94af1d9a0ff425593f71d924e4c44f87f7116e223c1f38003072d4fde2c7946d09be3a042548dc6a7c317e472349dda576001c70b93e113b94fc614f8f8d295e3e4a4eed3f704ee27741fe85df00764f4c2e285c30b22162ca9b8e4d107a211425487f711aa4e4c9ef845b0d4a4fc29fbc9dd07fa4fdc33f86a10bbe00ec9e985c50b22162c22d88cf11ae23443fb884711224e4c1cc84a927be177c01d93d30b86080c11f93f1a7e23cd29fbc9dd07fa00ec2c8858b0f4a4fdc352823f08b6542446b53f78bbe00ec9e985c51e6a4fdc7388e5d0a3a4d0499e8e431c9e12a413f8c5ca7ef177c01d93d30b864fc6a578f3ea7cb16342c585731442376a9f0ce17081627729d6c5910b1a4eb29efce711c8651b473252bb800e385c95d5341896a4d029ebc4b52a614f461728baea577177c95d803b27a6277420493d0a7a712749e952bb8bda4aea9e8c40b07fa4f429e9c39927764f129e8c5c30bda39e48008fdd295e3fe29e2c58d0b1e1b1c23752bb8bf23b7270bc5c90b8e170c2ef85c10b1a16242c785ed1c2e) (ReplayFast.packedGroup 6 0x394006865d1006148c28e88e10952127475186ed1ff1249606293208ddb0e142c4858b087a1bb4738840b14da233c94886790f324f943e8842d09de04d49b746ed8b12162c0d780450b0e4ef433a88d70dd92386433800701ca003432e88030a3a0e142c4858b1b962a1420588e11cf23fe49e2857311c609dc14e88472a6e3b72470c3850cba148c072858b150a233c6e585892522223670a844d1b41219e00380e5001a197440185230a3a0e142c885890b160fdc9658867004a102c73c8e71119e127494886790ade15ac6f948038a46147432e8385001a0394003858910061254aef8fb11f521284749888d0b5613e427b856d23961d9c1fb86910fa2233c44fc0170052045a3b3c0130ecd2236003888d11c2227c43348e1911a001c072800d0a3a200caef8fa909423a4c7d885230cba0e142c4858b07e2235c02586ec91af29c452c46ed870a233c34184ef0c1a10b49388644809700347d880e5000e162400b802f00963b142f486790ae61e6413b91cb27061ca496686ec913f16442c5922f1c09223640184950a46147432e800d01ca001c1ce8fb11f521284749888d0b121a440ad954e911b0e142c885890b1629f4467929090071494291865d070a003407280070b2216242c58803111a12f47d8889f14fa219c6cc88cf2522428a469c5890d221fc43e848cf8c161c742ee48a18b1634a244fc5230a4a200c446856f0cba039433c85230a4a200c44684bd001a3ec4449c6b90d2216243e884e52491223600680e50b2216242c58df31b96223438c839d1b423ec422687510fa21a4470a488d8b1616446f9850f026a3e22401c5230a3a197400680e5000e162427885ab09f213dc1ce8fb11f52472c9c193c50c96238c11788031f620e142c487af25223cb438e872509ca17749a28a351f3a2a2c4c18f0b14b62582433c5910b1636fc278856b09ee36e4403cdc50dd2370a3b6ce010dd2380a36bc4df09561474a3985d30915116e2ff8ec488ab23fc2b3400d808e003210acb1b086610e404580cd0059072632e85dc808f0394a38400d801a085400385e1008e11540e4845b0816102436b829d0eda1de425485e108aa072414e808b0eda19749658385100e52bc9f88ed511a63cfa403c58f087a3fd47538ed9008a03ac446806309be294c0164779853a09dc3bc8e4d1db11de614e865d04ee52bc7268ed48edb17842c8858b093a4f4c9e2803b11b63ae446888068daf11540e4865d0b22162c73a86d71ce212749e288db11a2201c72846d78a3a51cc011808f01261624255848d09c6078222dc00708aa072432e85e10b22162c22d803b006a00e436b829d1ca21a9422988cf11a21fdc44893930726127463846d78bc216442c58eb91c8e1a9422988d111220e4c663849d295e3b5222dc0070bc216442c593d3072e223c44887f711a24e4c22986a50b1e3cc479f84df1b0d11562f085910b160ff422a829d052e116c1cb888f1122226c46886e508a61a94781445b87fa16442c6858b000600ec1f38eb9116a1a94468845288ab17841fe827f0b22163422a839725260e4c001849d07ce39c445a8925113a4e4a22ac5910b16224446884530d4a394213fc035275a22cc1cb41c98bc20724734840b006a09fc4498396839309dc14e81c91d9a10242518eec84ff219c79a41c984ee178404c829d1d9a00ec9e98c5d0952235a023c0070bc203942c4843d08aa102c20483fd0392011c7ec827f0ba6196c32c865f113e116c7c6876d0dae1de47ea849509521e6474d87d109c24cd222dc5910b161e9433f86a108b5227e2f088cf11a21fdc46c88912726227c9e283990072228244fc4a9093a22823bcc5d30bc21db47ea86d7092a12a474d81af19964cd427c85868daf17843b68fd50ef21b5c1cc888f09561fdc247939309be3ee23bcc3471e263d543bc8325095635e23b6d3d30daf00ec01c8ecd27de3a6a13fc5e10b1219f434087e30efe1e947c6827f0d861b5c95c88e11fa91b5e34994091e6a34cc789427f8cfa164413f86930d221a3ca0489c91e6a09ec789427f8d0219f43f1861d0d81011e2f08589070a1974a5b92cb0cfa1a0434887e31722005c0178047008a4f4c3b6857304fe52bc95c8ed90bba1854446427f8b1e162c7fa8ea30ad615bc2548e0c839316247348e750cba19f434087e30efe1e943c88e5d113e09fc36b87d10d2607247288e4f1a6709ec10446d78d861b5c73888e1893a4f1437988e11275227e3f185890b1e162c34787d10c2a1c8444f8439011e0fe4a39856b0ade39c424e8e0c913f16442c7858b07e615ac6fb427f870a4d142ee8e4f004a07c40fb94731c8e3954738803b04fe34ca22ac0e5000e16442c5889f08aa17842c8858d119e23443fb889b11224e4c1cb9293072600bc0018035094612741f388a10cfa235c5c88c71924a39c25c8d3bd22524b2a492d3df1cca1734a5648d79cd23f647ea8eaf1d3522862e9865d1faa3ee4a368e9a913f001c2f080e50b2216342c586810cfe19442e9865d0d42114c46788d10fee226c448939307ca4a4c1c98fb91d361274a368fd490cf16442c588078d4a116a372c5910b1a020c32b83ec8c471a4421b4215801a188c10a94931cc115ce33e86810d221f8c3b787d10e3a556a10ac0e50b1a162c3728e93100e219c10a8dad1b16100404e840d1f42))) (q (ReplayFast.packedGroup 6 0x2e645c78ba5089a188c5d9457381ca085427e8485073a001c3f5843d22b6140c02680470b1e03fc692936f0eda3a4a242c04d008e121214ecfdd07fa3ec210ac04d008e16442c7829d090a15ac2b48573042a37ba2b9c779000e1ba42b947798b22163c10a8dfa8ae716442c78dfd042b085421b44858b1a163c6d28dd10b1e16342c88df5089a188c70d429d809a16342c7829d1b4a3744226939b1c350a76023843d053a34b42d7429d9306013624284f709f213c402380e5087a0e742b98a210fca0a74026869f0ef21e262b585ae8ef316442c6858914d636f4534843309ca0eec3b587d0809b13e427b848501ca13c41ce8573087a28843f2829d001a001c2c6804d1f6215ac24e8d891ff20f247b2429d808e0034003876d1f621a7c14e476d8812127420583fd09523f647348e9b19963f5214ec047001a039400385891f623e8420083ff1cc23eb43c8829d27061f448e58a2d16121c749b4457381ca13c41ce848509ee011c00680070b2210f42b9876d0f8216ac3f7804d0c8a18342198807089a0e2c705855d1f591db624284f7000e1db43b9c773258237b23bbc433109a137c1dd81d7085e14e23b9c6e91a5d1db62b980e509e20e7424284f7008e003400385910b1a10f41c58fb11f4210041ff8e611f5a1a7c3b98585035e3a4c2508fa909be10cc3b6477389e20e7427c858922b60a7434087890eee3a4c3e884a109c23ea214ec277053a0a5c7628f0b0dca4a549cc4573800e13dc27892e68a5f13943e844ad8c4210ca242c4f1008e03942c8858d0b1210f454585ab095a364c6cf8a4f14a215ac10a843309ca0eec24244ad89e2348c2788a8b008e2b042c6844d086e1a4410a856b1c2512163e8842f8ee61ddc2ee421581ca013e34887aa808f10f42178d43085e00342c5804f2002011c7d884091a51013e4508a53085e03940038589042a1024206804f099e1974a5b848509c214a4948867d0cf20a7c3f387a6890b022caab94b70cba0e142c4858b1f5212649e288d9126e12b45428573053e0a747c384851d8912b67d48499278a236449b84d129263b142428f87053e2772242c5e909321e0465f404f870a1624730924d0cba207c0098017005e013c1fc83f7092a12b472385731ce217a413b93c52976081210aca53085e0e1407280070b120854928924d1d4e0e740098017009e12542568ed91fea1974aab93c507f2238c2b9884704ee24fa10ac42f14a60e1407280070b123eb42f3840b1cea1974a5b92cb042a121427994931db200ec9e983c91f8a139427383bb0c8a3e242979290842b52dc32e80070bce10bc52980e50b1210f47fa8e8109c214a410a8fc5252201141e4867d1d4e12a43bc44858b12162c24e93c5150a238c2b98847053e0a7414b8f971db23c7401d8930842b197496594b7070a162c26f8485090643b410a940903e627a4548cf1d1df20a947a14a5394a616342c5858f172238641f78a911ba610bc1c2800d01ca1bb463885dd0c1a4004204840d1f624e7473c4c718b9a52aa5c8c42f151710f46a14a7d892a163c21e8a710a161fac2d74a71887a140c2d78da90fde11347124a53885e260e2c8858f1b7636542c7858b0b2237dc226939b1bf1234e7e483c91f61013680084a3094e3ec4755804d249d190e18588d28863179c9e9442f886216442c6858f085e1bb43218dd11bea369422692491c351bb62c8858f0b16374c6fb8da7089a492471046438a4a1474217843101ca001c2c885890b1e15a42b5839d0dda260c5298def1b2a37f4226838b0dd237e47d48dfb0942190c749938f2655294e21780e50ad60fbc52986910cf1296e6ce844d1c1d294e21e8a11818a10e24c1c00d000e163c7fc8fc91f6212741e48d9c8ddb163c692442f886216342c7858b085e374c5088dd0885f10c41c2800d0b2216242c7858b0dda14742918525130628446fb8da7085e10b45298ff914b611347104a5b8b1e162c54880e50b12296c37f954c94b7003400385050a1a12f49df8fb094a7183452d4a118a4a148c21885890b562844217842d14a6296eb0881e094a716248eb4a118b1228424c1c5cb07de0efa376c4310b1a163c6d2844d1c3619742c7858d0b2237d4217858b1c324b0c7604431801a03942c4843d0cba10c4376898307e60fe4009808f249a3ec452988670871294e2c685890b161f043e38691239613dc51acdad1393376c2268e26930710c44b0c65d11c11bb6218865d0dda238604983f891a71ee40e381d10f5e49fa449c7cb085a13ba376c6ed09c619742c481e1011e51ca376c4310cba001c2c685890dda130496183f3112612746e4840b1b3e0f244338e64912716342c48e7110ce102c7e083c91b11219e273842f03c11bb600384310cba1bb2401c5910b1a162c6ff84f11be11bb62c6858b25860fe404786ed1d4639c4254840b1bb613c46e446ed8bce12749e287fd112a1bb4205803507351bb62f385891c8600e40f093d309ce0f2473244318cba003400385890a3a148c29288030bce219c1f886ed09e216ac27c84f70ada224c7fc849d278a1ff444a8961070a03942c4889f007e1a0c0f0842f086213bc95a955a912703942c4889323951bb632e88670dda15bc47085232492139446949619d5600e494993d308160f2473c8fc909ce4e92470c0e50cf11bb643383f1000e) (q (ReplayFast.packedGroup 6 0x10f45108704828b051421e8d43077905161de8017000e16442c78569290e051427b874b1b2a560c3114145877a15ac2b48144808f05ec0234435807a49921dec0170ae50a761ae93f2809f42042b34017800e005c3a3804f0bea1e5438140e58bea1c02027c017000e013c3a387950289013e00386f90ba61fc45fe4017800e0ef425f800701ca013c00b858b1b960a74348888c81cb0ef421a804f002e001c2c5843d0dda12b425f8a8501ca2c6c3bb83ef0bba031430444ad870e0e141c184ac8ddb0ef40278017000e16342c5852f897e38421dec58d0b16013c6a88435087a0ef43bc84df0fd50ef606283ef086a013c003858b087a18241de86d10ede14bc0fa81f30b9229b446b8aa7261e27a434093211352158c548452f8392001a1dec589000e10d41de843d0c12013c00b858b039214bc54243bd8da614d40ea83bc8a5f10d42c4843d08f214d40ea88930a5d10d6403804f800e2a2c25f804f002e163c6e38a5b009e10f492484352615013e5458007097e2a2c00384f7105e0dca00bc43d002e16bc027879f000d1ac607f8483199a08561a3830325e9013e02787290429190e0be844d8ef60d0200bc017100d013e00b804f100d0a762c49240809f005c24a80070b12163c21e829d22b6190c02786b10a16375c538844d1c4a1a4498592410bde15ac38046b1802e001c2c7843d0a061d2c595844d26162d0a027c017000e1254a4385890286142c39d874b0c4652ac2e085cd0d32013c3844643800e1b8c3da81cd038e1ebc2c78d871b522e3c281874f163e190c6d5856b14f9190e241834725e910d630694aa853b005c2c6858f1c3a36942c680170b1e10f4003874b2616386c2268dd0802f031400b404f8ede1f4200bc29d002e10f43048643009e10d435884388c870a7421e8609092a001c28781350c86013c21a8439112610b636981c8809f001c00b804f087a137c27286ed085a1e7c3bc46ed8ede16243e84643802e013c3b7829d0b12162c21e88d70d2214be2978438809f0a7400b843d0c12001c02783ef0c861d2c35885f52b611ac61f78385000e162c34888d724ed190e00384950c861a44a754643892a001c2c485f524821c02027c43d109a0394027429d89ee1254003829d0e09120e2b08bf90d610a7600b843d26c5085624a81458e0a001a00bc43d0c121254003858d042a0a7442684350d2a1a441c184df0c8613dc00b8145090636ba00bc5fb249e005c2ee4145800e13dc50a84f90b1a1bb40a280e5089a2a6c2ee46ed8b1a345a0a2c58d028a18b46ee4145800e1b8c3dc858d038e07443d78fb10e623fe44a4849f1042051459646438d2216342c58a34853b001c24a94870b1a0a7468b46098d320eec21c429d853a18240038691085a2854311c8d3079e0f347ce4609887a10e427285890fa219944708866853b16342c58608842b16342c58215053a182627b8d50890738ac2268dde853b001c3698589053a04d41dec89324810a762e984950a1e4b0c5be42158b1a10f4933884d0d22345c24a80070b8a18241de80070da61b542e286c3042a0e7414e43bd800e1b4c36a86c3079e188c7d08f4f077a120c2008e608c471714a4644838b1a163c7d08fa91cc2038c23b925727590ef62c6858f281256a47d08fa91e16038c23b92570dc908562c6858f1fba3d847fc80e308ee237445b86e5275a3c84a048e7883930e142fa81c881cb17d4003404d885e1f44426871d07de1772023c1770059001e21e8047009a16442c6858b000e37fc242858b000e01342c685911bfe36b434889c8809710cc21a87cb001b076c27740078c86011c0268007001a1a441c380e50b16012c37688d70905012e0238643000e003434c94ac801b10f424240078c46190c026804701ca162c21e8983095a0e0c003884d0eee075c553876f0a71001e3218047009a188c4c1843d095a0ef41c18215092a0034072858b0f8e1a4429c817b02ee001c52c802d073a362c14e80751ae9001e003844d009a2282003c0470f8e14e40bb817b0c861a4434a804d0c46260c21e84ad077a0e0c3bc8215092a0394003858b154200b41ce899500963ea42508e92930710f42c7858b1c46369c3b785391ba6075c226884d0d223882403c58f0b1635223f5c433086a1f1c58847798a6214cc3e38d1c8edb05f49ea4643809a15ce2c585911a6d085602680470b22163c2c586230c8608546fb8df31c0e11e42b79564842b0854321804d008e03942c5857309ea13cc3b64573887a2a146d08a870eee1a442b9476d887a0394023804d0c86188c2c5850f28421db4426843303ae0e0c29987770ade2a9a3b6c643009a50842878623008e003407285890b161f043e386910a62472c25e856f053a379a321c04d008e003407285910b1a16242c7858b087a38646ff8e1124ce13d42798b451c52190c3b68c31109a1f043e38691017a472c7a3476d8b1616342c880c51bfd188e02685910b1634dc21e8047090a03943bf804e8ae738542268dca8907120c58d42158b1e162c026843d008e16446fb8da7042a1216062884c842b163c2c585911bee1a44710844d1ba5013602385910b1e013410a84fd090a37bc6ce8dc7089a188c7074485842a140c02680470b22163c2428b2b163e2cdc22686231685121621e82150fd616bc023804d090a456c2b985910b1e) (ReplayFast.packedGroup 6 0x196432d87d098f7049c184942c98e303c40164bf98b8253b259ac5eb16692ece3df8374974f4c6c2ee865f05652e96179965e973334ec0f080d7014e04ea5c8c6590cbe4f2a59dcd5f118e2cea5c7c3f910992d262e194d496874ccc1b587d08d371c4c09493e90d352cee93782b0810b018c1c1802d086a021259cc4950b0e2cde1ae836c966b00eca3283989657357c9374b298f824f2a58fc72506411e8e3d19226878f185438c83c69623102c01a8396944b00d45124af9807e056408d4ac18fd205124bbc9770b052a9e13e803529952a6e26695e8811b197c0464a91852a501a545c07f014529f653e90d30472443a53ec23f04624502538ca71047e08c48a54a71a23608e486a4a698472409252dc039072d294e06280bf07ed0216042884c949f24b48688239220128d607086810fc61b02496c23f1259285611c913693d31efc3e586c093bb018c1c181ec811b16f4137808d056927267fd94d7057e34d24cac5eb1669260e3cf8bfc92fb04a49f4945a92f74acc8bb496d81860ad246bc0c50d22118442646fb82d2235a37bc6f70df64b8a4b5c6310fbe1144841495388a2508a082d381020925263928af891eb12cc47a48f9884201b247bd33d144e0fd2292c525034a15fa47ac6d30a3a124218cc71b0631235e0f2854326ce33e428c48d38b86174c38448c9960201dc5f448b78bda1aec33c48a1894652f2442c51d26b920b62cb93f8816b02d40b3897f110a10f441680d70132512a449c495023237a228dc5c50cf110762fa867c82d70f6c3b4816b1036146c47b81c311921072446c6c701be5252440c5e92ad51696128869f056902ee05d8b49165e110c59d40bb965202ea28dc5a519f2146a43ac35325e5219e1af932e8d531f5c354483b8f261f42410cd6b24be1b02404c5c10b9a1c22403c51f09151ffe3ea87fe9003335c67847ff842650da185c09b06162faa3f5d2ad0c951dce3b98d228dc31b84a9e47b992fa25ec016477981c64dd23bbc7772762445a3bbc4010816441a398c65d07f11c768e991d1079a4732311d66103c118262eb85c90d0115ce3e284ee8a8f151c826905107fa413a2a3c547237610048dc4547881625b21d7c5e319e50c1e01982051012027a174c5d70b9219e2146c5d50b8e19e2124c5cb0b861912101c13102da07820f6cd3b036907a6935803f2802046c0d2814e83a71a2c4b541c18fba18cc18382132b4e23e44a081c105d101ee1ba87f10c9901465cb8dcf0ab6372a022c1d31f5e182408181e90406074c7d780451db61824aea80390206178c1cc81ed111e225449380511df60dc480385732a163df4124828d008a3b6c20293431ced01460e98faf0f9e077c2ca85990422014403d83f51fb610140418e7710763c7a101c0451db61824aea81d31f5e1254101849f075e401a0f6c1d31f5e182408185e3008a3b6caea8039072e2254493888f2b1a3f6c2a38e770c463c7c04181ec8c47011476d8103051e4c14acf86228a8f074c7d786090206178c0228edb2baa00e41cb888f2b1a3f6c020807f03da3c7c0288efb0496081e148820680a3074c7d780451db61824aea80390a8e0de40f587f500a2016c7e341ed83a63ebc0228edb0c12575401c8547020611b42f1837903da195c3fa891300a215cc7e3900700b60dc2376c1ed00fa1fd2311d0071efa15cca854609808a3f7c76d43afab2a3fda142c6bb0cfd074e02283a11db501160e980452b523eba0f4c3cb10163f1a022c1d301aa16640e98595008a4b547ed40458c463fac2f5803b008a0ff469a839683a7074c304822f050a31ec0e981e90c110a160ef86bb01ad07a63078f4504623bea0e9c5950b320a147d781d311ea3f6a0e9c2851f5e074c2f4947b200d074e73b807f050a3ebc4058fc706f600cc02281e9246e21141d785470ffe016c376947b03a6401a376c49508d6036c08143afa93602820e9c573008a00cc91b8843124e211440a883d11b2214c03f837b03d238fc2c985890b32151c3ff9559290a042437992cf00b6016402a8f9903c6060c400883303a624144408875119a50e4a938f5f28aa57349898ff71e3e11cc19783af1b010a1673b8033008a17ac91b8845112e0a14a83828dab1a3f6a142c5930f9a166424a8203200e56547fb849f01424ca43a58b4a840712a424e8ead1d51011610180450bea3d14142828d1f31188e2cc8feb0a2e0f2408193291f8d011602282039e3e09e47a24045808a400c73b4045a00e01142a386230ae609dc04486ed0e3a3d7c1018869059e0c8c2de4203806e17a441e82031e8a08fc26781028e3b022413b95688ddb022431182771f5e1bb4ab48f5e8ddb011480385470ae609dc25480370bd216f419182cf10da21ac4348897108624dc1cc82030de61bc49d9822f0efe1ca4956935b0205011631182771d523d1414380448d6317a491f8cbe808b39dc044804529f1188e7cc82851e89151e06f80dd0a8d1826081823f1e8915ce36486c70a8f3d7cae68ff6895b037c25084758d8e11d21dec64f019e01b20e8c1730ada06e20bdc54712a505169a986c0802f07949e34007887a163c3d781d1038e07342c685910f6a1ee400386e3002e0ef40a28df5100613e427b8b391c0205ec5d38c870606350c35892f50f46380a0bdc591028a005c2c683bd0b1e37d427b84f1000e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x560c942812f86423ecc4a44085825e02143ae8cc2810b193c09a808507a6053a09ac12f15e633140978cb71e220bac0cf87dd025e0214062807307a6193c03183a5070611444648953183222b40f893c9121617042cf94ab026a20ac7638d3b17722db2097c085057a2bcc3ae8d59010a0f4c327812f029f4bf460c412f810a0af40cf82eb018a2bcc039804d1016018c1c18a1b029e04bc78887dd00e6202c1d280a902de035c21e8d1b0c6624b41ea81e5115a2e7c5df890b0c7d04be04282bd05d6031457980731016018c1c18203005a04c40f080f1025e346a1cec31326a104be40582eb018a07840b08f11033e1f7404282bd15e60f4c3278633025e026406a839d08962e7c6f58d7f069620d21ced4a7051e35b2097c7dd0c9e0e9406b812f087a52ac496894903ca2e240e0c7110381067e026809a829f0d4c1b9836d227e067a042caf3009a0e744008af3073a26d4175808508be26f406a843d018a01cc4058063074a0e0c3ee89b9135a26bc4dd8c13029e2d6c2ac859f121223a45c1882b03c224d461649af90160e9446482bb135e053c5a749ad874a26b45e988c9169a053e1aa8171029d26d64da8c08937b30cc5f082bb17a126e6579839d05d6021421080d5087a0314039880b00c60e0c3ee89b913762ffc6098bd3002e2d6c0b682031056025c6ea83c4802f059c2ac8349013a005a4dcc3a511922ea45a682bb169d23260f2884c82f305e45de484d8fbe18b4568416f804a0d740b7814f829e27721cec2eb010a117c21e80c515e601cc0a1804d00c60e941c1839d1e2220ac1748d3b17ee2fd4464809b0fbe18b456881e516a10e765798063078a04be2e585c118bd021617580c500e6018c1c180d7073a0f142e585d10c220214426812f1d8e4b0a400cbe318720aec5ea439d826a0bac06280d715e6202c1c18801073a170c2e480871d8e091c3e08b8e936b58645e3480189f24304062813501ae13e44dc8ec7048e1f04a5b884c873b04d417580c501ae2bcc03983d3009a202c0318383010e0e74a12802d137626d44de89af0c5a53321cec82b02c213e49e4813501ae02640a1932b02be13d41ce824706da1f4c3f38347034e20044e38a4f136a301c5a98ec71432005a527cc270c5a2d6c6198555002d271e61a8c3b16ba20d60f288349003447490e90bd021647ba175c64f15e6560c03183c305d60e0c4e3807328b2075c2e681352656057c26f824722e20db407b87e705b60d4c8e245bf8892300a175c06307860f4c32782eb0b824f2460c42eb80c60f0c2e685c12b0604d44e38af300e60f4c02683a5070620ac7638d3b09f24cac0af84df09ea0e7412387d30fce1c042c085bf05d630d46188c3718523092175cb5705d516fea3b85bf0d4a337a175c59f120a230c527880119be4d243978be305d6307a615c44717df35341754af39016018c1c18cbf17de034c23089c72b060f0c30a87f106e61f443c9813500e61f444158ec725f22bcc9544c1982be21825f7ccbf07a613625efd1f1217e127c90f4ac588c6481a527cc1905d62f7a49ac1212ce124b63198ad0915713d4a55472b818a118406b43d3809a0f1e326860d265232fc32584610fe2491a026d43f0eae01320accc4317920af4642404d80c601340208ec300f101361e3804d02b250fc181872b07a51a8e2ad81e512690f4e03191630fda202c31587d10eb60dcc1a38ec3087a24b45fa83d3158a2f1c60081e71e224f0c60543d39d861d6c3f68373068e4b24315880b074a293c7888c870cf21704a5584f317ee2fac3ef86a30b3e242448388ab12720f4c3c38c2a949f2f4c55f9691178924b622f84f72b051cae31583c7009a018c8b1880b04ee1fb41b987d10f2619fa315c6150e3252aa0f4c667066e09d20acc04d01aa193c0318a690e5621840ac81e90c5629c2430c92d2c4e293a395c277050e09f47619411280e433411c90e68c57013403184210786172c0af941107ed05660178033006201e40ac960c83d3193c02683c70c5607a453e462b80c6057ca0f41e981aa29a403f80d300c6202c20280a3101e2264315872b10c208c42f5839b092a1d3c8ab84a30952454c0f4908c90c3018c06a8a690e56458c40588612a0e177c1d7865f0e921cf43e8878b0cf12186995874f210a12a4892472b880a08e411f85e310c20e6a315c07f080a028c4068845101e226440288530c561cac11c823f10c34cac3a790790952436a395c8532a6e1caa315c405072a541c31585eb0e57439cb2390d8878f013406a806322c6193c40586a108c21fa42319329078e560c1e1929d28e23b0c1ba93f30fa201e4a0888a30f2600bc01f9557255a09dc14e874f09e6137c2c3872b14fa29c45348cc7080a348a395c2c710c220fc5f7910b0e56337a63eca7d14e21014534cc7d046229a263ed02d047e404a579c82b0fa205e497c441b883618fa351c5570aa230aa1e9c38b07a5013640583830d461fa465f86c1248e183499494ab018a235c27d865d2822007c02683f88d47018c35180c51d862bca57dc52909a11a8e031864f2652560c27d807900821fb427d84f706ea4b241818ccd18fa1a8c69c8d1b088a3562351c2bd0d4a1a8c57d8cb72d0e330a666cccd17ea2fdc561965317c93336a3b86a50d462bec5fa968717d1331e66f8239211132fe34890d6990f) (ReplayFast.packedGroup 6 0x242e48580771216513c10e80cf126a242c061892d280524d6a409319143e026c50189f112ea27e450b86870892395a485c92d2796030c15a890b0042173c115893506262324197836c926b030c49682b5003253d2496c6930b8e324a485c0270baa0d8c1398b2906e523a69748357004e17547888273261e171c33e48518ad620d21adc2dd06b50d662ec802b004e175497588e912160b741ac8273261e4f2c3e0885106e5242e47492eb004e175410e890b06aa09cc98788509217030c01388e9289a00842ea85cf06e60db43e0954327960d6413948e98042173c00c8b3711d20c4c10e807891d3030ca288b370f8239ec15a435986aa0d62466c2f104552326189813317660bf2458c31302664a3a456c385070e28fc3b68a56915306042c1436f8fce1e941b748a7947654f4549488baa7a28c243bc877154a1f7c55548778fb61f7455148518b8e17541ae867a909b0d84997483b933254f44d14835870a0e1cab248238ec61a8a2b6c56d0ded033e34e8383070a033c21d48058d2210ca400c7c516951fce3a5948a8f3b00ac1c08019070a0e1c5268a570a8a0f6c90a91e7093e11a485c93fb14a91bde0b98d628a9315742a28a9e8837033c9314359a4660dca101c7610a921f5437488f1185d04be0f388cd10ee4622026c80b009a04bc65f841b0dee0d643f487d104064d821acc04d025e32fc93c87f106b11bde30a816f2af649146af4203a48a05bc65f86f70cce32fc37b83d528c6202c10146f7a55e177e1de82b284070ef4922813f040609cc19e81e0883701340978801077a4e2c14a93f287ab4bc46af9582825f04bc326804d2652357c964938c8407018c1c185df282104be02680630fe64bc4922816f009a01b451383bd03e604bc03183a50706177c5648b7d10764bb421e820307aa3c4420d43d5874a0134097838300c6202c0f983bd25e245b4922806d144e05bc2ef8ac916fa20ec1ea92ed087a080ca088b4325d2106e20d8bf48407080c60843d580da4bc4922813f1f124bc4922929700da018c1c1880b009a07cc1de916d144e05bc2ef8ac916fa01e4021803f2206186419d83d52b820b7c7d985d30b8a19e437b850f09a21e741b645df80e620ac0af809118e248d228cc15f06d90f565d2928a865b1f4429483c6848b1e643c887d0825f2004036880500c62b245be804d144e18641de81f3070620ec287812f0cbe091437c8bfc848b17d45d3412f900201b4402806315922df441d850f25e2137c03c8043007e440ca089245077a0134268812f25e24a5c036813f144e202c0f08ba506da06ac0bf856f27c504be031880500f2010c01f880100da2b245be88351076143c97884df09a214ec15f910328220134513825b248a04fc0b7916d077a084440583a50606078406b8161087a04bc1b992e90fa62134a058173013618bc12d865f0cf2177ca1d966d161a34646ae8d511a120f543b188a7115222c443f88f112722144411832d0a321e0c12294a10299213629d858302fa026c317943b2cda2dfc6ae8d090696058a097c36b066a06ac097483ba592491241ac801248a4b2441a46f78fc21bdc9a74835900220140318ac9009a026c0368b7d074a4bb421e8d590fba2c3c68d81e712592016026880100da289c9789245027e05bc1de81f310160e0c0af923503c203c404894569003013403187f39abe4a144b645b38842555a1e9c7f1048d0f1e95c849086b30f1c360414f86b24dda09ac7f3036904be0bf85270fa102160b782fe809b193c03183a5009a0f4c0428079159200bc0218041026a166c0a782771e2204bc20a80c50e56035c21e84210b66080c20dc09b17ee106c5f447f382e253ca20dc84d0c5a079c1ea841b15a9080e5638c13182a080c60045b394d229f4538807f080a028c402880f0fe6226c44c95070b660fa2097c14f1e22018c0429103009a193c405958307864a142e085cb025e19e23f9c4950a1d053e02680e100c60214564814f0f7e05bc175c32106e9080e0f3884c82df185439294aa829f202c0a7820302de1704abd80c501ae118433f42039016321c3f8867e82df1a040a7c7e710764ba209ac063010a01e40208043003e504456483d3009a193c1d28383026a05bc5348a7d04060f0c2e085cb0b9a09c4175814f0cf90bae07082eb087a1fcc6228cab192231cc3198bee8fe70ae4143827d19ca334431990e685d70bac15c82bf09b2338a175cc45057a136465442038c9e29a40628b7d01ae1084538840519060ae466e416f809a04d40708063010a2b241e9816f16fa26f423084d882df013409a80e100c6202c1e1861502de26f43f893f30fa2067e3c992ac82df021403183c30c2a1734ac1804d01c2440c327880b0fe64bcc98c87d10642252419982de829f118c3f78144826b05bc03180851592013432783a51e2204d40a78c37186a301c3ea819f018a035c21e8461186618b434483d511161a9a0cfcc07186a440c4058063074a560c9428c1b033e30cc097c7f1025e0dd20cfc62d1855053e327804d010a04d40b7806300f20104021910315920f4c40583a514fa218415e814f2b064a140978e2f1b6638143198dc117dd04be3f893f306a604ba0a7ca69018a035c2308421029e378a0b7c085009a193c09a8cc2829f10145384135a206018c564880b0fe64bcc98c8b7d06a6)) (q (ReplayFast.packedGroup 6 0xe0400c8201022e2634b358a608403012c5468a9f09f2080453041cf839e1d8c2d3444f889e158c2af8a8c889f29d42b08a64839f073c1c283870f3a113c3e287350a611e761c283870f7a16ac298444f839e113c6b187358a7656942d3873381361f5400b804b26324b14181878512aa25144cc87328b4f005c515444f87060e1c0ea84ef048e1e720e7c01700960e0c1c3857482d7026c0258a6f14ea29940f28918802f005c428804b07060e1c2878b4b02be2eca067c04b1411005e1b2809b002e283c2c68769089e169c39a843d00560084013801907060e1c2318a7314961f6c067816b0c5a23b445781cf14ce54f427c8a310f721c44ad9965c8f3b012c28547358b4e113c00b845f14c5169e2278a0f002e169c2a687350f3a026c025838108be4b7c5268a8114ee18b41c58a008f3b1cd450785a70a9a113c00b804b082a0f6c96f838107060e142d491e7240248641e5879d14a11cd62278463002d169e507804b0b4e151450445a7889e10f45078017016a4bac4c7873508be2682100c09b00960e041c3838b040247cc2348a7903362a2496f862d23f116961c5899e889f005c6a180170f4a4bca189d057062641b20b5c7db07060e1c067891b0e1e1c444458a66802f026c0b5844f1532005c33a89cc802f29ac3ee801723be269a227c16b0136113c3ee867523be27f44e08017132d113e0b5804b14de2a1c2a283230bb2171c01385d50b9e0e1405a827513d6113c15a8a7f07b63c448ef89cf0afe09748b5444f816a27ac5378545070a10f439a88d714fd05ae2d2844f0b4e4bac05a887710021a1c0b58a99134e005c78889cc90032a8c54e89ed06b311041ac465387060e1c387871113c5169e2c8887706ca026c0258383070e29945378a73019e29ac473853d08921da4533966d2a7a24143298a3082d7169c29f844102d5169e1b2809b0096229c42f8a86889f21dc1b2809b009629dc53f8a8114f6298c2c588e7089e14f43b489e70b3e1c44486891b0d1202d44f245a580960e0c1c389f10f962d2a2bac8010adf0e141c385392a9614c2225c4f9022d0c4e24e907284030e041c2854507b60e2c8f3404b81360804025844b0bb200ac05a8f1111920c4c16f4201840215d450b804b09ea29542b78a3700ee26dc0e089ba8adf0e14222845114f2235c54a404b889608042ba8a1707060e1c2d3953d13b6012c4ba856f087a50a451c9609120a230c1c288d7146628c49db80b513bd012e22583830b4e0e141c3804b2a7a15d450b87dd040215bc2e385cf04be25e430e864b12de58244848905128a230cb2e8a39146628c49db89df018616924b7c7dd005600840138019130e26043dc853f0b3e241446193b712dd25e62ba83830b4e0e141c3804b0896276c12f953d142e171c2ea8381070619d451a899d12f250a451749f583ce578a4edc44b135f171c2ea89899e2219f22d3c50d0aeb112c0cb8201089615d42788a550ade2a3c54a92df0c5a2c841c0838508be03545338a7907b648642d391e88403262410084ff142d26263ee82010e1e112c2b780b51e220c4c4d792eb141e265c4fa89db147a0612189c5d9005617541ab8989265e0c4c16e49f187060e144de49e18fba3cba2d1d3910b4526be1b2836913c115be2b78834840308044cb89af2c5926d63f38374935f112c1c287e510a215d450789f9032e16bc50f92df13fa117c316854d14060f6c90c4201889625d44d789b5087a288450b8383070a2abc10049b5889615ec4da8a17144227e40cb845f143e354c50149b582520e041c387dd03ce250caf186e32d0926be181884c8897112c515448387060e1c387848281fb03f450d444b813627c44d784ff142e26643ea84f5141a163c4fc8a3b136a27f4225863f120a28f448b49f19476026c4cc87d5268e17642e38703016a276c4f88975136a00ac1c08019070e13c4506858f0252471c08a899709a2078c51f85691406283c0b48a18947f066c14649f192ea026c50b89f10a1928ee1c283870ec628fa4f8c58b13321f544da8383070a0e1ca9e89f1147628f448b9467147f1d844fa876d141d28f61c186890d16287c9248a029477206463d499987060e1c38787111331286e8ac90eb050240ea453c383070e1c3c38888a693cf0e0c1c38a332a7a29e2241c7110905277e1c1838713be54f44f3483b87060e1c387871110752866345951e93c72a3ca9e8a3892df02d44b749dd9cbe0d8a4e3d2ef0d4d26f6062843a937702d44f349b9851631724dac369135f02d44ed49ad83b21f424ccc9f12a7a28324a9c5eb2c7924f62f386c90ef221bc49e950c926b1c6c17d492d8b1e163423b490b8bd6572a479c7ed06e50b9e3ec82e691d300ac00c943090af17ac91b40cf8d121a1c4f180cf14c5201630388f2890728f4a9e8a968467218411943598a7e1cd215ac383070a20120cdc383070a1a4422e8432816b0d6447480c312160ec40cd92f306e61f049e5825b132e28ac4fa8a17069602d20cdc0190336008415a944f00f10ad604d83470bb2171c38180190056066c08a890b07620e041c38997145627d44ba87630faa059c0f182b509a2120c04c853b10ad120e4ba802100324bb421e85a900f2285c10e942913e10ad60f18a2b258a120c504419b8bb200ac48583b105be030c01085cf119201dc115819b0569) (q (ReplayFast.packedGroup 6 0x10ce2ed8432851b05d414646f78076215a36dc6db100d1b9e01988808d17179c45043af8bd60eba244c5e5273d05de0bb84888ca7001c74f4613800e3cea2ecc0071f4917560038fec8b9f001c7f445c9800e3bca2e3c0071eb1169e0038f748b4b001c78b459f800e3b422bcc0071cd915d60038fd08adf001c7f2456d800e3fc22b0c0071f79003e2c6800e883f111420f43e18fb20f822a8cb3d142115262e68c1689074414889446984f6543a227c6d329e1112e3ee943488671c7c96c43818abe40ba18fc6130dcd0b8617092eb063d0d263dd9438867f17242e88648863f0c7c4df81f703ea0b8419f8349145a0e02209c9490a190fe60038f90873b17242eb867a872307dc1c7c1f307390e1e46089d6870b25a49a889b2869326fc4f9834913250e0e8bb832522bd0e060f881f507020e0c80c827d21bd0e0e13c828720610e060f881f520790dde27283c486b74624a239454863f3c44170d3f305d10ad65959388851b0b441a242898d3a231a12fc60f04a24cea10ac4df25e1080e01c85e7260d080639d87470fa1073e35a86bd248106766db8b930a9e36b20cdc7170c35061634887e90eae1b020bdc17b21f246741fe918a82f746648d28403230d05ae33283f8825b14e4299876f0b0d047609f87252c55033e2f68678816b179c1cc409d863e2132025c68b025900863f495808033422453e82391c65005e00b944f0042006403c8ec3002d00ae87a94cf230d009e3e387a6802f27f400b8385070e0674013843d056a00ac288876d148210fc456402b8056012c0ce809d273616143f7818480570674013843d056a097c05a8027019e012c2ec8385070e05ac015840b023a4194a71849d20d504761bb80b480570e141c0816b070e4794013843d144202d4067804b0bb200ac00c94e323d6128408e90a682d7009c21e8a2110a202d40ce82b5019e012c2ec802b070200641c1838707fa10041bb905320b2538c20b905f14f61284234900f089629e205ac19d27360276013819d087a0ad412f4027819e012c05a816b016a0274067804b0bb2171c01387010402066a013c09d033a033c02585d90056171c1c08385070e1c1c0cd802723ca47ac25090a7245623a433a9055239e073c4e04027833a19d4067809d0b8e17640258707033605ec1c58026839f0e041c28289230905ee13b8385070e073c90b84a9216e05ec83287a523360a248ec41cf84ee0e1424e849f217605ec83587a523420a248ed419b87020e141c391e7242a127490d4027805600840138019138905ee0d78b08816b0274067804b0bb2171c0bd819b0e0e02d20cdc381070a0e1c0cd85a923ce127490a419b87020e141c391e3093a483205ac385242616a490d409d833a033c00b809b009617642e38381070a0e1c05a809d0a221db44288701148e1ba4231835b23e1027605a817b033a066c067809b009617642e3809d0e02073c374820327360e041c385850b5206bc5ef420387020a342d482150405073e54f83db150502760ce80b5019e012c2ec81cf0af20ddc170867529c60f6c4d3809d13990dde2bc819d004e006433a80b285c306740cd85791342033c02585d90cea538c4e5809d813a16a410141cfa73606720bdc19d0a764e6a05ac0cf009602d40b5c53b02f620d40b540b5819e005c1c28387016a14443b68a45039e0b841adc38b11590b861c380171dfa026c3ee859f120e22f4170867503390b861c383850eda266c4e1809d0825073e1c380b500960e0c2ba40b5833a073c05a428da3f6101483b41cf8706492205ac2e11406067400b804b0bb2171c1ed8a43039e0a341ad87710fc60d5c05a435b8136194c3ee859f121225140ce80cf153e2c54189c30329010a3600b8a4300961764015828d0afd0b8654c83db14fd0a361ad857c842b10148f8420387020e1c189416b889e15740b589aa833b26bc146417b8aa2151454c4117a3f2417420391e8816b1c1c3d34017819e27f42d385d90b8e012c00b87010646026c0158021004e17541bb83810b9e0e0c1c283870dd215740bd82e1016a09d4116819d0096045c00b82018afa15bc3de8587030b171c2ea94510d01045e00b8117030a265a0ced21b244a47ec90491b522e6455436680e3071e0e443038657107106162e385d5238e1a020bdc9fd0b4e157404d86e9022e17642e3804b002e1c041c0817b030a1bdc2d291fa830b06740bd8383070e54f44fe85a70aba026c37487d50ec6045c2ec85c70096005c3808365039e15b44d1858f030a245c342838107060e142d484331342169499341cf87060e1ca9e804b0a0906760bd8383070e54f404d8117009600ac1c2883b0ada551c458850882f70e0c1c3953d0b4e026c37489fd0faa28340bd8a0e830b1ba43ea87631282253ca1582150f0905ee2ae876302f623c44a7878282d714ec37b8548822f06042ec85c70096005c380809b00560e0400c8387089e073c2c281850ec60d2c0ce8a6b14ca05ac6148203022e13e4533419d830a0d2c3b180170302012c0e78585089e17642e387010136067439981850696026c3ea804b150e07941f0419d8faa0e041c283870dd2486c91291fb0f0a101424f819d12b1061600b81810096073c2c2844f06ca026c2418a75153e080455487dd13c20614482868511e2206c4f88a828403012c54681810056) (ReplayFast.packedGroup 6 0x2743e1837328a20d7c2a1409d899e164c6948343014a0c4c092809d014a133c2ca8599037256ec0e181e7038a04a42a08dc51b220e9ca4083150d3635c2094c1b90b2a133c04e81c32b7604a42cc8dbd1bc236243ec86ac83b33a3c3ab89148373027429d87c90f8607641b087a70372131c4184125aba202762ca84cf024a0d0c12e809d0b26165c2828125824a0d0a0e2d43d1bd9049629d81d9022606e41b084d4814b02940c08342814b04942c984cf1a52029407c84cf0a761f243e185970b2a166415b82bb0fbe07146dd8dbd164e150429e81e71b8a36e41b0884d0f4e232c18186e329d2370a15dc4cf0b2616549759314838b1f7c22481c4856f0294267853b0f921f0c2ca811304ba0d8404e827b0f4e17d4383425d84ba154c29e8de084bb373c2a08dc8838b02943e183750606165426792eb2b7603e40e2815d0385071609489f48387213c5964125814a03e426787c30b26165429f82b7134a2e745b08b9f064e049455a85011742070c15f861f16a9070e5cf86af171904962678593173a1f7c4d281290aaa27d2052c4cf0a761f3c3e181d90b2a09740db853f0a960c9c0528b61173e1a1c0e18ab503ce24a415f82bb06ea2d540928b6c83871f242a187c30a7614fc34387df038a1e9c2ca84cf173656e415b858903860d5c5c583650ed214044ad8ba08387133cadc82b70a7e070c20f85011741107e387841f171907162ca84cf173656e42a182b70b121b8c37e8ba10e1e15542258943285614540e295b28aab1f0c94c40a58a76076412e81b70a961654267853f064e02942c98599031e1194737454b899e164c6944543899e164c2ca85131bce376c2a78b9c8a27144c5d185411735029629d81d904ba06dc29f84cf0b2616542cc80a504ba391448a84cf0b26320c2f6867d0cbe3f2a052c3270149144e2a1855b1bc1135626785930b2a0e064b48d2e8687133c2c9859526d9097629d87c90f8619fc12e87a706c20adc12e853b198216542cb827b092656a4268432788922e7c2a18ddc856f133c2ca8381056e155457b42b7973614f45cb427b8ba6171433e425d8cfe16542cc92d5099e14ec3e787c903be165c0ec85f50f4219f40dc85cb0ba6197c660940d0686124c970827b122a0dc410882b7064e3e3c78a819104b90c9e19387c903b20d0c26784d50a26150c78d825d97162d8412e8b6c864f1f240ec8343099e16545cd8c811af6336c0c8825d1e1109ee29d81d9037216542cc92d5099e187413d83271d323e2c7e1819129810c9e29d81d9037214fc20b83268a7f133c2c985950b3236f46df854317290c9e2c98599014a14ec0ec81b9064e135626785930b2a376c5ce851303223e52193c61d0b26166455b84cf0b2a16642898ddd173636f43438189125d09ee3e481d9068614ec0dc84cf0b2616242cc8e3d1d3a3e3c78a8fd71f7606444d28b8b173a2d845ca8b9f09aa0c9c3ef827b08921a1c93044cfab1a133c2c985990a7e0ffc20194492b1a14fc26785930b32119420383ff2b5239ba29fc4cf0b26166429f8fa308121fea29fc4cf0b2616642328fd32b52103473544cf899e1f3c3e186c10a9616642ca853f07e6175cad78fa28baf152c2cc85950a7e0fcc20780d51cd5133e2a585990b2a14fc1f985d7099e3e8c20486bb1fa5175e73586bb081a3f4a2a5c403080e0ffcad78e6301aa3e9a2a2c8ef1ab914fe3e787c30a7e152c1ff840708063e9c2a28e6e8a97197429f8fd3081a39ac2048fa30f9e1f0c2a2c4cf0d8114fe32e85cb0ba6175c42f85451f363eec2a585970b2a16642ab853f1b62387a2a5c6bb0b96175c2e9885f115e19742a2865f1e2a3cdc4c081030b86164c2ca939d1f460f2c6d6854b1b6d260629d859303b2165473580a104fa03e40c781b717722d9a2a2c6bb080e0354ad78e86896f1b1c3648fab2b9a3d421c0c5930b2a0e045d68b9d0a8a2ed21c0c5930b2a12dc1c08dca92f3164c3f2877111d125d62918afa8c7b19cc0a2863d115d25be3f892b892d7037c24f847292d32644694854b1aa123be4778b7e870b07dc0f9838492b317d46bb49558bde1c224a0c06b24a519a63d981b684e302543348270819b033401649198c9e499c03649178bd20904a85947503fd0006000800b020d241e09389f491e3095ca4048ed8f961f043ac46498c1e094432448e98c22475a425c60700b60a941dc884b2af1005e00b8ac091cf005c5d348cf802e2e62337c0170cdd10d600b8434885f005c21748bf802e233a023c017008d07b600b81ec828b005c0a248bd802e44e2056c017015922c600b8d3a8dff005c37f4775802e1dd2457c01721ed22b600b8bb68553005c15448a7802e2c6a169c01705a5228600b8ec69117005c9434881802e515a0b6c01702d921de00b945884d3005c1344111802e04423d9c0170f6502be00b80ae90bf005c9b44857802e4d4a428c017263920ee00b92e29073005c93b4835802e4b4240dc01725611dae00b876a900f005c936413b802e04ea098c01702611a0e00b86828e17005c385402d802e00b22eec0170bb920064008279117d2006872827d20411eeea4880968f73458411a91268f3b00dc3c2c6c9259d014e06e86c900a51e0e3e386c087c307941f0473b88162a9a39ac1e712d509fe202827e8e671794988471780764dca2a4c47b0a91)))) (q (q (ReplayFast.packedGroup 6 0x178c31c86a51d76029408186a50e52027402281ef04a6092c7a68f2b07c61e7cae288271e82107c79341ef8b32164c31280a483b322443fc810701b6076408181eb88da4c7a0ecc15103b2077412a8c1483bb041428a8ee283b3054408281d90e963b8a0ecc1070219054608381d9021a07644058151111e041c08287f7014a16542cc958b1d9e105c3968eb304a230320ecc107020a22443fc880b02a2036c2f380a5020611b4a82931f0e5e3aec447889b008202942ca85992b163cdc795841704a634f41038f0482a3036c2f388910ff2041408380a51d960434081846d0c721a94799410d84aa3002083c0db007202942cb85950b320f241e7810d2b06040c1a185151ede3f3c2f384a92526112c44c88951ea6205c493958f1f86037c3638b31020d041605280db0b2e16644a98845112e04141e483cf2b06040c086851525263f3a086c5990b2e560c05280db079216541fe958b1f7504162cc8595013a0114ac580db014a26547fd849509520ff4ace8fe2814b0eb40ec8105014a3a82082c10503b2054413b92db1da60d0c7bb823d1e79029604e8045014a12ac0ec8fe701be125406d8039020a054413b92db1da614547f986b10efe04320ecc831020902960828831014904161d685990b2e0414ac180db013a01143e185930f9a245408180390a2e0f2c06a958d1cce3eec0ec850726ae050c0af87592b8a3f0c24f80df2a82152a0ecc0db020a040c28b80d50b32165cac183cb1cce56347dd84050bc60eb448a8039013a011424a84bf095609747e78fc3111e226444a86c701be236440b89272a1608e44b5928d0d0e1bc20a8c3ad0b32165c082958301b60de404e80450b2616544188fbf1d42145401c8ff30bce12a405284ab1fce1b1c06f81510a1a1ca496786f11da624dc49d80410be6095446c889709aa50444b5847507363bd41d581eb12260fd41ef8fd282a320c41d68ea1013a011405284ab1fce037c28a8ff30d8e036c25485e700720de42ca8599028614044a88239020e3b4c40880410be6095446c84d52662192c23a8ef507e618040f591c31fa5029606d83ad1d420d0c28a8ff30952179c01c8f7703ba164c2cb87cd0a0e4d5c0a18729111a3f9cae68f5b05fa0294972825f05ca3bd2086c0db0bd6027402285930b2a22a45b2410581b60e2404e80450b26165c0868151020a1414286815b092a12fc25581430df9041604e80450b26165c282850d097e12ac0a1810503de01dc0ec41ef81b63de46808f8483b3036c08285930b2e1434282809d008a12fc255814300f6040c2f18ced12523ffa082c0d50b26165c286815b0a0a125404e8045097e12ac0a18105122a095403d410581b607bc08281d91d0608bc4ca41ef81b639cc72487c91c89076608289150d761932082c0db020a213c771410581b600d42f589b919da04147ca81810a7d05461f5810d82a2057c0a881430e52036c1c4809d008a0434280815b03b2119c0f7849f0dfa0354af341ef81b63ac4750849d08e507660a887cd0f8604340ad85010eb2050c39485990b2e560c06d837903ba165425b95cd091a122c17e80d900461b0c2e9825f07f618d475881d91d323a843b48e851d3a03540f782e500b639145d780350aa918d62cc85972b06036c1bc8039162e3f3c7f98f851ece3c047f180d503de0b9402d8e7f059a155603f93e6896f036c04e80450b2616547ff8ea50bce332401c84a90efe232c082410d82a2050c39480db013a0114ae2874b02060dc423685e302b6245401c884d19da0354ac68f791ce63f5c11d8405021905460a895be88e703543638e45006a4cfa0a8c3030e52036c04e80450b26165c2838757092a1304081891508da178c01c839911221fe431a85930b2e345468c815116010f367b995cf1cb50c9e03082511295036e19388ef013a01143e185930b2e1f3425e85050a0e036cb4443ad813a3d8c02243a7a9323e02183c18d05160c1a193c3a7064e166468885951a2e0f6c68743a7ab1a3e8a193c80b1f3e15544778fb7096e027402285930b2e1664497850d0a0e1ca424a84c109563a547d580df1286040c2f083cd0de23e9c49b80d511b2398c239832700620e9c1d689ff0fe9250e1a195be925f057cadf49298f861f34a6e810291df0274ac28044864f01fc03e8326919706042c0484f9a023b5a426c09d008a33b47f395c52b9a3fcc3838f5a9063164c2cc86bb08c91fee4e484568f9317ac67647698b2e1654aee44d7813a011476b84d71d051c1e2f391428dfb3a847f98fe71a0e3e9a356c6c905ca55d4934950a8d0f078c4be461f8b9a1c1a2ebd5cd1e0d15561bc837b1f3d154ea8b8804849f093cabb454b8bc649ea2a1c4bf0e11150625f857c8a7f027402285930b2a38da28ac09d0a2a011229ec4c127b1145625f812889ab018412893550a0201e2267c89b11b23a32225d293111e21a406e86c92aea179c9498239112a0c24a70441f85ca1de21b2d58f1f850d8601f811486bf00e408492fb07290d0e0af85930b2e1d5c28643279f46575c78642b78d8e1b2415b8ed6862b165c2ca8f572b1e3f5a15dd66327b6254a15bd5cd1d7909762f18039073508e694980392a81071611c82351d75070e4a985eb27b6598a0dccf571eb6105c7a941298e964d5a092c5e726e2598a052c6c30d8e1b2499c8f5c813b) (q (ReplayFast.packedGroup 6 0xf4657e83d088eb04dc07b411180de05b404e80bf01a204440db447382660272236c0c3013911ae235846d180e28442df446d88a2111c5088c1a88d73024619844514223072229c5f711cd112e35d85ed23810cbe197928a87f717acb31437b8d7a3362034c06900ca02720c5c1d725a648ec34a843883071784254818a82c70f2420580558bce00d4364837b01ba12a4949870707f6223c44a81e3267e060c43489272aea0b3c37981270ec61f543c3816312721bb402a8832883f1b1c4b543fb8952240c97d80b487d745b42ef864e87d300fc19643e387c60fa486284a321550fa624b849921610f8e50590c887bf1dc41ab87a6876b1fc49f9948101864d841da809d2bf60f362e085cb02a20f1e3c98680876b4c3c9f983ad866a02442de43ab8e36352a1aac17106aa06d21cac3f707ea199429a4393813a22c4196404581a2011404e437f890a0f0a1bec70106f21b3c36886b70d7e02821bccee90e010006000896e86e300044a04365800223a21afc0010cd1073e00081ce84030004100434380024c32196c0012b910c560008c8685cf000419642b780020f1a122c0010489097e0008b4284a30004467424f8002188a11cc00124e5081e00092b4840700047d941ef8002472a043c001010d07ae00092b883c3000492041df800248b20eec00126b107660009382838b000436c41b98002502a0d7c0012849068600087b282d300049c7415180024cda094c0010ea50436000883a820f000439c410580024a42081c00124e9036e0008806814b000493540a180021f4204ec00103c1016600092b92b79011600081a12b91003e5dc851280030004022800f075a3a0a007c001001e3f7c05040458b32000400780a12652036c052840b006a17ac1d68e9907920e5c44c88471e9254da007c0010b26165c0078495008a3b7c72240458002029406d85992b9e016499480451d3a3a641fe83c9082e027408194d6813b00040834045813a01142ca8593092a3b9202cc4950002027402285930b2a3b9448a400f801e573c02c83ad01b617ac00080a50b32245474e932907fa3a64b3183c9082e040e44888d10ff63a2a02cc00101b601642f185e702060414083d3871d05041604e8045035e4e1c04e804520163b8a02cd5cf0002029421e80db013a01140868103122a575428b81ef1d9e0e4c44788950fee226c493805906fa0dc420b8ee3020a041c378405981b6029421e810d0206145c00095d503de0e4c44787f72b9e3b3c3968058821b029406d8599265204341e48150821b166499495cf007a000405280db0f9e043412f832705c604a40f78ecb1d9e3a0c26b8393082e223c434889b0ef234f475e8eb501d2022445e4129864e09443e781df25ae0aca086c599265204a40868151a70e3b2a094d3871d650436ae78fdf014a036c0f78ecf07264a8c396400f800239140078e491fbe12e2083c72924b1003e00080a501b602742ca85990bd6562ca2e8e6b26520ff473396630792105c44888d10ff6394a000c10d00020f6400781288003036c007859900024ca408380a5021a3f8c7e783fd082e360a086c515000104162dd85b902a1003e05280db021a04141fe958d001e0c52086c0db0bce041c2c985970d8e33b41bf8b16820b036c2f38107007212a41cc889111a2223c44d87f70b3200049948105045e029421e8595038a003c7a9958b0bda0c540b481b90e5a043477381f50cbe183c2ee86c3162e1ca49a586a108ad003e06d85e7020e00e42548399112a249c44c8817111e21a4000861d020a164c2cb85950d921c1c06e8203175e240c1678b170de60d9ca9681e30faa003c94083e11c3107163fb859900024ca40828107014a165c2ca82c92b1e3f0cac583150e5a3bdc030824f1ef23d0411e8fdf1dad05a6052843d0b2e165418a8d3d0372105c1b2415187d200241da410d8bae3c6a000d58d000101664058eca8003029421e80db0072040c086859d1132203c082822f07120544000934325fa3a1c13b8a8a800300040818105038a38e4052843d01b600e4081810d0b3a22444688895124e223c44d87f70bc611b4082810706fa0dc423584171dc60ed415b80090016016402a8b170de60f9c1af862f05ce114a000c0a5087a036c01c8103021a167444887f91132205c447889b0fee11b408281070482539c11a837d08d6105c1da80090016016402a800107ce0d7c0f181690b1238ec6864151814a10f406d8039020604342ce8899101e041411781d902a23b3a0ecc0a501b60e240209343040e3cdc743873b1e29054608180a5087a036c01c810d0b3a22443fc846d020e0542086c0db0206178c2368105045e041c01c80a508160ff4086839911221fe4ac68e6b268607bc0a8d4e71e6d04a62ca85992b163f8a086c0a501b60ff4205810508d612a4acd823b2b9e0f344438fe2820b041c06d8039014a10f404e80450b2616540a881050206178c2ce8b1107320ff4acd8495095215f4ae7879f1fc504160a88105020e036c01c81d9072a4a4c24a810d02523b8a0a8c105020e22443fc815103ba1ca40f5810303b307bc12a81d883df029406d83fd0b2a1664ac58ece83d707ac06d41dd83b2164c2cb80770a19076605285930b3232ea0a8c10702a2076408681dc83b307640a888910ff2223c4348105020e029406d810308da) (ReplayFast.packedGroup 6 0x1ad435e846308c223c40388335261e09dcabf825900da067c110850d04fa04fc39282072a7a071404e80a110be508445692f6833f08b40cf85de876f12dc20583fd20850cde03a80710552025c41a4335866e502491894090186022432f827700ee01d419a433784ee01dca40865f049a4d842bb80d70cbe09dc2bb8ec1066e0eb435e86b5076d1cde04d8b03281e34a215dd0f50576461a31ac7232469000600081e109a114b604895f085af4be4a1084ee850f13ac05041298bba0b5c43b408d8a5a02343ab812882eb17b44264129850e04a4326808c825314b413b808d0c6a17b435c86b30e6e1d040ba81288e6f023435c82870c6a175e13b83dc8b2b04fc4a4963b013914b6046828700f50f762f693310c96165434043c78fba1f5471842bf81a202943854287811a095c14342b98b86040a143c9b52902175a13cc3150cf905d618a83c6826304c40ba40e181a200f40b680a70f65023639b875d050e035413c804d01a209dc39b808d057e3b0c0708439281256a497e8cd305720f7215fc737050e035413b8ec301c2136215cc46b057e0ae42968ce28e6f09dc31a8287007a09e456495f902d10a1e39b827904ee4bf4026808d0c6a055c3bd828707a6334a3bdd407075a02fc04e473784f209dc97e808d0c6a50445488279011a0134143873684fb096494b94ee84f309dca2780e104fa09e406a84d889d3029c30480ac84f309dca2780e100ea01dc13e863504f21f8c3d087a50f264a94274871d80ee1b042318075254a034c41d44e984ee03843f186c108c6034c31a87930f4a1e8405083b703461f4213cc277289e038403b827d011a18d413c8337280e0eb405f8ec10fe20eda087cec1021e0ede3e7809c84f309dca2780e104fa18d413c83630fe20dee03a80770d82034c23084630a1a18243bd88ad012e0274ac584e9256d09e6446871d04ee513c070807500e201dc13e86a1045e18d4395810f0d82118c952850d0a1e1e0c2698641092a178c13c82870c06540448e89230fee225c1db410f8e561efc3f786bd06f6035c2878609255a21dcabd962b021d223613e82532901221e1fe9066850f56bc143427da89e09f2426c3150cf51c6e9b587590e3608b23cdc50d2922336406b8f8910ee55ec4c284ee866f199c19b477b915a1a0c04e44838ef6585a13ec27d0c6a175c3cd8374850f1c743c183cb04f109f6426807100ee228c2eb95af0c6a1e8413b808d06ae209438e879b01c21e4c05092eb0f4a1e0c13e80d307d2586c1e587d104f22df4320427da92233642d7853f1f12145213cc27d04f20a1c81a430f89065a3c1879114909b09dc426884f86ea1f9c33f484dab52034406a807704ee038431a836b0cfe1e943d0879325d6350c41dc0a107d21f42384c5f5039e1c22408c0870165202e0f093fc8ed3006c3b44783901609e41439032866f0cdc137475383d64cb238ec75304f20a1c81c447f99fa343c688847f160119063e1819f078511f63de878288b311f4277437786ca0ddc05043ab8e9e50fa034c06904490bc62e08458856305440ef408d811a4c3c38e8277011a20443f386350f260ac4320883a85631f9c046863504ee1e4c3d083ab01c20ac405082f106e920ee15882b300ca20b2008c01b002120ce1b883c08b7b1f9c17540c78b0e160c255876c816f25dc016408d8e3a18d413b865f075a20443cd87930f4a1e841ab92eb264616f429b80130036008c063827b2aba576405b85f70142023441682f5259223243929319022a124c28448319982327a408c2770e3a0ed433f43878d260a8c1c387e90dfe0282063c2a3070e1a4c3388811018d20b60a8822a902302840a887230455202e6da90e084fb407413e90e2900f201c88684a72221201e25284a922451fee25283e2803b0f8c25493488023004400e47f58fea4d8238ec71d0ff64d82400c82d0e4217723fdc71d043a087c3face7b29011f46aa284d109c214323e7c4e90141093e2d484f1049d1f36b2593ca8dd712bc37547c9835e4cb223fc76303ce11fa3e1c36507851c8e391871f0bb91ece098809c866b0cd4286474980ea02ca39ec73d0e920282284c4d10a111c7610e863504ee513c070896d043e39ec38e8374899f133c44747718f261ce23b4c02302811d4e873827d2049093e04e850b049e05040d784d089d313a4286433585460e1c1398683066a0272208c41112211cee3c9879b01411ce63a1875501411c763cd867e8e0f1c2c43b80968dfb1c7485691dd07964752378c9851409054e0a9809c86831ef41a046ed8bf22eaa17ac617119907160e282f5062a177236cc5830b0e10bc5e7412d825a15fa368c09d0276077a0bac1750139007600e88bc8d9f1f143de87588d2b4bcc23246878d761922334c141013919963ca81e08c6b09dc1a64625849a4c22311c4e70781183e0ab809c8be7196c08145df82a208b22ebc2770cfd16fe074802c8b3b2b6c56b8add15c2074c57145998d0613ba2cbc093013916563c981d88b2743d4822828b22fd01eea1f807a8b1305fc04e45558bd2558a076c0ed0139152e0198a8a8a7f4f3c04c880121ea0a048af452d888a338228bc1c505b914566e084488a27016426bc52d1359135619e82728973328463c8c95189232b40258c6a8893346c68884491a3112de81f918708024612245d0d71339))) (q (ReplayFast.packedGroup 6 0x118c3f186c1248e007c0d9824484e708bc1398ac902d257fc9f942738cd202b49f9827304fa32fc23f427d845e05541da87e306ea4fcc13e83cd0c4909f69f982730d761c72139d3f302aa0d5c11780ad0cd20ed466c82730f9608a465f830125163082139c7e307ba1b020aac2730d6608bc00f9103015a09cc3e593f30f820dd40aa827d1d8221dc0218463197e005c104899d189909f6056827327e619a465f847f04f905560688ac902aa582c0d3833106c511fe349822f0452034c286813f15a62c1213ec2730d6609cc117869304524bf434880170cc509ce11782730cd211fa139cac509b21c8411794110cd2034c05686bd255a4c249878b9104e609f4286472189b24fcc38ec22f220619a456280ad0d7a14343928949014219c619982028cd34b24056466396c635b2175ccab15ca31946568c730ffe3112056c22f015a0baa28bd5af2aae31fa0e0c1c115d2488c65844e998921f6428b40ad8fd20dd43ab822f09d24fcc1da86630fd20dd4181846308c210f400b80ad04124f3439c80d5282256bc3c98a692aae29f4538840519062b7c644922318c1198e3f483cd044d02b63f4837509d208bc1da93f308c6118400b80ad0d6a1dc2056c22f220602b462c44b989e6188a056c303087a198c27980ad0971198e3a787430fd2207c9ec86b50142314c32bcde913a2167628f857c89d31fa4274875706e913a63f486c10d22005c62680170d8208242744517988a30fcb018ad689d356bc2454483a20606821b8c72b06e2492222bc1af09211036239809311010e1e286872512c505960b6860e815b16743ec8c6302c9005e13b80ad25fa005a1bdd1ed262e416a00bc01727e504c601e8ac9026200b2109c13b005a0274078830082ef00b4aab8176840f160c27e8584833f011c47040fd8eee13a480d402187fa41a200bc0fd0042005c056801e802f02b407e92c9002e19ac3c98671070e115c3f483750ee235ac35a86910d1e09dc1ab826f00420234350819f2b5e5044abd853f0916084a025c04b17d1005e13b923d255a433c07e92c90fd20dd40108457015a02343fa837b06c6005c23186b501aa034cad79411220655ec20683e91522555c28b84830b0637a4823820709e648e2103c051232a361200bc27701fa48f422b80170bee09dc95680fd25921fd401080ad28222a44103437b84ee4ab407e92c90fea48f486787e906ea008422b80ad248620941bd843d08c61ad406a80d32b5e5044881957b081a555c32b84f30c46068c0d596132471195e20b8277247a1fa49218303011a2be43a187390a0e0c543be8173013a048427189d1160e195c2c98d228caf34648f08da286f709dc95680fd25921fd43f49243104a48f422b80170bee081e22b84d904ee4ab405680fd25921fd498490cf00420234350819f2822081cabd853f0427231c1db821306f519063ec93aa881b17d40ce873c87ff10341ff840920a9188e0b48668888336246d684411b2d175e618854d16b10bae3f882ea86b32fac5f38bed17ea2f641ac8bf2842730041098cce8b2b1c8430d45778a6e14e4255932c89d31ddc77842f78d2608a207ec0fd01a209dcaff860f01fa067e13b95ff015a13a207ec457015a023413b80fd0d1a1a4c35a822919b2067c06b8cbf2b5e1dec529899d05ed067e07e86b50d2602b43488457011a09dc65f95af2822267433188c7033e14fa17bc53f076e30040a6c15f046503f607e845709b10096012814c81fb0f4c06986bd08c602b4a0885770b82170c2e280fd05ee4c3c28693090b290bde13b852d280e4ccc04e936105ee028207ec0ad28220c4c99d9361152203f22bbc0ad003e1af42318277033a02842bb955f0a1a1c9418980fd864203f22dece2d2029164e63f83cb208210148c845778cd61c8c2de44e982d22b2222bc4570d6617b413b819d04710dee897912d06f6449a23fc5ed0fd5115e35c80ad0bad105e046903f21de0a048ae4163929a058a1bdc41708ae235469e40838cae020c20b925b0e5905560b4809d02aa2b221b8c0631591084e1098d6480ab253402a43378bf64932025cbf117ca2f645fa804b17d90cd61b88623013909f609f8725013a0cf405040ad815a4fca110c0d12492235ca5584e92779081e04682772b5e4ab4abd899c838b02342c941b38cd6065c45f850a833b1e4c32d8680815b513c056414daaae411c52440ada8c202b2087c00f033902b613b8335021e23c4a4080d52b5211f4068807500e20234afc831109b21964348848b029a182434085c5038a029c0d980ad105214320e2ccc113b9053634894e50d1e09dcafc809d2b5202343d087a525d6224c0bd8cc1145a28746c281c50281043ea308277253e0cd404688f1021e14fc0a687ef1d824e6c5be86c12bc219642458a53033f0edc687414d866a043c29f88f100ea023406b84d90e561f2c34786590f3656bc529848b076e2922087c8f104ee1af435a810f0bb6182498187a50f26081a087c463066a118435e86b52b5e034c0cf850f0a1a09dc0388641060610f44788075261e0d1c110837b10160d8c1548337021e02741ec958b024225d429180f90e6e026c13e814d281e20644618d3727ea330a13ecaeb04fa2c340468557232a11fa13ec08d167e217458c42218f261e843d28207a5d61c720e2c7a510be11ec268419f81a6) (q (ReplayFast.packedGroup 6 0x2fc05684630ce61fbc16481f7028a0b54385400180221fbc123801108c604145628ec100ba3a44056868d14a6336434890d72b5e19cc4f487ef002e1a8400f8079028a00bc020948100020c0436a819b1a1e26740128bea833703f416b8be9133a2f3416385e91aa9041600881050eae4c62082c8f1015a041413e80ad0ce6192c0089231064e118c66c9453033504160568011188e02b4339864b0c16004423186b30fde48c41938cd9020a014417f815f220619c4979423181362c0c6978d211a4a21c4687405180a24c62109d60b042500461b880ad04fa0042103c6b70d7e26b2101d5212ade1de209dc2fd191604ea008c011015a19cc336819b04060e3c0af8634802300440f88041040608c40cd80ad282201e4a7a813b2c16514c38f88ae825300b443b87ba8023080c0cd80ad0cda08c400f86730e46582c17b86bd0d6a028433a846100221434103813f129222bc114864f02520cf419c82a085ef08c41a28203033633644f4830105ee1362087c223053a043c565800f0c66484420191ee853b088c907906f080a47b2111c3ff06650046349801126c2066c11188c1015a0dec230829c86f71a4c26c834587a6080c0cd8345064e104a1a2c37b0d7e02b4a28823106f602b40cd941122064ebc2309329068a066c5b7822886f708c466c820303360dec193945326b50dee11880ad0ce64d549b04371a592066a1adc49b0ff647da1a2cb6902fd080e056827d0e560f4c1014331a92206d4a08848285db08fc8e44203a902066c964820285af35b400383b684074fcc056819b05da0d4c3f882310336440c16f820321ae0b4e569850c859333644f48b76853b081c457423183360c44a4042078a1a1524287420599161dd20cdc051290105de0cf809c801f003c2eb4163a822440c03c850d02d245bca10817e825314340d987c505ad01a68e48a1522f501460568f11000100961878d6d047e08c453e83c9228d001e6b68a7107fa29f2000c0ad04fa4fcc000939b08c6057c76080c1017e52445be87ef246202b433686732abe5784003807504ae2b1423e868f02520cc418e80bd091627dc01282c90136347c5808ce919fa0d6c5b940258ce618f416981770b09001e000939b08c657840568b7d1d8202fcaab829b26020d1c0af80c1292248c418180170d420c84034829d0eae13f427b8207158a11f403c932b2b0614e40178467091e00942458bcd061e17a4102884110c60b1c1618d6d047e29a41188a7d06d2001c846913502c6451a012cb0119d22dcc68a8d13140e078c38984da8003057c9f9819b049a4d8403a807104ae0144056866d0ce656bc198831d06a60094395850f0a1a034c35a832d142600020cdd3f303360d14056419b86e20c84028833128d2440c056835305b20f34279958306c2007ca0887430e9e1d5c3f486732b5e0a6caab819b09a20dec06986b50a26188a1bdc75700a20ed468c419b8fd20b4c0cd837a879b440c1b095af0b0e34645868b7f1a5259ac69f43b597ea34dc694843f1ad90dee36c82c513590d66456818480a302b4788805127e50b16293858280a302b414f805104ae014403b82c50b361434287824d26c201d40388303015a19b433995af06ba0d4c3958025087a034c35a832d000225c44f79429024e478455640018fe206cc1ac858300021df21acc7c5008e10bc19a861a804b1cac3f895af00ea01c403b89e908fa336426c87c30d1e02f4b15879b091600921a2c295261d0b1618e8051815a3c440284185812209d200ed349003a4d7c1f1405182be0c8400f805082972bbc2c14121835e0ada028c7570fd202b41b9834706620614881836106a6504406980d508c210f42cd83030cda1ad433995572b5e557c37f930f014251a43ad874f058a04840a5800f085e186cac1804d09e6195c028414b9a5e190435181e7156904863ad9047009a066c217800f02fe027409083450296079c0f28abc82971684484881d02962c4a1a2c7d9275218fa162c5830b0e149c25c4185803e061213ec29f27e506163ab9411066206143f4859b015a4e5c23e86c1104256bc339868f10ae231c1b983532b6a0d1c14f949104fa251c36c800f058909f62cd86d90a0e14dc13e82c5868a2754162833303ce348432084450ec21102199c33306f50d166b6835886674c5c4434331853a02b213ec53b159e003a056c0ad290108a6069809c815b02b412682288367200405040ad836602b400b85f0836706cc12b822884e70d2c1f041b383660c44114c0ad002e2f0a0d9c017036610f4231827304432b645dd8c58836708a40d982212b52005c26c82090916005c626422180ea01c446b93bd22524ab41104229836609cc03a825301ae1cac05f8cd9015a005c35095af2aae09f41048cbf091631b407e8c7f096e0edc8a285e5045218e213ec9e9158a1b043f18609255a21dcabd86f084e7513c0d94229a7d61bda0d9c303015a005c55f8bc5024e06cc21e846317922f440f391e1285a2f5c40e92eb12122d342ac85a083670c843f48017015a06cc3608bc706e256a4104848a836711f400b80ad29221cac0b483210fd21b045e380790f860824021899c825304a40fb8344832f0ccc16d40ad815a52020aac09307e902b60af81550fc619a4056822f04e6118c9188789032e06cc1148cbf0a161b844a441b3a736) (ReplayFast.packedGroup 6 0x13741da80110412108c06382350b262652104c47d0e72118c3984125a592005a02ad58722061ca400780d300020dcc9648623068e091c26e83b500aa2fac6958631024903c600b84f30002018c1e285c10b9612da00bc017103e005c00780010a1e117c2d480f10a921c12078cde90c9a348c1978516802f0824a3d8209002e12fc19080010c9a0cbc8c69049235e45f42078370802f082425784bf002e51ac24a800f000219341c790470792463482490fb213a467c8d791ab0bd60e6c06f84ce81db03c40764209ab5e0824190828b00824bf41bdd31906da0dd459b83530f7e058a145c00f00021934104832f2092463400b8495087a0a2c63f85170e62103c22f94210a1a134c190832f231a43ec8d9909d22fa46acb1286c7083e1aac46f8b0c8413561c104432f81360cbc5f4862f1a35082600780010c9a10f4145838f208e0dec63f85a901361cbc1978208871f16cc398847f2aad0cbe319893284132fa468d8b011a3218bc1049608851712541e4904921f60e3c13b828b05024a848b084d1065e120a1e4c3c9163a304c3168c148907343c5f58b1d1a150bae1a98588846b16f41758c7f018e101411a446ba5922da2221c49f03850f863f08758879b197452980d6878f1e84997405186c201441b64331a15e120c1e3400f96d6003c06b814b817e555a087d24b1a8501767888105097101460d1835e805f14742464017879a00e401a900c801f000405d8017009a007ca0891032922336497683f50086003c98c943f06ea26d43df87bd2c5614dc1af810f004b16145f5400f804a007c88183f50082010c017949102d24bb4a0880010176005c04683e1016e03f423585e5047e017491b884110c60b04152800f25e62a448b49037080a4592007c01f22060fd402183e1004a0004a48816908d6017405d8017016e010407e823f011a00bc2f292371082218c16082a5108a225ca0881a125da01345f48c2300a20d7cb3e8a910cbe09d4974800e80a34bb4a48805125d20cc41b987bd029501460468a91260201448b3838b16150f86012801f22060fd4020949102d2000405d858117d5009600f910307ea010c00080bb002e01345578cd9004a4c64a1f83750f7e58ac11183e0804b007c88183f50082010ca488169000202ec00b804d155e009423580070885009600080bb002e0134557802518022c8c6094025803e440c1fa80410086000405d8017292205a40268aaf07c2350c979846b2602009426d458599720af4695458188d635b2221cbf708862fb2235d2ed05ea3a4498484b917f10e9e3a7830b96922ff2183cbfb04e62d4215dd213080a41ca0f4d057080e478a05dc64d0eae01ea00bc00103d20c0c98c801f2206524466c943f07ea3e2428780430082125400b80bb234e461c87a85e304820aea05dc017061602ea0f4c01f2822440ca488cd925da0fd40d08f8902d200bc0218041002e16048d39045230e46648bd909721ea178c03f830722fe0dac1d381e90f8611ac4ce8d6d18010e9e822807f21ea14fc1d34581803e440c1fa8043002e3364a488f89000215621f0cdc107c115666878ca71a5515263d092e88a4f1e845fe451b848608f488e4513820a0912274d061080a47fa05bd1ef016e484226dc08d14fa29c453483af00fe289458844d9ab0652ac34c848489ab234c5fe42ada30e43d48d491bd212d077603082ad03ba20b211ac235225d05660468158821b043439d82e0899703ac1b044b98e764ba225bc9890cf10bb617690fe88a700ec229448f8cce1352241d0af218e1294914447f88be2da223ed04708765542063d01521de101487940b7880a41c2007c0c70f5a003a04bc0470a6e025c05b405d80ba40ac202914888d70bd415680a088c713f44ba941688c310f42354453806600dc807444780c6228a222c1710309110624a8de913a216a42838417882e160221fd097094e46a220bc4e30a4208a2209c06322c50ffe3e0846508760ff699e8643298d0fd643b80d683830f7404681c11ad10f864ec8d8a825303dc09443df8b8a19ea1dbd25d29050bae1db918c824b43ec8c691b322f21b2409241c185d613a40e082bd18cd0f760468c412ae62f1a1e9c8a708710f3681f803121290a2e82490fb051646021e4cc011b1e18bc6c643c7a3fa129c8fc42798bea1e5413c43b7a25608d487743b580c251a406189648107465c8998083234d0eb62e9851a871f463477690fa81074584041919e86f7463c8d0840520950dc61858b02868b02b462e8116815b02b41a2910d080e406a1a2c403080a408a056d01f220e103c88c4011882e004202ac0ad202a3ae48778eb721d243c483d805521f902b60569183231a44ac81f8603046a262a056c0ad19cd0cf62cd8a228673230422941ed85c207b2111c43d0445060e01c81828667111c3574269918209a2180c8c110a10b0604682c0858f023416342c3811a0b0a0cbc6dd032d0bde3ed83c683cb079496342d785221bb216ac7e707bd0b2601d944084fb023438b4247852a0eb2104c7db2875066e25794a2828b41ec8488281201904160468208815b105c7fd8e2d05021ee202ed13d227610048144051a2ca478c85491f1099644f200bc3b7096e46642029044801f003c14e4011a31e45d4877879d212900060568f11002202b46238011020a000402880111d82))))) (q (q (q (ReplayFast.packedGroup 6 0x3c06a8007002e2d046a14017801e2b2402f806312c62ecc0078ac900be018c00e4007801e2b240b4805f00c6034406a91032822001c6a1931925e606a40d08007001e00f406a8d4315921d940b44007801e00f400b837b002e003c0588083011a00043268ac902d2017c03180d5007a14342878b1f2c56058c277832306a605f42578551000e1bf45e68dc11846014449f9343061d01464228843112e22241a7878123da48840c19202800f003c7889343001e02c4564806301aa000401e94f5024605f408e855102aa001c6018c072182302c5a98bdd180a0f6c1e8401781060234000864d001e2b2403180d5007a53d48819411020a284445e801707ba143405d8abb22e2014486e40bb801e2b2404181690176003ca068ac881770c0c00780d500022b240319103282200f408288bd0a1e1434508808d00be0344a7a81a7035206e4975837316c61efc0e0960b1ed602ea041c001001e2b240b4805f00c6034406a803d29ea5044041837b02e1020e0078ac902d2017c03180d101aa440ca08818b0162020c6a192f303430c8417585690a4254f42854083801e062c0588ac900c6000406a816900be00f4a7a81a105320a3c1b987bf0f8258ac0b18a110346020a0d0c00f0002035456480630c9a062c287850d04ee068419041a382fa05520d0c99d000211ac7b585510a2a0ab20c5c00f1592018c00080d502d2017c068803d29ea50440b8c765016606e40c59443010504fe32e8eee810719344ce817b0792020a091c2652711048617081ad113d046e0d3809c81f703b49d340c78b824df205dc2df25162b4c28440ad811a2f0a028d5eb060a31a200fcb6d057a2e7a00bc08d15622b9a008c0010cfd003e00b803f00220134007801f2822440ca7a80d300a206841b081a302e24bcc1b987bf0fda0c8410982d31c810156052811a802f56bc00b401d870e0c8200bc0010176005a00cc01d07c6129c1ad4017801e005c02a80110b5a006498c92f30e9e142c19087050e4a3c443c781228033561c00b800f0b52440ca08845f00aa034c008800126324bcc18180c7064213dc311801917d22fb45f28bf117ee4ed45614019809a03ec09081b7003202b469141219a1e555c63e40fba8d20ed414a8230818f005c9798347001e16a42d6805501a60044026843d00024b2428587252a7a04fc11480f10d0a041443a91c71e220cbc198809b1a8a348c6818d4116f21f542b189c70d5102b659d8c7c803332f415e8d40802f000405d80550a1e0eacac3800f00aa143c3f6943f06064b240088001015a51a407d8f1128a2141c026843d018e005c00c8be517ea2fec9118ac2803306dc20b801881f702346258ad9024e03ea056c00f00aa143c3f68373287e0c0c96494112a8a004421e80010242096c0ee8f1128a20ec40638303009a10f400b80ad0b0e06da056cbe517ea2b0c09380ac83bb041412f41b7866208fc403907f079641f207dc08d07ba316456c965718b502b611080fb23c22e1202ac0ad09fa02b402a943e82d705cc0db4055802202b43a787430eaa003ca08910309e6034c964862306e601746ec804d000211940ee958708ca357c3ab875502d651441a982eb046a0a2c02a8c7d05872f9c1838bf48517047463e8be8846b1d3c21189750e7105ae08296130e7205ac21d41dd83ba51a2118c1050e72123c15941dd944e106c0ee897511ed08865898ab312fe2bfa056c0ad263202b400780010c9a0044026843d0a1a0db4118822106f60104145946910c208d2145c36d04420a543e64235846a026a110c00f0022023421e822084634a5c09f953d0dbe0a2a0dbc571036d02b6ac380ac823b363460082bd199d02b6007811d0a1a4bcc1a3845f06420c0c000864d0022023404d832f06be3c44118830b011a0c0c22f835f10ea16a41b88f110b5a440ca08849509a20e3c181808d2aae2fe41a28117015a0ebca9b88431082249c43182c318fa2fec5f88ac317ee2fb43eb88e485870c0c21e806105de0bd4984822909ae0a8c34282c32b2e1f6c1eb870f0e1a1a9c3798b7b1a0a24ac2b189390d510e3e24985d30b8a12da1afcc4d15b2316c62a8d4f18a104761908011009a13c4392813f2a7a04742358467001e08a4881941101a60044026843d0002026c197835f06e20bac0bf82a106e60ec419d83fe86e30d740de435f860602340828c59189a2f0c56c8c5b18ae1cd40f38c3d2bda4f2c3d8825f0df606f45af428bac7608a2123cbc718ee18bc63a423597ea2b0ca148be4841317d418a878b0cf504962f293ed246d048e08280a080f3023411f8b3480235044008405186c20db40d880508023004401f910302360d8403c801f0a7a12c41af81a325e60dcc3df87ed22a1031e0638b06802f344c68c8d1b1602048c5b94011ab5e005c1d5801082430ed49c440c79a7e33bcb298d408023005ca1f8125001e004400b800106061d543ab8373018e37a43d292a106ba1102063c00f0002031c5838cef1a26350422f81272cae34fa078c4d70241031e23295512aae13dc823927d2b0636146078dcd0c62465a008c0110756005a02acbeb1a5234ac581873519710046007801701a60004008844b196613f4232843b0e6225d411c4011802e50fc078800f002e13f400084652b0e440c27984950e52034c3aa8055024a37641b98f89048e) (q (ReplayFast.packedGroup 6 0x1dc039806f02ee057c00084f50a02055c30783010c9a11b41148f89017e26d41ba87bf0f7a1f040e5822525fa501c11984610a7e060c0ea41cb817e0e440e588772aaa0a341b1417789fe05da0eacbc117962f1caf78bee8307562412388c5030505de039806f03ae07540af8001292226d41ba87c108ca0ba45fc8177115610ea104c7c50f7a0822176c1f3046626c2048c47301da02420b4c5150a7d0246048816885d70d1c5fa8beb196a2d42173c1f72b1e12044af888085bf15c40de402ba34e00ac8c942dd8afa552caa484df0aed06ae28f81aa816f27442898018803b007405b42418482146c1764241a34e43d4120917a85b71f2c15942d98e9a191a162c7630ec235ea118d2cb05b5007600e823085831e7c26a411f8ece2ae408f873082a31be43c5879502a1051604681448557000425b41a58d320692154c4cd105d053e058814e8517057c223424f83ee16fa11ac0011541088e00089d2844313f4127421f80ea1c1a0ffc1f30da107ee2f7837c83bb249c0aa418b965609c20c4c96103161cc209ac38322fd02ae0558134825312d411a4115843e088a032d24508360192087c43f2349032e8d48781234902f640f805980b2025e12b830480b30c1478883a7049a094c11782a904ee0c0c110833b00b20c74065899d061e02f45088097021e0a7c14a8453246e210404d886305820b1c3168ca7294d043e187899d04424bcc04d851503fe20f4420884910c60b04163862d0d122e1c90288052299025e02c82a9063a0cec065899d017a2844188807700ea094c7888303012e58fc14f835d1a86524466c80d7022a046426586f1017e1f1429a95571b820b72065c311063a01c403b807500b20cec1548f110606032c0c4829f052a0dac1a9835d16d6077406b80bf16d63364a4882eb03f6350c08784ab05d204a20fdcd1905160c2a0c4c07725e60dcc3e987c114220c2a065c311063a01dc02c833b04a63c4418180f9012e0a7c1b5835d16d60464028844905bd025e03a82e106420b9c1fa802301d20cba02cc33b04a60aa406a80d3062201641ae9451238e0d04150405984a60cec06a80d306220b64162831d00e201dc03a843d05523c4413b8303065a0d1414a836b00b2026c04b822909c6032c15584d10661032e09c80d500ea16a4aa882e90b061a0c1f88706812f0cb404d843d012e0aac19884f109a20bdc3e881af284211ec8138343062a1df44d68685017a411c8ca80cb0a8a06240fd833c86630cc46a0868919790b661a982a105b20b9c135832e85cf0b84150865f06b10b16069807500ee3c44154825306760c441a2835d065a0d4c1a3831d00e210f4181805905ce13c41754097827e16a41748583058a025a02cc0d301aa14342858b7d0b521344174897300b10d1606980d525e60a841b9834187fe0b6615082e101da1c2c13582d88677093419d829527110cc65838cef1cae3502155c3310c5a358467b8b0f05562e0219dc24d06760a5c9c4433ba5da09346af8694844308841d791110bc2443a02cc4f10b5a016412740f189c61384078432f86e60d04a7940cd819a10e2154cf11055219645fe82a91e22057c00382e9063a104c86b892502be1844a5690a10f8e1f04197833b053e0dca19dcb7d29222574287432f82be001c5b5832181520afa154cf110642057c003831d1e220aa41978bf92af50cbe6238b7c85533c440af833b09ce137c154850e85bf0b7c68c430b9a3233a428a960316010aa6003807500c62fe417483c3018a0aa419784850b86067c1858b6a855301d411483930552011c439434395662dfcb018b7086772fe4a55432f97f252741bf432180c62fe41d684d5078a13cc9fe430b81521a0c7c4430785c206ca182c15f000d0c067c4883285ff17b412484b685eb1f942d7406780ce52e2065d07b1dda4252033ca2700ce01b42e080ca85df1e2c3ca81ee85d7026c32a8ce885cf347c68c8b73104633f216fc28b1602241c67442dd81f2130400b8ceb1a522c0c1c0838c85b749bc15042d38b52006211ac1eb046906ee0dc8274830b06ec9928184857b0eb45fc85f503921eac21d4067944e01b41808067055d0ab615693c123490ab66b3903f081241120dac1d70369019632782251ad6019421d4059808e016214ec68912350a2e17b87d90fbe38d2066c0c901990a1e21c80c90e61009e3e0802684cb34c4ac541a5877616520a8c1510cdd02760d2809c84bf182c1224235a682147c1438212846347a4200905c84470b8433b876b0f4d08861d785e90bca47f2109c1eb266907063df81c0841747e483a8405243105ce0b9853283d334bc5ba834b19fd077616d8af1068507063e287cb036505de32e842502ed06deaab8016802b005401194c3041506b621785388357138405041a9877e0f042e59538834713dc1e041a189c20b9a0c5c08f0139060e3188cae82f301b40bc417f81da0b72078c0f1013905f60ec85dc82f345c41df92dd0c2a0bfa0b8c72305f505a619d817e82c7029456641558dea16d4377412383c2255208ec5fb099102ee07682de810712fc2c3405f8ba60f7a028c4c10b5d005e111829d002e07a2022c04702a900860bc802c803b102c0104017881e418a007c1ab0139001e0078ac900be00f40228007002e003c14f88f2802f003c5648169000e1fb4aff8372800f) (ReplayFast.packedGroup 6 0x12541698019212603541228295237d040ead790b1034e432c10c83cb216a02ec85f8001015a01641758103213d086605d90bf034e432c00095af015a42c41759087007617ac84f808d05da48dc41f87f9108a225c41e87f7123e0b2410c90b50c0608e426983b3082a059406a90c9081e404211cd4830e52125402c93190a090866ad790b105d6421c84f808d05da247c05d90bf034e000405680590207013412c88f92176101406a90108177069c86580012b5e42c484f82ef0d4a346a056c1a7015902de3b58102815b02b4852909f05da0bac843808d2b5e42c40008239217e02dc48f867f01aa0bcc80840b7815a0bac05d82592b5e42c400090cb213e041404683cb216a4bc410a84e50cfe0f8412280b709a2045a05dd0cb05da427c04695af21620134b458bc6815b0bb484f80ad213e0414ad790b105d6421c2f5803b011a00041179237107a21143fb8849101a069c12690cb0472423c4b690bf01aa404405d840505e242ec13890b50796016c10c4271884255ea05dc2eb210e427c04680bb0a9609c2179c3032b5e42c4207836f21910b4669e9283017508663038b4704320b42138d09304e242ea176c1a721960bac176908684730bcc17781a7219608e484f42f387120bcc205901105f30a7c17bc05906d90bce13b82ef05d6421c0d390cb05da247a177c3cf034e432a176c23f213d0bae94f82e7ab0e094c14642db849605aa168c41524de424a15bc65d0a3a51cc330802309220adc2e287990d7a5272006c6212a8e10ec3e2800c826704cc0d9425f8bda1a7c322825f17f10b0e37f850c82bb1b04348848a81f7131c0ae80fb02310ae6260876685631efc3e287cb0449095e12b800682c703440b1417d8bea05f417741758bda47140ba864482271564089428187aa43b20bac7510e7e05d205dc0330502532a010c1f301da0ac401080ba856307cc07682f30b2e00b2147c6c726c90a1e143958a851b0a6c1b64279849a001a0b7c16f05f509b601f815b0f5108ee978929700cd00463d28010847302343528c7484670934182422b836601a2112c0a10402216440d421b898e4f62105c259000d009e3e58279004d05e60bc953c840b08bc003417d8fc617bc3c5866b0d6619940be41fd8d3a499c99e82b28057090401541fb8d76430a0edc00108c9074e32e841c828f079c2d1814683970054a278006836b1c642cc41a7802a001ca27800105fd027e01981fd013d069600a8749000d065e2f7837882db01d443b8e090e1505ae00a8006818f031c38a4169806648da0b2c0012aa105863a581fa80d7139c03541578cea01620a0c41b0876075c0ed8573056104ce0d2842e8263172c15c4117993218b464d411399d6348469281d3197104463db95ec81ef56bc02c40e18bee0162035c06b028101de000851480e7138c3e440658c0a086a00ac06501c201940008077022e0cfc0b6801500e619340af815702b6183c27d873f022211b47c481b5064e02fc43b8205022608e436d819701ed045e032811701c3034407082e1034e183a08bc15b00ee045c97e80650262057c66c80d7018a030c05f801500020d54761931904da14140b4816b04662f0a098c06501a6057c03b811725fa0bb40b2411780ca057c59b40fb8e9e590205ec5c307a501a61b283c480cb3b0c05e931900d2055c0b08077017a0194000864d01f60054282816b04660a641b64069817a4c6407d8157000201dc3268065017a0054282816b16d6145403440fb817a4c6403b80bd02c23c441b68353058501a603491b7234e08ec89840659d860192048c2e51279019605e931900c901be1058629022d01960698065026602f403b80150a0a03ec94b81f3114204c404883ea80cb02f498c80d302ae01bc00080770c9a02f40b0846500ca0894788836d06a60b0cac3823280cb23045138d5f11424cf403240bd82c2005400080bc82d701dc03981f302d6030c43b83bd28d232940e5416b80ee07cc03788a1051a08ac92285cd0c2e05ac277428d80ee07cc00a9297026203b4206891882d70054450845682c3057c12341318dc24a5a08dc7970f1a26b2089c9671ae903ee8b883190a0901ee2e0861e80971dbcb3b4029995218b46554015802a00a4037811300e602c41ae81ec805300a400a804b05c20382025c1570052034408d80148053005400080292922012c4ab402981a601bc00a811300e607b40b584f52b5e00040ab807b0052176c249800f09a21e841ce407b81a6059400a404b8af619fa00ac001009601ec099808700de01cc03b80d10a02193407d81f1005a04c4076801502be0bf416d81ca802b0a3c00a40fb80960344039806f00f604cc043815f01f607cc01680ed119103ee03b82e3028603ec1198385110101ee03d836d02c208a6ad781d5800201620b0c34d00f7057c025809909ea01bc039807701a2035403d931906ea1f04114829905260ed4119860f000205840ea846105d508a602580730451091e000884e8453055c40841d5a95613642e585d1033d060e06a94ab09b2174421a417786663482025c51909fe057c0c18177018a034c06180bf03b60a6c03b807300de56bc00084f50a024cac326804b0866072c0fb82e710ee0b4498184d10f4a0b0c28a824083970be417e86172611012e000864d052a0a6c1da8233009505de0bb860e8307))) (q (ReplayFast.packedGroup 6 0x394400d8f0300fa09dc15080891e6a1b9445d880f07423cb401a8405014502262fc80888053044401440898cba0aaa014c0010b1619fc04494e5296e4afc055808d020a03549b185d5142231cc014862b00b9022606a95a90aea176400a805b0112128c24e84a90b9e15bc66586528113006c2d286e5117223fc3fe89271176211c02d80010cfe1dfc00a93c50ade049c2e7808919960fe4329803902aa24c4394859f04be4d0c12985d50e5e169a093c58d0b16100c2b24117894612a475340ad87964e4a055c0d50c25024e25582b680b7016c06a856c80b739f402d8fe12b5e3ed4202811680b7016c2b6808f8b66108404780930669016e7e6805b1dc217e4ada8f8301563f8416d8f4b0b22163c77f823710963c94148818a81573d2cad78fb5003e1014a498e7c80b73f342b695af1f6a16442c780ab201217b435d86491dfe016c30383b9114a211c13e8f4a81573f342b695af1f6a0f2c9c987f7111e535c16480ab1fc2049c05640ab8ada56bc7da80ab200a103c056c0d51cf902ae2b695af1f6a12542c6858f0b1604fc0b285a9056e108c2128da71b5a29647fe860f0156127c28780ad007e06d2093c5eb04fd045e00f8f4a822754f40a04111800256a417c40f78e5e53443994055802a00fc02a40959e22000400d8b91012a1f32061c7a105c205f204dc74b095e065a04cc11718dd009618d8b0325d6030c0128d2b25d62dd4181831b063a026c09387e706e60d5c1a392eb189e33fc0b380f7023207d40ca809904a6006c0a240f7803e13c45908d0f1a4a117c0bb4025863a026c07b80251a5503de0f381e317390096181801f1a52009468740c3862233aa012ca290c5a1144088401f834a007c012816a803f007c788816b043a0ec400a944f160633ac04d8d2f19fe1d8c0008d2b0fae03dc3888367003e030c51393cb055e348434282110b220d2207bc01f076233fc7888d2f16ea059c0b5821d002a513c58181e303d233ac04d83090ec6049c12d832b2512220a029cec3000d007e000808d189e05ac00f8025816207b200fcb75004a0054581944f013634ac0d28f11003e014c98c88751a1e0c0c1888d2f0c5a1f6c08982c5197233ac69386890b1a03da089c4f10ad2350c22f811280a734a47888d2f197227ec0298ceb06220db41a9827319fd014e0f28909128a1a2448689050ab6162c3ed8309025e1c4409384112cba519c92a8179028e1814313875f00a5007e0468c4f003e3c440e0401f803e05ac0468159034a07b61ae8b3704a6009a00fc08d03da007c0ac80b1189d0566a27801516be2ad45cb8ba11e222e8c37481190e0a366c056401f82b202c400f8b5483db07b40e0c181002a07d400a8119038202b43b9944f004907063828809289e50fc96482d9044e07045f541f5960603fc69141ed811a3c4462741a9884206a20efc4df089d05361178007029a08bcac341c1838206ec1b641c1845e4f341178c19000d06ee117830483731b4c37541a5811a313a0d0c00105ed061636384a101be54fa0bcc369053905b68d3917b29b646a20a8d1a70c06464a096c4a90d59046e369946c801f12fc00794ab0b9a5472007c1650852109c05d85a9097e137c27384e50776046c09681512b6e003c10082e10f1a15f42fa81ac82a312fc2d48165084e139408d84291055046e08d954a829f16a425f80150a0d04f6117816a822b137ca7f40f786ce54aa017c4df005d03a61fc8f9701763e32017c4ab005e008c36b40e18952179c06e86c92a5d03260f9815081830c5c00340ab819247d2044c29f0021006e000801a80e706843a9405f85d20af2013c0010542006e02f801b052a03dc97a401b8cfe0054003807300be02ac17880c304f60ce432f801b048a03046af802702ca035c044914e804f25b408280c3002a01c415a87e5004e16bc449852d01aa411c10e82211a45030600a80c08157017c3f28073048a00541488295052e4bb407b85a9034e001c08a820a80bf02ac00a805f018309e44da405f80be01cc6af81da80bf01cc122801b0156017c060808903490306976807280bf030c00a865f03ea19dc14b8267292205ac0d3870b04d2017c11483e10a1e14346a381fd090d02ae33f82950cbe02aa052d0f50386461a039c073014a19fa055d0b305ed0296052829506d90296039865f012b038433c40739e22091434b82d51049017e0e082c280374bac9f1801b0cfe030c00a81f5052e099c003870b014a509a00dc01b0cbe1114a0493e30751006e06081a728120b5c12280150cbe07d41cf801b27c606142d585a90cf22fe433f80e10472001c0558b7d292201840ef816d01d61c6c0bc850a803703041cf81a72812091400a865f0a1e141c00d827101d2008c05f809500be09bc14a8059030a035c36788ed075a076c16e843a80bf025413581b90eda017c03940e983ea0304458816b2812197c548870b04ea07b4074844c8183197c009803f280e053c13a401b8036030409e81ba84e34f8ca04865f0afa0612122c5f50cbe0aaa11cc29100b2082a10cc8a7090902062e685c10101040e081911d0bc64422081c5e50bd647ba05dc42102c902b6ad790b10002427c04682eb210e00ec2f582ed246e20f444d80ad00b2069c86580bb217e08641e590b5009a104c12c88f900da4bc410a90bb082a1394081890b1a7a) (q (ReplayFast.packedGroup 6 0x2602a92a10cfe422c00a936e800700a402d804d005e00447218003094639d424e8e7101d614f2001c5790b16000c73a85a90982325c0468e50800716442c6858f0b16100c001888f112a1fdc44d88d911fe0f9c1f293c50aca00242db8e710efe0ee40188e648007100c2f385910b1a0fec1cd8e47000656441f38e5d11721e0447f812680ab1af43cc867e805f0044ad7802f0052016c7348fa11d3602ac7dc857500b23f640b284c108520152055c02f0aea016c02680291cd256bc7d080111d3601647ec858b0b52130409f82e11f1a027c7ee83cb18e60a0c00d8f12813f17b435d828505e22ccc05b40598b1a162c345840f0946223c44a88d911fe4f142b38fd5006706041364031a47a51b2008d5af005e0134014805b0b1a162c04f80b500b200c40198fa1095202ac7dc80111fb21a2c2078112802314ec07c85a9002203a40c6810d011a3cd2086c58d0b16328c64b82df16bd00ce02d95af0052013401780b50bc20164019809f021a129c7d681178b52162c08b8f2c821b02d42f08059006601fc04f85910b1a04c442188b9275a1b941f684071e1619440868fac8263027c02c80b50bc200cc2c588ff01123eb479685a9022f023462c410d821a3e1c3738ec50bf2024c796410daace17e422d40f5ab323b12044c58d0b16101c9bf4059816a027c7308e6900b2210c45c86e51c9e197c728808d012624fc9f04059895200e40558e650b1a163c2c587fd095a39c407a86b50d7a3944046801f00b2100c73a851f01420d942758089077d03d62c687fd095a39c447f886b1026249c25480390156399433f827b0efe049c73a92a11cba038472a80f50956137c99640b5813e02d408b8e78816b043405a81171fb9044e0898894822f1aec2f681fb05e22ccc2f9410d8952129c7d88fad0bda1aec12f81750e7e0bc4599810c816b02d42f38078816b01fc05a8fb08227063c22a40b58d7616442c6828503f61dfc328824907da1ca40ee88b8813f15e42ba85d90bce00ce2548078805f0134014805b006615e401795af0bb100be32e809f0baa02d43bf81130b9e1e443cc87a505c20fe4017849d022e15bc13d851d03d61a441f9402f806a19740558561005e210c373859f0bf24284031822a816b00d432e80b50b9e1a0491e85f90b3e045c05585610c2600bc4219598822f12a424e865327ae15ba017c7fd278a00ba05ac58d0b161a2c20784a30226226444a8781108e23fc1fc8567031e194cac8859f2b32184a04fc65d0002430a019c65d009a00a402d81fb013e02d42fc85f72a7600ca089c58d0b161a2c20784a3213100ce7288f471d723cb47988033079602ac218849509463cfc15b8f42816b1974000867c813f013404685910b1a162c04f8c8f08be328a04fc04d020a0234000867f0ede027c2d685a90142117c2c8858f191a1384132409f809a02342c58c588127041404685910b1e162c33e86810d421af411180590ede06cc646808988ba327202cc5910b1a162c647845d19450136ad7804d00b2069c2ea4059809a016401485790bb2016c2f380790aea00d40ea85a7011202ac2b0801f00fa4af4017c02f0add01e620293ad1166541a026c1d506da0a6c05a81a7009a075402c8089003e103c20280931ef63afc7b88f7f00f20f2c05d8f6c812702d40268089003e1014207829b034e016413b805b013e40047ee8edd022e20f446c93c501263fe204fc0b5009a022400f8405081e0a5414d834700b209dc02d82430e5e027c0898ecd1db202ec764411384861cbc04f801f080a103c01a87b5039a1ebc08b89170f0a20f442185bb0d8e214c49381550f0e253c43f832904c63c7478c8f13005e3c3a05ac1a7009a075402c808904ee016c7d88f690e5e068414d82951d8a3c2c0198117122e1e1441e85bb0d8e3d3c42982631f520c8c945404d809a1aec05a86590cb604c205ac04d0bda0aaa026c02903aa3964730808904ee016c73c82430e5e027c73280b50cba197c7348e4f0dca22ec42a884704c21bdc1528e471c96092c02640b580b600a413b80591cc2075472c8e790112090c05a872f013e39942e085f91c8e245c36394ad1ce102d600081d510ce19e204fc3cb076e4e4a03ec5790b9e103c2ec4073836604cc291842f0a3e1864089405983aa016c0148089016a125402c836f0bb22cdca4740598052016c04480b51cc2176424a82771f5a129c24c8e931f5203ac00f855d0abe101c7d0807300b23da40a08ec5047a045c421888906a23e1c14a8f0b00fa027a0a0c05b0052022405a84951f5a176424c8fa9094e3a4c0758e61003e101c7d0807300b217e4433949c822f17a411e8168816b02d4251849d1fea045c24a812e80e71ad435e8072825f03ac9ec40cf89be06a205ac49d092a09dc05a85791ce20adc00f8e690716006c72786e5117622d442a889d04c20a9472582151cca4e4c73c85ed0d0d02d624e84a9092a02d4067812f0ca615bc0d8826c825f1e9400f8405027e0adc0978ea2827f1e9474d812f8362523a067c3f91f260adc00f84051f1902d61a381a081570f2c05a80a3a5464e4a044c02900b6006c00a800104ee39443098f0301120a6c75c80a31e6a1974ad780591e5a3ca4a9b8845112e1a2c7a187a5293a033c1028f470e5e533ca9d8f30814716441688405080e3cb4af08f428113) (ReplayFast.packedGroup 6 0x16342c5807d1c2201346d680b58716376a03ec0150006131c03e409f809a00cc202840f1fb101f6009804f009a00cc03e8405081e16a47ec407d8026013c00185910b1e01f422f8dbb0232335427b870480fb16442c6845f1b79004e00184c70006013c32e80ab0bea01f404f86d3266a4d7405a85290a560b840d9842310ae231c0a587ab0026054c975811e813f000c027865d013e02ae2fa87950d7a19e204fc04d009e000c03e810d0846027c071865d0bea02ac3d0878b060d038e2c7858b01c6369a055c04f000619742fa80aa821b19742fa826501571c2433c409f88be013a03ec04f0b52013c00184cd0a4a0434212842300fa03e40268153022e1974055838b013d045e00186e30b1a071c3d7858b1bb62cbc6b7852314be08046f2410d809e076c07ac5a9009d02ee1a5819880fb000c44284cd009e01f407a80bb2a7903d602685910b1e37bc6dd838b1b2901f6001807d009d038e2c7858b1ba60e2c706407d910a1084a9e814e80d3131c001404f809e038c2b7404f809e01f408b82e100061e7c2fa8653099a1b4c9ae80692946147c07a85d481c7013c03e811707f2000c32984190b8e1334026858d0b1e038c366847711c621bc423948900061d2c3a785d50b4e0b3c9d083250219045e001879f0ca6133437187b5039a071c3d7858f0b160d1c54d82a9036213ec2818e2317620664706410d8b4a1b2c2cf40b589761b4c4ac407d809a0e2403e8030809f013c2ea80030bea04342b780b50186066a027c10d0ade01341c480330b1a162c2f1806900fa173c252818f009e52f2034c04d0bc6000c2fa80330f3e12cca5181170aea09fc1e585610e8e018c26f86db00d1045e32e9473004623d2086c033009a000c2fa810d0f3e00c4202857500025272089c79f097e1ae43598122821b013424f937911ba23f41c480330b1a162c03e937f0b9d041e2c6858b1fb23a6c7918fd4816b1d2c001404d800651ec02640938bde197405b949d0e8a20e43c581d8809b000c0498fb10bde176405a86bb009903d64458106816b00cc0898f2d1f5a3e84203801e8127044c7d685d90066000c05a85f501ea210c43288b9021a3e8432e85ff1d8a3cb4049811705223e1c785811d2b6a3da400185f50cba176404982c708d21a8477580c92939047612195b51ed103d67d687fd0006131c2578e93023a3ea205ac0030bea044c7d685d9006602d47ce812709aa1e843ca878b05c23cb400f84071f4219740e981571ed2090c07a8eeb254e0894211823081eb16442c78011109622947858847052203d2093c5d91e5a000c2fa81131f5a00cc00f84071f42197404986750e1102d600185d900c6104c05a87950f160dda08ec49b26f1045e14d845a8227000c2fa879f02260eb44c187ab01cb196c07241138bb2000c0e7879f0bea150a072c79f097e0804072410d880e4eb2026c65d293a260c3c587a10f2a0b840ec842d0392099421186648067000c0268e4300660e8c73040e98d9a038c496409f800616342c58dad11d6148c10040338066000c0268e43098e15e404f80b58e12135204fc09f000617d40268e43098e1e7c3c587a10f2a39d41708403092e39a4738865d085a534c9ae81b30d3214ac0a583f702a64bac3b3409f800617d404f80b5009a390c00194d309be399426385790b160584a518e7909ee0f2c6d040b5813e013472192eb04d9027e01980030bea013472184c70af2027c734865d015602d43c587a10f2a09941708423044902d600185f5009a390c26385790e125272055c0030bea16442c7858b058216a43cf86b50d761af4542857d1be601cc706409f800617d40268e43098e15e42c8858f0b160f642018e75058216a43cf95490d6a1aec35e8a850afa37cc706865b00e5013602684950006027c3fe9379095e39c204fc843016a394404f8e610bd602ac734865d000617d40268579011a024c13e96351c9608fc06488b71cf102d60268495000612bc738937911c6205c06f80ab1cd219742fa80b51cea027c73080390af2391c7288093053639740c88108816f197406188b6816b013425f80028157013400180ab097e39d2055c09f1cc2100c019409f809a130c001404d8af2000c0268e7900b705843a580c2809b013473a805b1cca01fc73084a500b101fea3d800280b7013473a80030b1e521c73084a500b6097444788d926f239c426f8dc680b7000c2bc94871cc2100c0478e68809b000c026811d1cc10136026849f1ce215e400180558b521b4c3cf84d529c6167435a8200809b15e4001804d1cc20154732879f02c239e402cc3cb01462c2a02ac579001e000a026c11d000500ce00f8e50805f16342c7858b1ba611e46ed40298b1e162c6e940118b22163c3624009898207ac10981ab2681000e02695af0006176402d802f005239840088e93022e3eb420393ad11721ff40048fa909324f12004c4b1025d000e017805b0bce000c20280790946002400f8f428013016c2f3802f000601e424e827f080a0044026858f0b1600243298ea30b5229b46e9809f09be3aac1e58e96801316442c6802f0006101403f83e71176203c02d85e700f2127401a80090ade184c0468033295100c600f86128013016c2f3802f000601e424e827f080a01342c6858b0b5201545368ddb003e027c00486b51e8e3cfc09483cb1e61)))) (q (q (ReplayFast.packedGroup 6 0xd6000867f25d600540038075102202cc41880332b5e2dbc3b492e90f421e94a0c4033802a05240034031800219fc3b7801b16fa15ac9b187e501a600c4278931904664e246ab80f117b500c6000867f0fca1dbc178801b04f600540039319164a08cc39393891aae0282017c70b01a203b2008d1a3235243d4008909680534b0c0b580d5005201c402340298a6a14cc3e3808b14220e52009c01b2795004601b8555108a205441e88d90d6212b42a7928c801f43d42219096801b0c44003400b84b201842ef4003800620da004c24f0275001606b80c500ed000e0048005000617bc306800a8013004400980290006003c002800d0ade1d3c0af84af09be142a002c009000a00ba007c0050012003c017c0d50ac1003e004800300c600342cf815f159203ec12686530c26172400794bb04f900a6004802901aa169a014c029002600440028003001a15842cf802f0ca6122441e88d9001e15bc25784df022a560c07780f31f1100be004816b0006131c0ad812102c6029c15f40138012000ca3d80d50bb10046a498008800b003400185f5000a15bc03f85d900220f2c00985d4802300443fb891d001200f400180050ade12bc03f85d9074a16342c5803100261754301813d263e1ca4a51802f1b424d8c6cf402f800612bc36980092946538c3d085cf05c2100c25285750ca6022caab80eb114e0332009c003095e548a008c07f0bb2000c00880ad00250016004800500920cdc0014005800a00342ec400b8e9600043224005800a127c24a800b006603a2005c00900160354329400b801200f40ad800d01ce171a002c005111e1fdc01740058b1a163c019937908e211bc00280d90b6a0e641e580350ca6002c75540358436000a019c8db113a00be05681a70053002406a85d4802717249c285d4801b0354004400b8096000a004c04f001a16a40148013009e00cc02680030b1a162c017840f001600240c7856711fe225412e808f006a3f22004c04f002600240478e96801700cc026840f00260024027800300aa002c75580358e9602da005c033009a103c01a85910b1a163c2c5818f0ace23ec48088ff0fee205c44a94bd0b620ee40058108805f00a4004804d1d4e00bc7e28059034e4002017c04f001a16b400980030842018c8b19583253a068c3e181e109e2200c3b787008053013401784a5093e3fd402d8fc5005240041e59393114a211c019805f1db256647a1405f809a00bc252849f1fea000c00681b9263100a6026802f094a127c7fa8029000500be004804d00663a9c20784971d46016c74b8055005e3aaa02dc013019e013a02ac04d0bc600cc01a83cb01460e5a017c0030012013475384971d4600a636984950fe5004e009809f0012013c019804d000616342c580291fb23a6c0c784a5020e159c47f889504ba3f743a586bb0186026a014c013013e013c0198003275a22e447f8029005e012e3a586bb0186031a017c04d006601e42f18009200202247554029809e00cc009809f275a226c4478009009a000c24a80291d4e125c751804b1d56178c13f83cb005e3a5a025c04f00b6000a014c4950026027c006804f009a000c2c684a5093e3fd4025900102c200a497591b109f22bd45cd404b809e004c04f804d0006178c52d83cb1f8a00be26f95830852077a014c6d30b5a17bc0b0874b235a1dbc02581ef09c2081a009c0f50019003e24f9378801b01342c6858b001a36b405a858d0b160034708858d0b1600346d6804d0066376c207800f009e16342c58591001a37fc210804d000612fc2c6858b0b1e38640018f6b1ae63f141e5900109e613d412b8e29168a0c247bd400f8b1a162c0068ddb001e027a006c00d0026000c3cf8082801b00042c5800d04ee00a4001805500be372c01782090a61017e2c58013002a2cbc5ce808d001203fc7444055801a09dc0e980028053000c0e9809e801b004c027804d0006163c2c5800d00522e745d88b9313522d7c04f838b07de108c04985f5175a02ac5fe80c9026500a60068009006600a402a801f1e86063c7444055809a00cc001840f013e3e5c1f7852680530024019818d03263a9a009c009002606f4001858d0b1617d43d080290d02067432e93b9022d00a600483710027000c3cf8541000617d4006804f009a162c2b880e305821a8435e81cf0d22044c11a80e500e5003e02680030b1a162c6ed8dad071614ba006c1db009d0026027807d03b601a403e80130012027c001804d0f3e552c2c3810d009e038c0d882e10bea01540d683bb00190026034810d0026002466a80150231002603e858b021a004c00487ad1afa01a46e580f900061b8c3da81cd038e1ebc6f380bb001201f42c585911b7e043400993b90f8e26f4001811b001d002603e858b14da16446df8003001e1b4c0349335021a004c027851f0012161c014809d09da17d402f8857087500a6215820125fd0026007810d0a4201f42c585911b7e000c0348013009e1e5c66a80090856054c08c400f80d2043403e801301f2013c00185910b1600a46df8dcb023a047c3c6853903ae003c310843a823f03e4009807d021a162c0348dcb023a16446df8029009e000c2c3800f001904763b6858b1afa000c37187b5039a071c3d7956502e6379c05dc0bb1739043603e8013000616342c5810d099a045e04f8dda821b) (q (ReplayFast.packedGroup 6 0x9611d802505120aca012c0250b96174c0ff80bd0089009601683f7033e284423a831e803f07dc017401185260ff2007c02326310036011836c80130d7405880268007007c007800302be06ec04b8007234e094c87a85e500120044006874f004a468ca6c90f5212e46948c381c315da0ab40bd81912a3645fa012c00f000606ec04b815f000e094c87a8009002200342578024801b461c8d39097235200344ce8994804b002400181bb012e469c007909702be001c12990f50022461c4ca899d295a003404091a8802300248c3800302be003c84b8495095246a43a7850b000606ec0af800704a643d40079097006e025c8d38009230e243c41e87f7093e468c119913109a6137c8c9899d2555002602193950086590c00181bb001e425c0af800704a643d4a3d91a90aaa210c4938845102a20f446c8097234e179401b91a30022061425e91a48007000ca4d800328f646a400490f50bd2003c84b917b0086469c244872f1086249c1479643234500261d08003a2f6003c84b9187034e00248d3802522ee000c8d4812d05b644c2001d17b001e425c01281a7230e00242fe8041041a4a9c0014025834e461c004802923520094a354029a30e069c8d3802b0011003e01f815b000e069c8d38029235200c425884c52346461c011917b00121cbc16d91310122003a018c0230062069c0049433230d00c601f815b000e069c01491a9234e525c003825322f61cbc8c382db226200fc015947f22ee02448d14029800203ec19b84c72afe461c004820f0bfa046415892eb03f22494b2088d310121d1c06d400f805645da004d0f50bd60e24120800f02b6001c105957f001200cc4ce86192c2200a482281bf0036457a014c087057d00268bd800900524bac18980b10cfd00a60048389001e056c003957f007e09b48d18031006a05ec32e8028806b056c260816280130e24007815b041609048d390f5007645ec1568009133a05449b784c121ea06c418981c50582447c09240339ff643d2018c389001e0024018400f8482003c84b4009a5e2139430c961100da07cc031803f02b6031400d80670012094415c8087055900c612090f504b2082c9d181430216425a015d17b29b600940294003800644c2011c229003100361199187095200e430e85e7029a0034011802b051643d2015c90f1086249ca37828f0061008e006861d029a461c2548039074a179c37187290516057c87a80a5000e243c0158995107a211442182e122fe18b44348815124e03848bb8033031a4114017802300d6021a019d17f01f22bb45b291a301b252b436f84df293e4cb42869583092612ac905897903a2032c5df402ba30e00ec4878845102a12a42f3802b15da240c018c97b234500ae0c0802b055a05ec01e829f277900ae8c384a9132a18b401d890f107a236430e818102be0c0c8c3836b02ba2c3c80b8cf703c612ac34d802a801b18740a68031001e057c00640318c3a0534898918709520b8c2a991930516018c8b88085026e060c66c402b883e468a007c03121ea461c4a98843124e00cc8d480f9001e1ca401584952136127c8d186d329c500ae8c38953107a23642f581c3132a2674a5694ab2346134c06f8aed08e206042a68511234a12fc98c857e801f43d48c389531086249c8d38033235220fc3fc883d11b217ac07c802b295a52ac8d184d301be127c007847112d62d942dc854d0c6e469435084bf058100ce8d3917b230e43d42f5872f051e00aca5691a28063469c8bd90f5230e254c42189270bd600e4300803123521cbc07b84a902aa1a843bf8bf8806300c430c825902d500c68d390f5230e254c42288970056464c3948b0b092a01ea001d17705ca084418180dd045e000c12c90f5006e549c8d4947b05ca461c4a9883d109221a44028779232654548d1400384aa469c30e8303042209648bb8003235204b41d0918680071874181821104b2000c018917705ca08bca3d84bf230e154c8c9816f19dd000e2fe8031049644c4129917b04aa08bc24a947b230e127c8d186d30f4653248bf91870072469c2f1917705ca03743028f390006050c019891d0c762674a5684df0c22537cac184370a0d00ce8bb8605109221a440282170596464c1518323026a137ca6384d880070b9406e8605061a21e443e887b109221a440a892100ca085c16581010c6e015c05c868902ce0c940c3800310b60a9a018d177049644c412a91a704a645ec07c8031006651ec84d403384a645ec12a91a7049644c48bb80310bfa469417281f11fde219c019893519de33ec27e8cf50aae33aa019d13122f645dc17280dd16921c0c0b886c30da633ec16691a328f621b41019187102a153ca89403181f246a408786ac804b0954129944f02da0f1c4134019800219fc4da8015000e01d4000867f25d600cc3f2803505e256bc00d827b034e09e49c4804725d2009418887a10f4a0bd422f80d51aae00c439d958b0e4e1384037904709e200640468098806b005408c832d01a60142019c015000e091c18e80010cfe4bac01a80d3002a0fa406a8247006656bc00392e9004a1e843d284d102561f4423c84e300ba06248234035802a091cad78007006a000433f92e9004a035c5b587a50296005a023c015063a001a01ac2470066000433f92eb002a001c03a80b3102200d406084f30ed1) (ReplayFast.packedGroup 3 0x415c06b8b6b07ea45940df80bf036e052c4bb40138396009400c816b00e201d406a80d3002a0004009827917f20eb4010931900361432010c0950459006e01092968027069c0118019002a0a34105400b802a001c00c81cb004655fc038801f26321efc005850f0a1a02bc09c845880170054286850f133a001ca488cd92afe006c0098105253e002c37884ef043e11e41434013851a00542868cd9000e01d4abf800b0de20fd2005c7bf0f8a1f2c39280130015001621e8004804300840bf4025804626d200fc02306e9004601e808b0166069c068807101aa007cabf8259005a0afc012933d24de00446ad81390501))) (q (ReplayFast.packedGroup 2 0x5400382e7027a069c105800b00260f32005c0130712000413b8547002e03f400e836f0dee0eb441f87f9001617d415d872f290613a45b5806c801755fc1c4801304ee0864036800b166a003c59c40038026000a004c16b00323c441758009221208bc03a802306da4c641ba87bd034e040cabf829f052a) (q (ReplayFast.packedGroup 1 0x7c3e080232632004c000800302d60d740028299015201dc52e8485018a002c38540038006004cad780088007001c001400b835e0042003c1110046) (ReplayFast.packedGroup 0 0x19001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38722 : (runProg 6 (evenMask 217) (s38722,get4 s38722 0) p38722).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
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
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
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
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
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
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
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
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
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
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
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
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h26 h68 h72 h88 h90 h96 h100 h102 h108 h118
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u72 Z792 72) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s38722 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3327,Z6691,(R u1 Z3 1)⟩,⟨Z887,(R (R Z4390 u26 26) u90 90),Z7772,Z887⟩,⟨Z1928,(R (R Z5268 u100 100) u102 102),Z1928,Z1928⟩,⟨Z2594,Z5830,Z2594,Z2594⟩⟩,⟨⟨(R u1 Z206 1),Z3591,Z7047,(R u1 Z206 1)⟩,⟨Z1082,Z4640,Z1082,Z1082⟩,⟨Z2116,(R Z5385 u102 102),Z2116,Z2116⟩,⟨(R u118 (R Z2804 u102 102) 118),Z6103,(R u118 (R Z2804 u102 102) 118),(R u118 (R Z2804 u102 102) 118)⟩⟩,⟨⟨(R Z480 u26 26),Z3749,Z7235,(R Z480 u26 26)⟩,⟨(R Z1393 u95 95),(R (R (R Z4969 u26 26) u90 90) u100 100),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u108 Z2284 108),(R (R Z5524 u26 26) u90 90),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3012,Z6292,Z3012,Z3012⟩⟩,⟨⟨Z671,Z4092,(R Z7519 u88 88),Z671⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5112 u26 26) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2397,Z5683,Z2397,Z2397⟩,⟨Z3196,Z6484,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3437,Z6910,(R u65 Z27 65)⟩,⟨Z952,(R (R Z4413 u26 26) u90 90),Z7827,Z952⟩,⟨Z2004,Z5291,Z2004,Z2004⟩,⟨Z2655,Z5857,Z2655,Z2655⟩⟩,⟨⟨(R Z269 u8 8),Z3647,Z7108,(R Z269 u8 8)⟩,⟨(R Z1123 u88 88),Z4710,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2146,Z5407,Z2146,Z2146⟩,⟨Z2859,Z6144,Z2859,Z2859⟩⟩,⟨⟨Z512,Z3797,Z7279,Z512⟩,⟨(R Z1444 u90 90),(R Z5017 u100 100),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2328,(R (R (R Z5551 u26 26) u90 90) u102 102),Z2328,Z2328⟩,⟨(R u127 Z3061 127),Z6339,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z702,Z4160,(R Z7545 u88 88),Z702⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5163 u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2476 u44 44),(R Z5770 u100 100),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u118 Z3221 118),Z6539,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3491,(R Z6950 u88 88),(R u68 (R u65 Z64 65) 68)⟩,⟨Z985,Z4484,Z985,Z985⟩,⟨Z2032,(R Z5317 u100 100),Z2032,Z2032⟩,⟨Z2686,Z5942,Z2686,Z2686⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z3677,Z7159,(R u79 (R u72 Z331 72) 79)⟩,⟨(R (R Z1203 u8 8) u32 32),Z4922,(R (R Z1203 u8 8) u32 32),(R (R Z1203 u8 8) u32 32)⟩,⟨(R u108 Z2175 108),(R (R Z5426 u26 26) u90 90),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z2910 u88 88),Z6188,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z562,Z3858,Z7359,Z562⟩,⟨(R Z1496 u95 95),Z5037,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2351,(R (R Z5569 u26 26) u90 90),Z2351,Z2351⟩,⟨Z3106,(R Z6380 u88 88),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4260 u26 26) u90 90),Z7651,(R u15 Z727 15)⟩,⟨(R Z1813 u100 100),Z5193,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2525 113),(R Z5793 u102 102),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3250 127),Z6579,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3546,Z7002,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1046,(R Z4588 u100 100),Z1046,Z1046⟩,⟨(R u72 Z2066 72),(R Z5343 u102 102),(R u72 Z2066 72),(R u72 Z2066 72)⟩,⟨(R u113 Z2738 113),Z6063,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3704,Z7192,(R u1 Z423 1)⟩,⟨Z1287,Z4944,Z1287,Z1287⟩,⟨(R u108 Z2218 108),Z5485,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2961,Z6231,Z2961,Z2961⟩⟩,⟨⟨Z618,Z3882,(R Z7408 u88 88),Z618⟩,⟨(R u96 Z1542 96),(R Z5079 u102 102),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨Z2367,(R (R Z5585 u26 26) u90 90),Z2367,Z2367⟩,⟨(R u63 Z3127 63),Z6439,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),Z4324,Z7740,(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨Z1880,Z5218,Z1880,Z1880⟩,⟨(R u49 Z2543 49),(R Z5810 u102 102),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3291 127),Z6627,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3375,Z6707,(R u1 Z8 1)⟩,⟨(R Z912 u90 90),(R (R Z4396 u26 26) u90 90),Z7793,(R Z912 u90 90)⟩,⟨Z1935,(R Z5274 u100 100),Z1935,Z1935⟩,⟨(R u113 Z2621 113),Z5835,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3602,Z7058,(R u65 Z226 65)⟩,⟨Z1090,Z4664,Z1090,Z1090⟩,⟨Z2128,(R Z5389 u102 102),Z2128,Z2128⟩,⟨(R u63 Z2815 63),(R Z6115 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z484 u26 26),Z3760,Z7250,(R Z484 u26 26)⟩,⟨Z1404,(R (R Z4973 u26 26) u90 90),Z1404,Z1404⟩,⟨(R u108 Z2291 108),(R (R Z5528 u26 26) u90 90),(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R Z3016 u90 90),Z6308,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z684,Z4109,(R Z7525 u88 88),Z684⟩,⟨Z1712,Z5124,Z1712,Z1712⟩,⟨Z2401,(R (R Z5756 u100 100) u102 102),Z2401,Z2401⟩,⟨(R Z3203 u54 54),Z6496,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3454,Z6922,(R u65 Z31 65)⟩,⟨Z966,(R (R Z4418 u26 26) u90 90),Z7850,Z966⟩,⟨Z2010,Z5296,Z2010,Z2010⟩,⟨Z2661,Z5864,Z2661,Z2661⟩⟩,⟨⟨(R u72 Z276 72),Z3653,Z7130,(R u72 Z276 72)⟩,⟨Z1154,Z4720,Z1154,Z1154⟩,⟨Z2156,Z5412,Z2156,Z2156⟩,⟨(R Z2881 u54 54),Z6156,(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨(R u15 Z519 15),Z3826,(R Z7308 u88 88),(R u15 Z519 15)⟩,⟨Z1470,(R Z5022 u102 102),Z1470,Z1470⟩,⟨Z2338,(R (R (R Z5555 u26 26) u90 90) u102 102),Z2338,Z2338⟩,⟨Z3071,(R Z6355 u88 88),Z3071,Z3071⟩⟩,⟨⟨Z706,Z4174,(R Z7551 u88 88),Z706⟩,⟨Z1771,Z5168,Z1771,Z1771⟩,⟨(R u108 Z2491 108),(R Z5777 u100 100),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u63 Z3232 63),Z6547,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3498,(R Z6956 u88 88),(R u65 Z68 65)⟩,⟨Z998,(R (R Z4554 u100 100) u102 102),Z998,Z998⟩,⟨Z2038,Z5326,Z2038,Z2038⟩,⟨(R Z2696 u100 100),Z6036,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u79 Z341 79),Z3684,Z7169,(R u79 Z341 79)⟩,⟨Z1235,Z4929,Z1235,Z1235⟩,⟨Z2179,(R (R Z5430 u26 26) u90 90),Z2179,Z2179⟩,⟨(R u49 Z2921 49),Z6199,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3863,Z7370,(R (R Z589 u4 4) u44 44)⟩,⟨Z1508,Z5051,Z1508,Z1508⟩,⟨Z2355,(R (R Z5573 u26 26) u90 90),Z2355,Z2355⟩,⟨Z3110,(R Z6392 u88 88),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z731 15),Z4282,Z7670,(R u15 Z731 15)⟩,⟨Z1819,(R Z5199 u102 102),Z1819,Z1819⟩,⟨(R u113 Z2529 113),(R Z5797 u102 102),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3255 127),Z6591,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3553,Z7013,(R u65 Z128 65)⟩,⟨Z1053,(R Z4602 u102 102),Z1053,Z1053⟩,⟨Z2084,Z5350,Z2084,Z2084⟩,⟨(R u113 Z2745 113),Z6071,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3719,(R Z7202 u88 88),(R u65 Z440 65)⟩,⟨Z1366,Z4950,Z1366,Z1366⟩,⟨(R u108 Z2225 108),(R (R (R Z5511 u26 26) u90 90) u100 100),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z2977,Z6248,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z622 15),Z4054,Z7461,(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5086,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2375,(R Z5611 u100 100),Z2375,Z2375⟩,⟨(R u63 Z3140 63),Z6455,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4354,Z7745,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1894,(R (R (R Z5225 u26 26) u90 90) u100 100),Z1894,Z1894⟩,⟨(R u49 Z2550 49),(R Z5814 u102 102),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3295 127),Z6639,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3412,Z6900,(R u65 Z19 65)⟩,⟨Z917,(R (R Z4405 u26 26) u90 90),Z7800,Z917⟩,⟨(R Z1948 u54 54),(R Z5281 u102 102),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u113 Z2632 113),Z5843,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3633,(R Z7068 u88 88),(R u65 Z237 65)⟩,⟨(R u118 Z1109 118),Z4678,(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z2134,Z5393,Z2134,Z2134⟩,⟨(R u127 Z2840 127),Z6128,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z496,Z3764,Z7256,Z496⟩,⟨(R u96 Z1425 96),(R (R Z4977 u26 26) u90 90),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2295,(R (R (R Z5543 u26 26) u90 90) u100 100),Z2295,Z2295⟩,⟨(R u63 Z3025 63),Z6316,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z690,(R (R Z4133 u26 26) u90 90),(R Z7531 u88 88),Z690⟩,⟨Z1730,(R Z5152 u100 100),Z1730,Z1730⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5760 u100 100) u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u118 Z3211 118),Z6507,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3460,Z6935,(R u1 Z40 1)⟩,⟨Z971,(R Z4436 u102 102),Z971,Z971⟩,⟨Z2019,Z5303,Z2019,Z2019⟩,⟨Z2666,Z5870,Z2666,Z2666⟩⟩,⟨⟨(R u72 Z287 72),Z3660,Z7136,(R u72 Z287 72)⟩,⟨(R (R Z1177 u88 88) u95 95),Z4905,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u108 Z2166 108),Z5417,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z2885 u54 54),Z6168,(R Z2885 u54 54),(R Z2885 u54 54)⟩⟩,⟨⟨(R u79 Z543 79),Z3830,(R Z7313 u88 88),(R u79 Z543 79)⟩,⟨Z1479,(R Z5026 u102 102),Z1479,Z1479⟩,⟨Z2342,(R (R Z5559 u26 26) u90 90),Z2342,Z2342⟩,⟨(R Z3092 u44 44),(R Z6367 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z716,(R (R Z4198 u26 26) u90 90),(R Z7563 u88 88),Z716⟩,⟨Z1784,Z5179,Z1784,Z1784⟩,⟨(R u49 Z2509 49),(R Z5782 u100 100),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3237 63),Z6559,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z88,Z3515,Z6975,Z88⟩,⟨(R u68 Z1006 68),(R Z4564 u100 100),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2047,(R (R Z5332 u26 26) u90 90),Z2047,Z2047⟩,⟨Z2700,(R Z6047 u88 88),Z2700,Z2700⟩⟩,⟨⟨(R u72 (R u68 Z380 68) 72),Z3690,Z7176,(R u72 (R u68 Z380 68) 72)⟩,⟨Z1273,Z4933,Z1273,Z1273⟩,⟨Z2187,(R Z5469 u100 100),Z2187,Z2187⟩,⟨(R u113 Z2943 113),Z6207,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z594,Z3874,Z7387,Z594⟩,⟨(R (R Z1526 u26 26) u32 32),(R (R Z5059 u26 26) u90 90),(R (R Z1526 u26 26) u32 32),(R (R Z1526 u26 26) u32 32)⟩,⟨Z2359,(R (R Z5577 u26 26) u90 90),Z2359,Z2359⟩,⟨(R u108 Z3114 108),Z6412,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z737 15),Z4300,Z7690,(R u15 Z737 15)⟩,⟨(R Z1839 u44 44),Z5204,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2533 113),(R Z5802 u102 102),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z6603,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z173 68) 72),Z3572,Z7019,(R u72 (R u68 Z173 68) 72)⟩,⟨Z1072,(R Z4610 u102 102),Z1072,Z1072⟩,⟨Z2105,(R Z5377 u100 100),Z2105,Z2105⟩,⟨(R u118 Z2790 118),Z6079,(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨(R u65 Z449 65),Z3733,(R Z7206 u88 88),(R u65 Z449 65)⟩,⟨Z1376,(R Z4957 u102 102),Z1376,Z1376⟩,⟨(R u108 Z2269 108),(R (R Z5515 u26 26) u90 90),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z2989 u26 26),Z6264,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4066 u26 26) u90 90),Z7473,(R u79 Z647 79)⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),(R (R Z5102 u26 26) u90 90),(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,⟨Z2381,(R Z5624 u102 102),Z2381,Z2381⟩,⟨(R u127 Z3154 127),Z6463,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z4372 u26 26) u90 90),Z7753,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1912,(R (R Z5229 u26 26) u90 90),Z1912,Z1912⟩,⟨(R u113 Z2570 113),Z5818,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 (R u96 Z3299 96) 127),Z6651,(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3432,Z6906,(R u65 Z23 65)⟩,⟨Z940,(R (R Z4409 u26 26) u90 90),Z7812,Z940⟩,⟨Z1990,Z5285,Z1990,Z1990⟩,⟨(R u113 Z2636 113),Z5853,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z247,Z3641,(R Z7089 u88 88),Z247⟩,⟨Z1119,Z4696,Z1119,Z1119⟩,⟨Z2142,Z5400,Z2142,Z2142⟩,⟨(R u127 Z2849 127),Z6136,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z508 u90 90),Z3773,Z7268,(R Z508 u90 90)⟩,⟨Z1430,Z5001,Z1430,Z1430⟩,⟨Z2318,(R (R (R Z5547 u26 26) u90 90) u100 100),Z2318,Z2318⟩,⟨(R u127 Z3050 127),Z6327,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z694,Z4140,(R Z7539 u88 88),Z694⟩,⟨Z1736,(R Z5159 u102 102),Z1736,Z1736⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5764 u100 100),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u118 Z3217 118),Z6520,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3465,Z6943,(R u1 Z44 1)⟩,⟨Z977,Z4452,Z977,Z977⟩,⟨Z2028,Z5310,Z2028,Z2028⟩,⟨Z2670,Z5886,Z2670,Z2670⟩⟩,⟨⟨(R u15 Z317 15),Z3666,Z7148,(R u15 Z317 15)⟩,⟨Z1183,Z4916,Z1183,Z1183⟩,⟨Z2171,(R (R (R Z5422 u26 26) u90 90) u102 102),Z2171,Z2171⟩,⟨(R u118 Z2896 118),(R Z6179 u88 88),(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u79 Z551 79),Z3847,Z7340,(R u79 Z551 79)⟩,⟨Z1483,Z5031,Z1483,Z1483⟩,⟨Z2347,(R (R Z5563 u26 26) u90 90),Z2347,Z2347⟩,⟨Z3099,(R Z6373 u88 88),Z3099,Z3099⟩⟩,⟨⟨(R Z720 u80 80),Z4238,Z7644,(R Z720 u80 80)⟩,⟨Z1791,Z5186,Z1791,Z1791⟩,⟨(R u49 Z2515 49),(R Z5789 u102 102),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3242 63),Z6571,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3536,Z6995,(R u1 Z103 1)⟩,⟨(R Z1018 u88 88),(R Z4574 u100 100),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R Z2054 u8 8),(R (R Z5336 u26 26) u90 90),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6055,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨Z406,Z3697,Z7185,Z406⟩,⟨(R Z1282 u90 90),(R (R Z4938 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2211 u44 44),(R Z5475 u102 102),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u113 Z2953 113),Z6219,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u68 Z605 68),Z3878,(R Z7399 u88 88),(R u68 Z605 68)⟩,⟨Z1534,Z5069,Z1534,Z1534⟩,⟨Z2363,(R (R Z5581 u26 26) u90 90),Z2363,Z2363⟩,⟨Z3119,Z6423,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4315 u26 26) u90 90),Z7706,(R u79 Z750 79)⟩,⟨Z1871,(R (R Z5208 u26 26) u90 90),Z1871,Z1871⟩,⟨(R u113 Z2537 113),(R Z5806 u102 102),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3267 63),Z6615,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u100 100),Z3581,Z7037,(R (R u68 Z191 68) u100 100)⟩,⟨Z1077,Z4628,Z1077,Z1077⟩,⟨Z2110,(R Z5381 u100 100),Z2110,Z2110⟩,⟨(R u118 (R Z2800 u102 102) 118),Z6091,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨Z459,Z3741,(R Z7211 u88 88),Z459⟩,⟨(R Z1388 u95 95),Z4964,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u108 Z2275 108),(R (R Z5519 u26 26) u90 90),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z2997,Z6279,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z658 79),(R Z4084 u100 100),(R Z7498 u88 88),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5108 u26 26) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2390,(R Z5665 u100 100),Z2390,Z2390⟩,⟨(R u127 Z3165 127),Z6472,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z876,(R (R (R Z4384 u26 26) u90 90) u100 100),Z7763,Z876⟩,⟨(R Z1922 u102 102),(R (R Z5233 u26 26) u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u118 (R u113 Z2574 113) 118),Z5825,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3320,Z6663,Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3328,Z6692,(R u1 Z4 1)⟩,⟨(R Z888 u26 26),(R (R Z4392 u26 26) u90 90),Z7778,(R Z888 u26 26)⟩,⟨Z1929,(R Z5269 u100 100),Z1929,Z1929⟩,⟨(R u49 Z2597 49),Z5831,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3593,Z7049,(R u1 Z213 1)⟩,⟨Z1084,Z4648,Z1084,Z1084⟩,⟨Z2121,(R Z5386 u102 102),Z2121,Z2121⟩,⟨(R u118 (R Z2805 u102 102) 118),Z6104,(R u118 (R Z2805 u102 102) 118),(R u118 (R Z2805 u102 102) 118)⟩⟩,⟨⟨Z481,Z3756,Z7241,Z481⟩,⟨Z1394,(R (R (R Z4970 u26 26) u90 90) u102 102),Z1394,Z1394⟩,⟨(R u108 Z2287 108),(R (R Z5525 u26 26) u90 90),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R Z3013 u90 90),(R Z6295 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z676,Z4094,(R Z7522 u88 88),Z676⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5113 u26 26) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2398 u102 102),(R (R Z5753 u100 100) u102 102),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R Z3198 u54 54),Z6491,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3439,Z6913,(R u65 Z28 65)⟩,⟨Z961,(R (R Z4414 u26 26) u90 90),Z7831,Z961⟩,⟨Z2006,Z5293,Z2006,Z2006⟩,⟨Z2656,Z5859,Z2656,Z2656⟩⟩,⟨⟨(R Z270 u8 8),Z3649,Z7112,(R Z270 u8 8)⟩,⟨Z1129,Z4712,Z1129,Z1129⟩,⟨Z2153,Z5408,Z2153,Z2153⟩,⟨Z2869,Z6147,Z2869,Z2869⟩⟩,⟨⟨(R u15 Z513 15),Z3799,Z7289,(R u15 Z513 15)⟩,⟨Z1447,(R Z5018 u100 100),Z1447,Z1447⟩,⟨Z2329,(R (R (R Z5552 u26 26) u90 90) u102 102),Z2329,Z2329⟩,⟨(R u127 Z3062 127),Z6340,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z703,Z4168,(R Z7546 u88 88),Z703⟩,⟨(R Z1762 u100 100),(R Z5164 u102 102),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2477 u44 44),(R Z5773 u100 100),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3222,Z6540,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3493,(R Z6951 u88 88),(R u68 (R u65 Z65 65) 68)⟩,⟨Z988,Z4496,Z988,Z988⟩,⟨Z2033,(R Z5318 u102 102),Z2033,Z2033⟩,⟨Z2691,Z6031,Z2691,Z2691⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z3680,Z7160,(R u79 (R u72 Z334 72) 79)⟩,⟨(R (R Z1206 u8 8) u32 32),(R (R Z4923 u26 26) u90 90),(R (R Z1206 u8 8) u32 32),(R (R Z1206 u8 8) u32 32)⟩,⟨(R u108 Z2176 108),(R (R Z5427 u26 26) u90 90),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2912,Z6192,Z2912,Z2912⟩⟩,⟨⟨Z565,Z3859,Z7361,Z565⟩,⟨(R Z1497 u95 95),Z5044,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2352,(R (R Z5570 u26 26) u90 90),Z2352,Z2352⟩,⟨(R u108 Z3107 108),(R Z6387 u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z728 15),Z4268,Z7653,(R u15 Z728 15)⟩,⟨(R Z1814 u100 100),(R (R Z5194 u26 26) u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2526 113),(R Z5794 u102 102),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3251 127),Z6580,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3547,Z7009,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1048,(R Z4592 u102 102),Z1048,Z1048⟩,⟨(R u72 Z2076 72),Z5346,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u113 Z2739 113),Z6064,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3706,Z7193,(R u1 Z426 1)⟩,⟨Z1341,Z4946,Z1341,Z1341⟩,⟨(R u108 Z2219 108),Z5503,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2965,Z6232,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z619 15),Z3883,Z7437,(R u15 Z619 15)⟩,⟨(R Z1551 u90 90),Z5080,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨Z2368,(R (R Z5586 u26 26) u90 90),Z2368,Z2368⟩,⟨(R u63 Z3128 63),Z6440,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4336 u102 102),Z7741,(R u15 Z759 15)⟩,⟨Z1885,Z5220,Z1885,Z1885⟩,⟨(R u49 Z2544 49),(R Z5811 u102 102),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3292 127),Z6628,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3376,Z6708,(R u1 Z9 1)⟩,⟨Z913,(R (R Z4399 u26 26) u90 90),Z7795,Z913⟩,⟨Z1937,(R Z5276 u100 100),Z1937,Z1937⟩,⟨(R u113 Z2622 113),Z5836,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3613,Z7062,(R u65 Z227 65)⟩,⟨Z1093,Z4666,Z1093,Z1093⟩,⟨Z2130,Z5390,Z2130,Z2130⟩,⟨(R u63 Z2826 63),(R Z6116 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z485 u26 26),Z3761,Z7251,(R Z485 u26 26)⟩,⟨Z1414,(R (R Z4974 u26 26) u90 90),Z1414,Z1414⟩,⟨(R u108 (R Z2292 u100 100) 108),(R (R Z5529 u26 26) u90 90),(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R Z3017 u90 90),Z6311,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z686,Z4111,(R Z7527 u88 88),Z686⟩,⟨Z1723,(R Z5129 u102 102),Z1723,Z1723⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5757 u100 100) u102 102),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u118 Z3208 118),Z6500,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3455,Z6925,(R u65 Z32 65)⟩,⟨Z967,(R (R Z4420 u26 26) u90 90),Z967,Z967⟩,⟨Z2013,Z5297,Z2013,Z2013⟩,⟨Z2663,Z5866,Z2663,Z2663⟩⟩,⟨⟨Z281,Z3654,Z7131,Z281⟩,⟨Z1155,Z4724,Z1155,Z1155⟩,⟨(R u108 Z2163 108),Z5413,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R Z2882 u54 54),Z6159,(R Z2882 u54 54),(R Z2882 u54 54)⟩⟩,⟨⟨(R u15 Z525 15),Z3827,(R Z7310 u88 88),(R u15 Z525 15)⟩,⟨Z1471,(R Z5023 u102 102),Z1471,Z1471⟩,⟨Z2339,(R (R (R Z5556 u26 26) u90 90) u102 102),Z2339,Z2339⟩,⟨Z3073,(R Z6356 u88 88),Z3073,Z3073⟩⟩,⟨⟨Z707,Z4188,(R Z7554 u88 88),Z707⟩,⟨Z1773,Z5173,Z1773,Z1773⟩,⟨(R u108 Z2492 108),(R Z5778 u100 100),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 Z3233 63),Z6548,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3505,(R Z6958 u88 88),(R u65 Z69 65)⟩,⟨(R u68 Z999 68),(R (R Z4556 u100 100) u102 102),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2041,(R (R Z5327 u26 26) u90 90),Z2041,Z2041⟩,⟨(R Z2697 u100 100),Z6039,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u79 Z343 79),Z3686,Z7171,(R u79 Z343 79)⟩,⟨(R Z1256 u26 26),Z4930,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2180,(R Z5433 u100 100),Z2180,Z2180⟩,⟨(R u49 Z2930 49),Z6200,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z3866,Z7374,(R (R Z590 u4 4) u44 44)⟩,⟨Z1510,Z5054,Z1510,Z1510⟩,⟨Z2356,(R (R Z5574 u26 26) u90 90),Z2356,Z2356⟩,⟨(R u108 Z3111 108),(R Z6399 u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z732 15),Z4284,Z7677,(R u15 Z732 15)⟩,⟨Z1821,Z5200,Z1821,Z1821⟩,⟨(R u113 Z2530 113),(R Z5798 u102 102),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3257 127),Z6592,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3559,Z7015,(R u65 Z129 65)⟩,⟨Z1057,(R Z4604 u102 102),Z1057,Z1057⟩,⟨Z2095,Z5351,Z2095,Z2095⟩,⟨(R u118 Z2781 118),Z6072,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u65 Z441 65),Z3721,(R Z7203 u88 88),(R u65 Z441 65)⟩,⟨Z1367,(R (R Z4952 u26 26) u90 90),Z1367,Z1367⟩,⟨Z2229,(R (R (R Z5512 u26 26) u90 90) u102 102),Z2229,Z2229⟩,⟨Z2986,Z6255,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z634 15),Z4055,Z7464,(R u15 Z634 15)⟩,⟨(R u96 Z1645 96),(R (R Z5088 u26 26) u90 90),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2377,(R Z5613 u100 100),Z2377,Z2377⟩,⟨(R u127 Z3151 127),Z6456,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4356,Z7747,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1896,(R (R (R Z5226 u26 26) u90 90) u102 102),Z1896,Z1896⟩,⟨(R u49 Z2551 49),(R Z5815 u102 102),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3296 127),Z6640,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3417,Z6901,(R u65 Z20 65)⟩,⟨Z922,(R (R Z4406 u26 26) u90 90),Z7802,Z922⟩,⟨(R Z1950 u54 54),(R Z5282 u102 102),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u113 Z2633 113),Z5844,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3635,Z7081,(R u65 Z238 65)⟩,⟨Z1110,Z4680,Z1110,Z1110⟩,⟨Z2135,Z5395,Z2135,Z2135⟩,⟨(R u127 Z2841 127),Z6131,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z498,Z3765,Z7258,Z498⟩,⟨(R u96 Z1426 96),(R (R Z4978 u26 26) u90 90),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2300,(R (R (R Z5544 u26 26) u90 90) u100 100),Z2300,Z2300⟩,⟨(R u63 Z3037 63),Z6319,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z691,(R (R Z4134 u26 26) u90 90),(R Z7532 u88 88),Z691⟩,⟨Z1733,(R Z5153 u100 100),Z1733,Z1733⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5761 u100 100),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u118 Z3212 118),Z6511,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3462,Z6936,(R u1 Z41 1)⟩,⟨Z972,Z4440,Z972,Z972⟩,⟨Z2024,Z5307,Z2024,Z2024⟩,⟨Z2667,Z5871,Z2667,Z2667⟩⟩,⟨⟨(R Z298 u102 102),Z3661,Z7138,(R Z298 u102 102)⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z4907 u26 26) u90 90),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2168,(R (R Z5418 u26 26) u90 90),Z2168,Z2168⟩,⟨(R u118 Z2886 118),Z6172,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u79 Z544 79),Z3831,(R Z7317 u88 88),(R u79 Z544 79)⟩,⟨Z1480,(R Z5028 u102 102),Z1480,Z1480⟩,⟨Z2343,(R (R Z5560 u26 26) u90 90),Z2343,Z2343⟩,⟨(R Z3094 u44 44),(R Z6368 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z717,Z4202,(R Z7565 u88 88),Z717⟩,⟨Z1786,Z5180,Z1786,Z1786⟩,⟨(R u49 Z2510 49),(R Z5783 u100 100),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3238 63),Z6560,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3517,Z6992,(R u1 Z100 1)⟩,⟨(R u68 Z1010 68),(R Z4566 u100 100),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2051,(R (R Z5333 u26 26) u90 90),Z2051,Z2051⟩,⟨(R u49 Z2712 49),(R Z6048 u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u72 (R u68 Z386 68) 72),Z3691,Z7178,(R u72 (R u68 Z386 68) 72)⟩,⟨Z1274,Z4935,Z1274,Z1274⟩,⟨Z2189,(R Z5470 u100 100),Z2189,Z2189⟩,⟨(R u113 Z2946 113),Z6208,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u108 Z595 108),Z3875,Z7392,(R u108 Z595 108)⟩,⟨(R u96 Z1528 96),(R Z5063 u100 100),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2360,(R (R Z5578 u26 26) u90 90),Z2360,Z2360⟩,⟨Z3115,Z6416,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z741 15),Z4302,Z7694,(R u15 Z741 15)⟩,⟨(R (R Z1840 u4 4) u44 44),Z5205,(R (R Z1840 u4 4) u44 44),(R (R Z1840 u4 4) u44 44)⟩,⟨(R u113 Z2534 113),(R Z5803 u102 102),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3264,Z6604,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z178 68) 72),Z3575,Z7021,(R u72 (R u68 Z178 68) 72)⟩,⟨Z1074,(R Z4612 u102 102),Z1074,Z1074⟩,⟨Z2107,(R Z5378 u100 100),Z2107,Z2107⟩,⟨(R u118 Z2792 118),Z6080,(R u118 Z2792 118),(R u118 Z2792 118)⟩⟩,⟨⟨(R u65 Z450 65),Z3735,(R Z7207 u88 88),(R u65 Z450 65)⟩,⟨Z1381,Z4958,Z1381,Z1381⟩,⟨(R u108 Z2271 108),(R (R Z5516 u26 26) u90 90),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z2990 u26 26),Z6267,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4067 u26 26) u90 90),Z7485,(R u79 Z648 79)⟩,⟨(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),(R (R (R Z5105 u26 26) u90 90) u100 100),(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96)⟩,⟨Z2384,Z5643,Z2384,Z2384⟩,⟨(R u127 Z3162 127),Z6464,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4374 u26 26) u90 90),Z7755,(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1918 u102 102),(R (R Z5230 u26 26) u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2571 113),Z5819,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 (R u96 Z3300 96) 127),Z6652,(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3433,Z6907,(R u65 Z24 65)⟩,⟨Z941,(R (R Z4410 u26 26) u90 90),Z7814,Z941⟩,⟨Z1998,Z5288,Z1998,Z1998⟩,⟨Z2645,Z5854,Z2645,Z2645⟩⟩,⟨⟨Z256,Z3642,(R Z7091 u88 88),Z256⟩,⟨(R u118 Z1120 118),Z4698,(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨Z2143,Z5401,Z2143,Z2143⟩,⟨(R u127 Z2850 127),Z6139,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z509 u90 90),Z3774,Z7269,(R Z509 u90 90)⟩,⟨(R u96 Z1437 96),(R (R Z5012 u100 100) u102 102),(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨Z2319,(R (R (R Z5548 u26 26) u90 90) u100 100),Z2319,Z2319⟩,⟨(R u127 Z3051 127),Z6328,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z695,Z4144,(R Z7540 u88 88),Z695⟩,⟨Z1737,(R Z5160 u102 102),Z1737,Z1737⟩,⟨Z2454,(R Z5767 u100 100),Z2454,Z2454⟩,⟨(R u118 Z3218 118),Z6524,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3467,(R Z6947 u88 88),(R u1 Z45 1)⟩,⟨Z979,Z4456,Z979,Z979⟩,⟨Z2029,Z5312,Z2029,Z2029⟩,⟨Z2671,(R Z5898 u88 88),Z2671,Z2671⟩⟩,⟨⟨(R u15 Z318 15),Z3670,Z7151,(R u15 Z318 15)⟩,⟨Z1186,Z4918,Z1186,Z1186⟩,⟨Z2172,(R (R Z5423 u26 26) u90 90),Z2172,Z2172⟩,⟨(R u118 Z2897 118),(R Z6180 u88 88),(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨(R u79 Z555 79),Z3848,Z7354,(R u79 Z555 79)⟩,⟨Z1490,Z5032,Z1490,Z1490⟩,⟨Z2348,(R (R Z5564 u26 26) u90 90),Z2348,Z2348⟩,⟨(R u108 Z3100 108),(R Z6375 u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z721 u80 80),Z4242,Z7645,(R Z721 u80 80)⟩,⟨Z1808,Z5187,Z1808,Z1808⟩,⟨(R u49 Z2518 49),(R Z5790 u102 102),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3247 63),Z6572,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3540,Z6997,(R u1 Z104 1)⟩,⟨Z1023,(R Z4576 u100 100),Z1023,Z1023⟩,⟨(R Z2055 u8 8),(R (R Z5337 u26 26) u90 90),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6056,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u1 Z408 1),Z3699,Z7187,(R u1 Z408 1)⟩,⟨(R Z1283 u90 90),Z4939,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2212 u44 44),(R Z5476 u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u113 Z2955 113),Z6220,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z3879,(R Z7400 u88 88),(R u108 (R u68 Z606 68) 108)⟩,⟨Z1536,Z5070,Z1536,Z1536⟩,⟨Z2364,(R (R Z5582 u26 26) u90 90),Z2364,Z2364⟩,⟨Z3124,Z6424,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4316 u26 26) u90 90),Z7711,(R u79 Z751 79)⟩,⟨Z1873,Z5209,Z1873,Z1873⟩,⟨(R u113 Z2538 113),(R Z5807 u102 102),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3269 63),Z6616,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z194,Z3585,(R Z7039 u88 88),Z194⟩,⟨Z1078,Z4632,Z1078,Z1078⟩,⟨Z2112,(R Z5382 u102 102),Z2112,Z2112⟩,⟨(R u118 Z2801 118),Z6092,(R u118 Z2801 118),(R u118 Z2801 118)⟩⟩,⟨⟨Z460,Z3742,(R Z7212 u88 88),Z460⟩,⟨(R Z1389 u95 95),Z4965,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u108 Z2278 108),(R (R Z5520 u26 26) u90 90),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3002,Z6280,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z659 79),(R Z4086 u102 102),(R Z7505 u88 88),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5109 u26 26) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2393,(R Z5675 u102 102),Z2393,Z2393⟩,⟨(R u127 Z3166 127),Z6479,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z877,(R (R (R Z4387 u26 26) u90 90) u102 102),Z7765,Z877⟩,⟨Z1923,(R (R Z5234 u26 26) u90 90),Z1923,Z1923⟩,⟨(R u113 Z2575 113),Z5826,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3323,Z6664,Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3372,Z6699,(R u1 Z5 1)⟩,⟨(R Z889 u26 26),(R (R Z4393 u26 26) u90 90),Z7779,(R Z889 u26 26)⟩,⟨Z1931,(R Z5272 u100 100),Z1931,Z1931⟩,⟨(R u49 Z2598 49),Z5832,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3595,Z7050,(R u65 Z221 65)⟩,⟨Z1087,Z4658,Z1087,Z1087⟩,⟨Z2122,(R Z5387 u102 102),Z2122,Z2122⟩,⟨Z2806,Z6108,Z2806,Z2806⟩⟩,⟨⟨(R Z482 u26 26),Z3758,Z7248,(R Z482 u26 26)⟩,⟨Z1402,(R (R Z4971 u26 26) u90 90),Z1402,Z1402⟩,⟨(R u108 (R Z2289 u100 100) 108),(R (R Z5526 u26 26) u90 90),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R Z3014 u90 90),(R Z6296 u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z678,Z4096,(R Z7523 u88 88),Z678⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5114 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2399 u102 102),(R (R Z5754 u100 100) u102 102),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3200,Z6492,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3451,Z6914,(R u65 Z29 65)⟩,⟨Z964,(R (R Z4415 u26 26) u90 90),Z7839,Z964⟩,⟨Z2007,Z5294,Z2007,Z2007⟩,⟨Z2657,Z5860,Z2657,Z2657⟩⟩,⟨⟨Z272,Z3651,Z7117,Z272⟩,⟨Z1130,Z4716,Z1130,Z1130⟩,⟨Z2154,Z5410,Z2154,Z2154⟩,⟨Z2878,Z6148,Z2878,Z2878⟩⟩,⟨⟨(R u15 Z517 15),Z3800,Z7291,(R u15 Z517 15)⟩,⟨Z1452,(R Z5020 u100 100),Z1452,Z1452⟩,⟨Z2330,(R (R (R Z5553 u26 26) u90 90) u102 102),Z2330,Z2330⟩,⟨(R u127 Z3063 127),Z6347,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z704,Z4169,(R Z7548 u88 88),Z704⟩,⟨Z1765,Z5166,Z1765,Z1765⟩,⟨Z2478,(R Z5774 u100 100),Z2478,Z2478⟩,⟨(R u118 Z3223 118),Z6543,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3495,(R Z6952 u88 88),(R u65 Z66 65)⟩,⟨(R Z994 u4 4),Z4500,(R Z994 u4 4),(R Z994 u4 4)⟩,⟨Z2035,Z5323,Z2035,Z2035⟩,⟨(R Z2694 u100 100),Z6032,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z3682,Z7162,(R u79 (R u72 Z335 72) 79)⟩,⟨(R (R Z1207 u8 8) u32 32),(R Z4927 u100 100),(R (R Z1207 u8 8) u32 32),(R (R Z1207 u8 8) u32 32)⟩,⟨(R u108 Z2177 108),(R (R Z5428 u26 26) u90 90),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u49 Z2917 49),Z6195,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z3860,Z7363,(R (R Z587 u4 4) u44 44)⟩,⟨(R Z1499 u95 95),Z5047,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2353,(R (R Z5571 u26 26) u90 90),Z2353,Z2353⟩,⟨Z3108,(R Z6388 u88 88),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z729 15),(R Z4274 u100 100),Z7657,(R u15 Z729 15)⟩,⟨(R Z1815 u100 100),Z5195,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2527 113),(R Z5795 u102 102),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3253 127),Z6587,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3548,Z7010,(R u65 Z126 65)⟩,⟨Z1051,(R Z4596 u102 102),Z1051,Z1051⟩,⟨(R (R Z2077 u100 100) u102 102),Z5348,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u113 Z2743 113),Z6067,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3716,Z7195,(R u65 Z434 65)⟩,⟨Z1343,Z4948,Z1343,Z1343⟩,⟨(R u108 Z2223 108),Z5504,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2966,(R Z6240 u88 88),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z620 15),Z3885,Z7446,(R u15 Z620 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5083,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2369,(R (R Z5608 u100 100) u102 102),Z2369,Z2369⟩,⟨(R u63 Z3137 63),Z6447,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4340,Z7742,(R u15 Z762 15)⟩,⟨Z1892,(R (R Z5222 u26 26) u90 90),Z1892,Z1892⟩,⟨(R u49 Z2545 49),(R Z5812 u102 102),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3293 127),Z6631,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3378,(R Z6887 u88 88),(R u1 Z12 1)⟩,⟨(R Z914 u90 90),(R (R Z4400 u26 26) u90 90),Z7797,(R Z914 u90 90)⟩,⟨Z1939,(R Z5277 u102 102),Z1939,Z1939⟩,⟨(R u113 Z2623 113),Z5839,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3620,Z7065,(R u65 Z232 65)⟩,⟨(R Z1100 u54 54),Z4672,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2131,Z5391,Z2131,Z2131⟩,⟨(R u127 Z2834 127),Z6120,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z486,Z3762,Z7253,Z486⟩,⟨(R Z1418 u26 26),(R (R Z4975 u26 26) u90 90),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u108 (R Z2293 u100 100) 108),(R (R Z5530 u26 26) u90 90),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u63 Z3019 63),Z6312,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z688,Z4120,(R Z7528 u88 88),Z688⟩,⟨Z1725,(R (R Z5148 u100 100) u102 102),Z1725,Z1725⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5758 u100 100) u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3209,Z6503,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3456,Z6929,(R u65 Z34 65)⟩,⟨Z969,(R Z4430 u100 100),Z969,Z969⟩,⟨Z2015,Z5300,Z2015,Z2015⟩,⟨Z2664,Z5868,Z2664,Z2664⟩⟩,⟨⟨(R u72 Z284 72),Z3656,Z7133,(R u72 Z284 72)⟩,⟨Z1168,Z4730,Z1168,Z1168⟩,⟨(R u108 Z2164 108),Z5414,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z2883 u54 54),Z6160,(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨(R u15 Z531 15),Z3828,(R Z7311 u88 88),(R u15 Z531 15)⟩,⟨Z1473,(R Z5024 u102 102),Z1473,Z1473⟩,⟨Z2340,(R (R (R Z5557 u26 26) u90 90) u102 102),Z2340,Z2340⟩,⟨Z3082,(R Z6363 u88 88),Z3082,Z3082⟩⟩,⟨⟨Z714,Z4190,(R Z7556 u88 88),Z714⟩,⟨Z1774,Z5174,Z1774,Z1774⟩,⟨(R u108 Z2497 108),(R Z5779 u100 100),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u63 Z3234 63),Z6555,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3506,Z6972,(R u65 Z70 65)⟩,⟨(R u68 Z1004 68),(R Z4560 u100 100),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2042,(R (R (R Z5330 u26 26) u90 90) u100 100),Z2042,Z2042⟩,⟨(R Z2698 u100 100),Z6040,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u79 Z344 79),Z3688,Z7173,(R u79 Z344 79)⟩,⟨(R Z1259 u26 26),Z4931,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2181,Z5441,Z2181,Z2181⟩,⟨(R u49 Z2932 49),Z6203,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z3868,Z7380,(R (R Z591 u4 4) u44 44)⟩,⟨Z1520,Z5057,Z1520,Z1520⟩,⟨Z2357,(R (R Z5575 u26 26) u90 90),Z2357,Z2357⟩,⟨Z3112,(R Z6400 u88 88),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z734 15),Z4296,Z7688,(R u15 Z734 15)⟩,⟨Z1824,Z5201,Z1824,Z1824⟩,⟨(R u113 Z2531 113),(R Z5799 u102 102),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3258 127),Z6599,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3560,Z7016,(R u65 Z130 65)⟩,⟨Z1070,(R Z4606 u102 102),Z1070,Z1070⟩,⟨Z2096,(R (R Z5373 u100 100) u102 102),Z2096,Z2096⟩,⟨(R u118 Z2783 118),Z6075,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R u65 Z446 65),Z3722,(R Z7204 u88 88),(R u65 Z446 65)⟩,⟨Z1369,Z4953,Z1369,Z1369⟩,⟨Z2230,(R (R Z5513 u26 26) u90 90),Z2230,Z2230⟩,⟨(R Z2987 u26 26),Z6256,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z645 79),Z4062,Z7470,(R u79 Z645 79)⟩,⟨(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),(R Z5093 u102 102),(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96)⟩,⟨Z2378,(R Z5615 u100 100),Z2378,Z2378⟩,⟨(R u127 Z3152 127),Z6459,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4360,Z7750,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1897,(R (R Z5227 u26 26) u90 90),Z1897,Z1897⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z5816 u102 102),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z6643,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3418,(R Z6903 u88 88),(R u65 Z21 65)⟩,⟨Z935,(R (R Z4407 u26 26) u90 90),Z7804,Z935⟩,⟨Z1977,(R Z5283 u102 102),Z1977,Z1977⟩,⟨(R u113 Z2634 113),Z5847,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3637,(R Z7085 u88 88),(R u65 Z239 65)⟩,⟨(R u118 Z1111 118),Z4684,(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨Z2136,Z5396,Z2136,Z2136⟩,⟨(R u127 Z2846 127),Z6132,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z506 u90 90),Z3767,Z7262,(R Z506 u90 90)⟩,⟨(R u96 Z1427 96),(R Z4981 u100 100),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2301,(R (R (R Z5545 u26 26) u90 90) u100 100),Z2301,Z2301⟩,⟨(R u127 Z3045 127),Z6320,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z692,(R (R Z4135 u26 26) u90 90),(R Z7535 u88 88),Z692⟩,⟨Z1734,(R Z5157 u102 102),Z1734,Z1734⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5762 u100 100),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u118 Z3214 118),Z6512,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3463,Z6937,(R u1 Z42 1)⟩,⟨Z974,Z4442,Z974,Z974⟩,⟨Z2025,Z5308,Z2025,Z2025⟩,⟨Z2668,Z5872,Z2668,Z2668⟩⟩,⟨⟨Z300,Z3663,Z7144,Z300⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z4912 u102 102),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2169,(R (R Z5419 u26 26) u90 90),Z2169,Z2169⟩,⟨(R u118 Z2888 118),Z6176,(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨(R u79 Z545 79),Z3832,Z7329,(R u79 Z545 79)⟩,⟨Z1481,Z5029,Z1481,Z1481⟩,⟨Z2344,(R (R Z5561 u26 26) u90 90),Z2344,Z2344⟩,⟨(R Z3096 u44 44),(R Z6371 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4214 u100 100),Z7629,(R Z718 u80 80)⟩,⟨Z1788,Z5183,Z1788,Z1788⟩,⟨(R u49 Z2511 49),(R Z5784 u100 100),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3239 63),Z6567,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3525,Z6993,(R u1 Z101 1)⟩,⟨(R u68 Z1012 68),(R Z4568 u100 100),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2052 u8 8),(R (R Z5334 u26 26) u90 90),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u49 Z2717 49),Z6051,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u72 (R u68 Z392 68) 72),Z3694,Z7180,(R u72 (R u68 Z392 68) 72)⟩,⟨Z1277,Z4936,Z1277,Z1277⟩,⟨Z2203,(R Z5471 u100 100),Z2203,Z2203⟩,⟨(R u113 Z2947 113),Z6211,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u68 Z599 68),Z3876,Z7394,(R u68 Z599 68)⟩,⟨(R u96 Z1529 96),(R Z5064 u102 102),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨Z2361,(R (R Z5579 u26 26) u90 90),Z2361,Z2361⟩,⟨(R u108 Z3116 108),Z6419,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4313 u26 26) u90 90),Z7698,(R u79 Z747 79)⟩,⟨(R (R Z1843 u4 4) u44 44),Z5206,(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,⟨(R u113 Z2535 113),(R Z5804 u102 102),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3265 63),Z6607,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z179 68) 72),Z3578,Z7031,(R u72 (R u68 Z179 68) 72)⟩,⟨Z1075,(R Z4620 u102 102),Z1075,Z1075⟩,⟨Z2108,(R Z5379 u100 100),Z2108,Z2108⟩,⟨(R u118 Z2794 118),Z6087,(R u118 Z2794 118),(R u118 Z2794 118)⟩⟩,⟨⟨(R u65 Z452 65),Z3737,(R Z7208 u88 88),(R u65 Z452 65)⟩,⟨Z1382,Z4962,Z1382,Z1382⟩,⟨(R u108 Z2272 108),(R (R Z5517 u26 26) u90 90),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R Z2991 u26 26),Z6268,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4068 u26 26) u90 90),(R Z7491 u88 88),(R u79 Z656 79)⟩,⟨(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),(R (R (R Z5106 u26 26) u90 90) u102 102),(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96)⟩,⟨Z2386,Z5648,Z2386,Z2386⟩,⟨(R u127 Z3163 127),Z6467,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4376 u26 26) u90 90),Z7756,(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1919 u102 102),(R (R Z5231 u26 26) u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z5823,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3317,Z6659,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3434,Z6908,(R u65 Z25 65)⟩,⟨Z948,(R (R Z4411 u26 26) u90 90),Z7820,Z948⟩,⟨Z2001,Z5289,Z2001,Z2001⟩,⟨Z2647,Z5855,Z2647,Z2647⟩⟩,⟨⟨Z267,Z3644,(R Z7092 u88 88),Z267⟩,⟨(R u118 Z1121 118),Z4700,(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨Z2144,Z5404,Z2144,Z2144⟩,⟨(R u127 Z2852 127),Z6140,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z510 u90 90),Z3793,Z7275,(R Z510 u90 90)⟩,⟨(R u96 Z1438 96),(R Z5013 u100 100),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2326,(R (R (R Z5549 u26 26) u90 90) u100 100),Z2326,Z2326⟩,⟨(R u127 Z3056 127),Z6335,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z696,(R Z4150 u100 100),(R Z7542 u88 88),Z696⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5161 u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2470,(R Z5768 u100 100),Z2470,Z2470⟩,⟨Z3219,Z6535,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3488,(R Z6948 u88 88),(R u68 (R u65 Z62 65) 68)⟩,⟨Z981,Z4468,Z981,Z981⟩,⟨Z2030,(R (R Z5313 u26 26) u90 90),Z2030,Z2030⟩,⟨Z2680,Z5922,Z2680,Z2680⟩⟩,⟨⟨(R u15 Z320 15),Z3672,Z7155,(R u15 Z320 15)⟩,⟨Z1189,Z4920,Z1189,Z1189⟩,⟨(R u108 Z2173 108),(R (R Z5424 u26 26) u90 90),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u118 Z2899 118),Z6184,(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨(R u79 Z556 79),Z3849,Z7355,(R u79 Z556 79)⟩,⟨Z1493,Z5033,Z1493,Z1493⟩,⟨Z2349,(R (R Z5565 u26 26) u90 90),Z2349,Z2349⟩,⟨Z3101,(R Z6376 u88 88),Z3101,Z3101⟩⟩,⟨⟨(R Z723 u80 80),Z4246,Z7646,(R Z723 u80 80)⟩,⟨Z1809,Z5188,Z1809,Z1809⟩,⟨(R u49 Z2520 49),(R Z5791 u102 102),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3248 127),Z6575,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3542,Z6998,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1025,(R Z4578 u100 100),Z1025,Z1025⟩,⟨Z2064,(R (R Z5338 u26 26) u90 90),Z2064,Z2064⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6059,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u1 Z414 1),Z3701,Z7190,(R u1 Z414 1)⟩,⟨(R Z1285 u90 90),(R Z4942 u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2214 u44 44),(R Z5477 u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u113 Z2956 113),Z6223,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u108 Z607 108),Z3880,(R Z7401 u88 88),(R u108 Z607 108)⟩,⟨(R u96 Z1540 96),Z5071,(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨Z2365,(R (R Z5583 u26 26) u90 90),Z2365,Z2365⟩,⟨(R u63 Z3125 63),Z6428,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4318,Z7715,(R u79 Z753 79)⟩,⟨Z1874,(R Z5212 u100 100),Z1874,Z1874⟩,⟨(R u113 Z2540 113),(R Z5808 u102 102),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3270 63),Z6619,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3586,Z7043,(R u1 Z200 1)⟩,⟨Z1079,Z4634,Z1079,Z1079⟩,⟨Z2113,(R Z5383 u102 102),Z2113,Z2113⟩,⟨(R u118 (R Z2802 u102 102) 118),Z6099,(R u118 (R Z2802 u102 102) 118),(R u118 (R Z2802 u102 102) 118)⟩⟩,⟨⟨Z470,Z3745,(R Z7214 u88 88),Z470⟩,⟨(R Z1390 u95 95),(R (R Z4966 u26 26) u90 90),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u108 Z2280 108),(R (R (R Z5522 u26 26) u90 90) u100 100),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3003,Z6284,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z660 79),(R Z4088 u102 102),(R Z7509 u88 88),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5110 u26 26) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2395 u102 102),(R Z5676 u102 102),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3175,Z6480,Z3175,Z3175⟩⟩,⟨⟨(R Z885 u26 26),(R (R (R Z4388 u26 26) u90 90) u102 102),Z7767,(R Z885 u26 26)⟩,⟨Z1925,Z5246,Z1925,Z1925⟩,⟨(R u113 Z2576 113),Z5827,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3324,Z6671,Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3373,Z6700,(R u1 Z7 1)⟩,⟨(R Z911 u90 90),(R (R Z4395 u26 26) u90 90),Z7781,(R Z911 u90 90)⟩,⟨Z1933,(R Z5273 u100 100),Z1933,Z1933⟩,⟨(R u49 Z2610 49),Z5834,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3596,Z7052,(R u65 Z225 65)⟩,⟨Z1088,Z4660,Z1088,Z1088⟩,⟨Z2125,(R Z5388 u102 102),Z2125,Z2125⟩,⟨(R u63 Z2814 63),Z6112,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z483 u26 26),Z3759,Z7249,(R Z483 u26 26)⟩,⟨Z1403,(R (R Z4972 u26 26) u90 90),Z1403,Z1403⟩,⟨(R u108 (R Z2290 u100 100) 108),(R (R Z5527 u26 26) u90 90),(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨(R Z3015 u90 90),Z6300,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z683,Z4104,(R Z7524 u88 88),Z683⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5120,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2400 u102 102),(R (R Z5755 u100 100) u102 102),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R Z3201 u54 54),Z6495,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3452,(R Z6918 u88 88),(R u65 Z30 65)⟩,⟨Z965,(R (R Z4416 u26 26) u90 90),Z7841,Z965⟩,⟨Z2009,Z5295,Z2009,Z2009⟩,⟨Z2658,Z5863,Z2658,Z2658⟩⟩,⟨⟨(R u72 Z275 72),Z3652,Z7129,(R u72 Z275 72)⟩,⟨Z1153,Z4718,Z1153,Z1153⟩,⟨Z2155,Z5411,Z2155,Z2155⟩,⟨(R Z2880 u54 54),Z6155,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u15 Z518 15),Z3823,(R Z7293 u88 88),(R u15 Z518 15)⟩,⟨Z1456,(R Z5021 u102 102),Z1456,Z1456⟩,⟨Z2331,(R (R (R Z5554 u26 26) u90 90) u102 102),Z2331,Z2331⟩,⟨Z3068,(R Z6352 u88 88),Z3068,Z3068⟩⟩,⟨⟨Z705,Z4172,(R Z7549 u88 88),Z705⟩,⟨Z1770,Z5167,Z1770,Z1770⟩,⟨(R Z2479 u44 44),(R Z5775 u100 100),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3226,Z6544,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3496,(R Z6955 u88 88),(R u65 Z67 65)⟩,⟨(R Z996 u4 4),Z4512,(R Z996 u4 4),(R Z996 u4 4)⟩,⟨Z2036,Z5325,Z2036,Z2036⟩,⟨Z2695,Z6035,Z2695,Z2695⟩⟩,⟨⟨(R u79 Z340 79),Z3683,Z7167,(R u79 Z340 79)⟩,⟨(R (R Z1208 u8 8) u32 32),(R Z4928 u102 102),(R (R Z1208 u8 8) u32 32),(R (R Z1208 u8 8) u32 32)⟩,⟨(R u108 Z2178 108),(R (R Z5429 u26 26) u90 90),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u49 Z2920 49),Z6196,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z588 u44 44),Z3861,Z7367,(R Z588 u44 44)⟩,⟨Z1500,Z5050,Z1500,Z1500⟩,⟨Z2354,(R (R Z5572 u26 26) u90 90),Z2354,Z2354⟩,⟨(R u108 Z3109 108),(R Z6391 u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4276 u100 100),Z7660,(R u15 Z730 15)⟩,⟨Z1817,(R Z5198 u100 100),Z1817,Z1817⟩,⟨(R u113 Z2528 113),(R Z5796 u102 102),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3254 127),Z6588,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3551,Z7012,(R u65 Z127 65)⟩,⟨Z1052,(R Z4600 u102 102),Z1052,Z1052⟩,⟨Z2083,Z5349,Z2083,Z2083⟩,⟨(R u113 Z2744 113),Z6068,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3718,Z7199,(R u65 Z437 65)⟩,⟨Z1364,Z4949,Z1364,Z1364⟩,⟨(R u108 Z2224 108),(R (R Z5509 u26 26) u90 90),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2976,Z6244,Z2976,Z2976⟩⟩,⟨⟨(R u15 Z621 15),Z3886,Z7454,(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5084,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2370,(R Z5609 u100 100),Z2370,Z2370⟩,⟨(R u63 Z3139 63),Z6448,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z765 15),Z4348,Z7744,(R u15 Z765 15)⟩,⟨Z1893,(R (R Z5223 u26 26) u90 90),Z1893,Z1893⟩,⟨(R u49 Z2549 49),(R Z5813 u102 102),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 (R u96 Z3294 96) 127),Z6632,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3380,Z6891,(R u1 Z18 1)⟩,⟨(R Z915 u90 90),(R (R Z4404 u26 26) u90 90),Z7799,(R Z915 u90 90)⟩,⟨Z1942,(R Z5278 u102 102),Z1942,Z1942⟩,⟨(R u113 Z2624 113),Z5840,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3632,Z7067,(R u65 Z233 65)⟩,⟨Z1108,Z4676,Z1108,Z1108⟩,⟨Z2133,Z5392,Z2133,Z2133⟩,⟨(R u127 Z2837 127),Z6124,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z492,Z3763,Z7254,Z492⟩,⟨(R (R Z1420 u26 26) u32 32),(R (R Z4976 u26 26) u90 90),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R u108 (R Z2294 u100 100) 108),(R (R (R (R Z5542 u26 26) u90 90) u100 100) u102 102),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨(R u63 Z3024 63),Z6315,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z689,Z4132,(R Z7530 u88 88),Z689⟩,⟨Z1729,(R Z5151 u100 100),Z1729,Z1729⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5759 u100 100) u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3210,Z6504,Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z35,Z3458,Z6934,Z35⟩,⟨Z970,(R Z4432 u100 100),Z970,Z970⟩,⟨Z2016,Z5302,Z2016,Z2016⟩,⟨Z2665,Z5869,Z2665,Z2665⟩⟩,⟨⟨(R u72 Z285 72),Z3658,Z7134,(R u72 Z285 72)⟩,⟨(R (R Z1176 u88 88) u95 95),Z4904,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u108 Z2165 108),Z5415,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2884,Z6167,Z2884,Z2884⟩⟩,⟨⟨(R u79 Z539 79),Z3829,(R Z7312 u88 88),(R u79 Z539 79)⟩,⟨Z1478,(R Z5025 u102 102),Z1478,Z1478⟩,⟨Z2341,(R (R (R Z5558 u26 26) u90 90) u102 102),Z2341,Z2341⟩,⟨Z3086,(R Z6364 u88 88),Z3086,Z3086⟩⟩,⟨⟨Z715,Z4194,(R Z7561 u88 88),Z715⟩,⟨Z1783,Z5178,Z1783,Z1783⟩,⟨(R Z2504 u80 80),(R Z5781 u100 100),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨(R u63 Z3235 63),Z6556,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3512,Z6974,(R u65 Z71 65)⟩,⟨Z1005,(R Z4562 u100 100),Z1005,Z1005⟩,⟨Z2044,(R (R (R Z5331 u26 26) u90 90) u102 102),Z2044,Z2044⟩,⟨(R Z2699 u100 100),Z6043,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u79 Z346 79),Z3689,(R Z7174 u88 88),(R u79 Z346 79)⟩,⟨(R Z1260 u26 26),Z4932,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2182,(R (R Z5464 u100 100) u102 102),Z2182,Z2182⟩,⟨(R u113 Z2940 113),Z6204,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u68 Z593 68),Z3873,Z7382,(R u68 Z593 68)⟩,⟨(R (R Z1522 u26 26) u32 32),Z5058,(R (R Z1522 u26 26) u32 32),(R (R Z1522 u26 26) u32 32)⟩,⟨Z2358,(R (R Z5576 u26 26) u90 90),Z2358,Z2358⟩,⟨(R u108 Z3113 108),Z6411,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z735 15),Z4298,Z7689,(R u15 Z735 15)⟩,⟨Z1830,Z5202,Z1830,Z1830⟩,⟨(R u113 Z2532 113),(R Z5801 u102 102),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3260 127),Z6600,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z172 68) 72),Z3561,Z7018,(R u72 (R u68 Z172 68) 72)⟩,⟨Z1071,(R Z4608 u102 102),Z1071,Z1071⟩,⟨Z2104,(R Z5375 u100 100),Z2104,Z2104⟩,⟨(R u118 Z2788 118),Z6076,(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨(R u65 Z447 65),Z3724,(R Z7205 u88 88),(R u65 Z447 65)⟩,⟨Z1375,(R Z4956 u100 100),Z1375,Z1375⟩,⟨Z2241,(R (R Z5514 u26 26) u90 90),Z2241,Z2241⟩,⟨(R Z2988 u26 26),Z6260,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z646 79),Z4064,Z7471,(R u79 Z646 79)⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),Z5098,(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨Z2380,(R Z5621 u102 102),Z2380,Z2380⟩,⟨(R u127 Z3153 127),Z6460,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4370 u26 26) u90 90),Z7751,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1911,(R (R Z5228 u26 26) u90 90),Z1911,Z1911⟩,⟨(R u113 Z2569 113),Z5817,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3298 127),Z6644,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3420,Z6905,(R u65 Z22 65)⟩,⟨Z939,(R (R Z4408 u26 26) u90 90),Z7807,Z939⟩,⟨Z1978,(R Z5284 u102 102),Z1978,Z1978⟩,⟨(R u113 Z2635 113),Z5848,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z244,Z3639,(R Z7088 u88 88),Z244⟩,⟨(R u118 Z1112 118),Z4692,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2141,Z5399,Z2141,Z2141⟩,⟨(R u127 Z2847 127),Z6135,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z507,Z3771,Z7265,Z507⟩,⟨Z1429,Z4988,Z1429,Z1429⟩,⟨Z2303,(R (R (R Z5546 u26 26) u90 90) u100 100),Z2303,Z2303⟩,⟨(R u127 Z3049 127),Z6323,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z693,(R (R Z4136 u26 26) u90 90),(R Z7536 u88 88),Z693⟩,⟨Z1735,(R Z5158 u102 102),Z1735,Z1735⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5763 u100 100),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3215,Z6519,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3464,Z6939,(R u1 Z43 1)⟩,⟨Z975,Z4448,Z975,Z975⟩,⟨Z2027,Z5309,Z2027,Z2027⟩,⟨Z2669,Z5882,Z2669,Z2669⟩⟩,⟨⟨(R u15 Z315 15),Z3665,Z7146,(R u15 Z315 15)⟩,⟨(R Z1181 u95 95),Z4913,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2170,(R (R (R Z5421 u26 26) u90 90) u100 100),Z2170,Z2170⟩,⟨Z2891,(R Z6177 u88 88),Z2891,Z2891⟩⟩,⟨⟨(R u79 Z550 79),Z3842,Z7336,(R u79 Z550 79)⟩,⟨Z1482,Z5030,Z1482,Z1482⟩,⟨Z2345,(R (R Z5562 u26 26) u90 90),Z2345,Z2345⟩,⟨(R Z3097 u44 44),(R Z6372 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z719 u80 80),Z4232,Z7643,(R Z719 u80 80)⟩,⟨Z1789,Z5184,Z1789,Z1789⟩,⟨(R u49 Z2514 49),(R Z5785 u100 100),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3241 63),Z6568,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3528,Z6994,(R u1 Z102 1)⟩,⟨(R u68 Z1016 68),(R Z4572 u100 100),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2053 u8 8),(R (R Z5335 u26 26) u90 90),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u49 Z2719 49),Z6052,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z3696,Z7181,(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1280,Z4937,Z1280,Z1280⟩,⟨(R Z2210 u44 44),(R Z5473 u102 102),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u113 Z2952 113),Z6212,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z3877,Z7396,(R u108 (R u68 Z600 68) 108)⟩,⟨(R u96 Z1530 96),Z5068,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2362,(R (R Z5580 u26 26) u90 90),Z2362,Z2362⟩,⟨(R u108 Z3117 108),Z6420,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4314 u26 26) u90 90),Z7702,(R u79 Z748 79)⟩,⟨(R (R Z1844 u4 4) u44 44),Z5207,(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨(R u113 Z2536 113),(R Z5805 u102 102),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3266 63),Z6608,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z184 68) 72),Z3579,Z7033,(R u72 (R u68 Z184 68) 72)⟩,⟨Z1076,Z4624,Z1076,Z1076⟩,⟨Z2109,(R Z5380 u100 100),Z2109,Z2109⟩,⟨(R u118 Z2797 118),Z6088,(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨Z455,Z3738,(R Z7209 u88 88),Z455⟩,⟨Z1387,Z4963,Z1387,Z1387⟩,⟨(R u108 Z2274 108),(R (R Z5518 u26 26) u90 90),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2992,Z6272,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z657 79),(R Z4082 u100 100),(R Z7494 u88 88),(R u79 Z657 79)⟩,⟨Z1659,(R (R Z5107 u26 26) u90 90),Z1659,Z1659⟩,⟨Z2387,Z5652,Z2387,Z2387⟩,⟨(R u127 Z3164 127),Z6468,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4382 u26 26) u90 90) u100 100),Z7758,(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1920 u102 102),(R (R Z5232 u26 26) u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z5824,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3318,Z6660,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3436,Z6909,(R u65 Z26 65)⟩,⟨Z950,(R (R Z4412 u26 26) u90 90),Z7822,Z950⟩,⟨Z2002,Z5290,Z2002,Z2002⟩,⟨Z2653,Z5856,Z2653,Z2653⟩⟩,⟨⟨(R Z268 u8 8),Z3645,(R Z7094 u88 88),(R Z268 u8 8)⟩,⟨(R u118 Z1122 118),Z4708,(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨Z2145,Z5406,Z2145,Z2145⟩,⟨Z2855,Z6143,Z2855,Z2855⟩⟩,⟨⟨(R Z511 u90 90),Z3794,Z7277,(R Z511 u90 90)⟩,⟨(R u96 Z1439 96),(R Z5015 u100 100),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2327,(R (R (R Z5550 u26 26) u90 90) u100 100),Z2327,Z2327⟩,⟨(R u127 Z3057 127),Z6336,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z697,(R Z4152 u100 100),(R Z7543 u88 88),Z697⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5162 u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R Z2475 u44 44),(R Z5769 u100 100),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u118 Z3220 118),Z6536,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3489,(R Z6949 u88 88),(R u68 (R u65 Z63 65) 68)⟩,⟨Z983,(R Z4476 u100 100),Z983,Z983⟩,⟨Z2031,Z5314,Z2031,Z2031⟩,⟨Z2684,Z5938,Z2684,Z2684⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z3675,Z7157,(R u79 (R u72 Z328 72) 79)⟩,⟨Z1195,Z4921,Z1195,Z1195⟩,⟨(R u108 Z2174 108),(R (R Z5425 u26 26) u90 90),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2902,Z6187,Z2902,Z2902⟩⟩,⟨⟨(R u79 Z557 79),Z3854,Z7356,(R u79 Z557 79)⟩,⟨(R Z1495 u95 95),Z5035,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2350,(R (R Z5568 u26 26) u90 90),Z2350,Z2350⟩,⟨(R u108 Z3105 108),(R Z6379 u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4258 u26 26) u90 90),Z7649,(R u15 Z726 15)⟩,⟨(R Z1812 u100 100),Z5191,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2524 49),(R Z5792 u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3249 127),Z6576,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3545,Z7000,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1044,(R Z4586 u100 100),Z1044,Z1044⟩,⟨(R u72 Z2065 72),(R (R Z5339 u26 26) u90 90),(R u72 Z2065 72),(R u72 Z2065 72)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6060,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u1 Z415 1),Z3703,Z7191,(R u1 Z415 1)⟩,⟨(R Z1286 u90 90),(R Z4943 u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 Z2217 108),Z5484,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u113 Z2958 113),Z6224,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z3881,(R Z7404 u88 88),(R u108 (R u68 Z611 68) 108)⟩,⟨(R u96 Z1541 96),(R (R Z5074 u26 26) u90 90),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2366,(R (R Z5584 u26 26) u90 90),Z2366,Z2366⟩,⟨(R u63 Z3126 63),Z6436,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4320,Z7734,(R u79 Z755 79)⟩,⟨Z1879,Z5215,Z1879,Z1879⟩,⟨Z2541,(R Z5809 u102 102),Z2541,Z2541⟩,⟨(R u63 Z3272 63),Z6620,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3589,Z7044,(R u1 Z201 1)⟩,⟨Z1081,Z4636,Z1081,Z1081⟩,⟨Z2115,(R Z5384 u102 102),Z2115,Z2115⟩,⟨(R u118 (R Z2803 u102 102) 118),Z6100,(R u118 (R Z2803 u102 102) 118),(R u118 (R Z2803 u102 102) 118)⟩⟩,⟨⟨Z472,Z3746,Z7231,Z472⟩,⟨(R Z1392 u95 95),(R (R Z4967 u26 26) u90 90),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u108 Z2281 108),(R (R (R Z5523 u26 26) u90 90) u102 102),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3005,Z6291,Z3005,Z3005⟩⟩,⟨⟨Z669,Z4090,(R Z7515 u88 88),Z669⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5111 u26 26) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2396 u102 102),(R Z5677 u102 102),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3177,Z6483,Z3177,Z3177⟩⟩,⟨⟨(R Z886 u26 26),(R (R Z4389 u26 26) u90 90),Z7769,(R Z886 u26 26)⟩,⟨Z1926,Z5255,Z1926,Z1926⟩,⟨(R u113 Z2577 113),Z5828,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3325,Z6672,Z3325,Z3325⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38722 ok38722)
