import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s36169 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3187075) (lf 990866690986606600) (lf 90117)) (node (lf 8117414157133615939732) (lf 774711499381112872) (lf 107764085456946) (lf 8117414157133615939732)) (node (lf 3825655833) (lf 7895963154052764991516) (lf 3825655833) (lf 3825655833)) (node (lf 1810525) (lf 860268902083624972) (lf 1810525) (lf 1810525))) (node (node (lf 40133852209157) (lf 3522863) (lf 8117396131735627300876) (lf 40133852209157)) (node (lf 8412490009117514285188) (lf 123156241842228) (lf 8117513257211776352326) (lf 8412490009117514285188)) (node (lf 138551150198956) (lf 837761893560385576) (lf 138551150198956) (lf 138551150198956)) (node (lf 1990887) (lf 909817291058266148) (lf 1990887) (lf 1990887))) (node (node (lf 13892722831) (lf 3408215) (lf 747687701318516772) (lf 13892722831)) (node (lf 8633859947400709554314) (lf 702640708586242064) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1646729) (lf 7896107278036934131756) (lf 1646729) (lf 1646729)) (node (lf 7449731119) (lf 860290895269298232) (lf 7449731119) (lf 7449731119))) (node (node (lf 12282159239) (lf 89619861766160) (lf 846767996659007526) (lf 12282159239)) (node (lf 63225878470707) (lf 774711497837576216) (lf 63225878470707) (lf 63225878470707)) (node (lf 133605361361107) (lf 1117010363385823284) (lf 133605361361107) (lf 133605361361107)) (node (lf 1693423836756607032) (lf 115461539594322) (lf 1693423836756607032) (lf 1693423836756607032)))) (node (node (node (lf 1335435) (lf 3408145) (lf 8117450172732132589576) (lf 1335435)) (node (lf 1319055) (lf 1116999921246863400) (lf 9002857885863061717048) (lf 1319055)) (node (lf 136351858475176) (lf 7379481341585722294300) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725987057693) (lf 945860934504169484) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 1138699) (lf 3391803) (lf 9002920912068589207564) (lf 1138699)) (node (lf 96218610196615) (lf 1135007172595253302) (lf 14764834908) (lf 96218610196615)) (node (lf 565315) (lf 9150422822457658785832) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 11140849702) (lf 6778560549) (lf 6778560549))) (node (node (lf 88520417976457) (lf 3539297) (lf 990882084149395492) (lf 88520417976457)) (node (lf 59926672416805) (lf 756683905725431824) (lf 59926672416805) (lf 59926672416805)) (node (lf 7315480645) (lf 9298276000423524368428) (lf 7315480645) (lf 7315480645)) (node (lf 16309182643) (lf 1004410481660166204) (lf 16309182643) (lf 16309182643))) (node (node (lf 3959660571) (lf 1134996725959720976) (lf 9002839863767970807850) (lf 3959660571)) (node (lf 33538661834789) (lf 927836086473162776) (lf 33538661834789) (lf 33538661834789)) (node (lf 51132995510293) (lf 9298059835337991585850) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846250203) (lf 5460866824533992112136) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 10000343173) (lf 3375389) (lf 6272631652368769122316) (lf 10000343173)) (node (lf 270365) (lf 981879287706239020) (lf 7453367414664683094076) (lf 270365)) (node (lf 138001260109995) (lf 7600959364060951412764) (lf 138001260109995) (lf 138001260109995)) (node (lf 1135030266232520916) (lf 1004400583371014164) (lf 1135030266232520916) (lf 1135030266232520916))) (node (node (lf 13624500363) (lf 3293509) (lf 93468420816916) (lf 13624500363)) (node (lf 31338833174537) (lf 1008916278633300040) (lf 31338833174537) (lf 31338833174537)) (node (lf 1026930679425286276) (lf 9298275998224501112872) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577781959) (lf 1098983323848310826) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161207443) (lf 3342709) (lf 103365099356196) (lf 14161207443)) (node (lf 103365704237220) (lf 9297933711458680799248) (lf 103365704237220) (lf 103365704237220)) (node (lf 12322920488879339945998) (lf 8265042160611307880494) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 9298276040563618513108) (lf 945863686705791044) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14698373275) (lf 117658683621400) (lf 909828284765110320) (lf 14698373275)) (node (lf 93091568025198314593337364) (lf 119852807651352) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269653364884) (lf 8265105228598277226574) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139105067245789) (lf 7305577260705321746440) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 9597689991) (lf 3162407) (lf 801717702841729036) (lf 9597689991)) (node (lf 417827) (lf 981891932828155950) (lf 108864805060676) (lf 417827)) (node (lf 68723570860077) (lf 7600833269868454576168) (lf 68723570860077) (lf 68723570860077)) (node (lf 12987084341976450695200) (lf 990896931314827284) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 95118293049477) (lf 3391821) (lf 101165002326036) (lf 95118293049477)) (node (lf 32438747504683) (lf 1008922877850550356) (lf 32438747504683) (lf 32438747504683)) (node (lf 7896134315035445444742) (lf 1008900880973856812) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1117019166727536808) (lf 134155384815664) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 117108525670547) (lf 3359103) (lf 765703199339659302) (lf 117108525670547)) (node (lf 104465350082702) (lf 7822320286348798918672) (lf 104465350082702) (lf 104465350082702)) (node (lf 1728595) (lf 954865381221548084) (lf 1728595) (lf 1728595)) (node (lf 16712130803) (lf 108864469827654) (lf 16712130803) (lf 16712130803))) (node (node (lf 86322065875085) (lf 837759151358033948) (lf 13288128560) (lf 86322065875085)) (node (lf 101717107859607) (lf 1117002666804314136) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 1004400582565707784) (lf 1794139) (lf 1794139)) (node (lf 974959) (lf 9002749773083725561864) (lf 974959) (lf 974959))))) (node (node (node (node (lf 155659) (lf 3285391) (lf 97865662087176) (lf 155659)) (node (lf 270363) (lf 107213658423336) (lf 9002902918560800620594) (lf 270363)) (node (lf 3825639449) (lf 6420241642551826022428) (lf 3825639449) (lf 3825639449)) (node (lf 53332555816989) (lf 105012756086796) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 40134926082057) (lf 3162419) (lf 7453331359479384997900) (lf 40134926082057)) (node (lf 30239724216359) (lf 136347495456820) (lf 115462277578826) (lf 30239724216359)) (node (lf 1564859) (lf 963862685005807656) (lf 1564859) (lf 1564859)) (node (lf 1925315) (lf 11006631972) (lf 1925315) (lf 1925315))) (node (node (lf 13892706439) (lf 3440987) (lf 8117315080136474017828) (lf 13892706439)) (node (lf 26941055131685) (lf 819734300642705424) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214667) (lf 9298059827641410191404) (lf 5302214667) (lf 5302214667)) (node (lf 7852679219) (lf 909832140437930040) (lf 7852679219) (lf 7852679219))) (node (node (lf 13745439023113) (lf 900809545336029200) (lf 115459861659686) (lf 13745439023113)) (node (lf 102816619585683) (lf 900812289282998296) (lf 102816619585683) (lf 102816619585683)) (node (lf 8043744303020015894674) (lf 1135026961187029044) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905708437688) (lf 14764728412) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 7158066364012550996100) (lf 3522833) (lf 891787500258377736) (lf 7158066364012550996100)) (node (lf 1269903) (lf 94568939159596) (lf 8117450199120411656248) (lf 1269903)) (node (lf 32439015923739) (lf 900805692213329948) (lf 32439015923739) (lf 32439015923739)) (node (lf 8389369885) (lf 105012756578316) (lf 8389369885) (lf 8389369885))) (node (node (lf 5033287691) (lf 3277117) (lf 134149814779916) (lf 5033287691)) (node (lf 127005875364007) (lf 963872585778118714) (lf 127005875364007) (lf 127005875364007)) (node (lf 1614019) (lf 9150485872852442087464) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 860285396771553322) (lf 16443547845) (lf 16443547845))) (node (node (lf 720655664502898824) (lf 3309923) (lf 6936777502612443775012) (lf 720655664502898824)) (node (lf 33538124849165) (lf 8264898028930557345808) (lf 33538124849165) (lf 33538124849165)) (node (lf 7315480589) (lf 954858784151732270) (lf 7315480589) (lf 7315480589)) (node (lf 66528305913909) (lf 1004418178241675324) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3959644171) (lf 107213658325016) (lf 9002857878166480322602) (lf 3959644171)) (node (lf 64324987412517) (lf 1116987273641295896) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510330785989) (lf 8043708267617806041160) (lf 121510330785989) (lf 121510330785989)) (node (lf 2072701) (lf 6789032397843495747592) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11074117765) (lf 3490077) (lf 7231862344203410636812) (lf 11074117765)) (node (lf 6509830169) (lf 1116987273641295907) (lf 9002893916859104002108) (lf 6509830169)) (node (lf 9224227824150620029082) (lf 9150485866255372320796) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1135028616763703452) (lf 1004406080929234964) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 24740957921293) (lf 3227975) (lf 9932505108) (lf 24740957921293)) (node (lf 31339370061833) (lf 1135017068199903304) (lf 31339370061833) (lf 31339370061833)) (node (lf 47834058006599) (lf 7379481350381815316524) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892553) (lf 105015977410608) (lf 1892553) (lf 1892553))) (node (node (lf 7748434236364146507923) (lf 3424633) (lf 107763145932836) (lf 7748434236364146507923)) (node (lf 103365704188044) (lf 7822203192758487072784) (lf 103365704188044) (lf 103365704188044)) (node (lf 13893165199) (lf 7896161322331974303790) (lf 13893165199) (lf 13893165199)) (node (lf 1135041812513980628) (lf 14966882372) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 33537051025429) (lf 123158389325848) (lf 101162317971504) (lf 33537051025429)) (node (lf 31339772796951) (lf 954863182198259736) (lf 31339772796951) (lf 31339772796951)) (node (lf 1761367) (lf 8265123247394833252438) (lf 1761367) (lf 1761367)) (node (lf 139105000128732) (lf 9002677715489687502856) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 11208351879) (lf 3424553) (lf 891789696731316236) (lf 11208351879)) (node (lf 1466531) (lf 1135002774548742190) (lf 909834884116725828) (lf 1466531)) (node (lf 8389107765) (lf 8264916056523206393896) (lf 8389107765) (lf 8389107765)) (node (lf 123709958095008) (lf 1099000914557960212) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 774704907479523466) (lf 3408207) (lf 7453367392674450538516) (lf 774704907479523466)) (node (lf 58827831894059) (lf 1008923975214694486) (lf 58827831894059) (lf 58827831894059)) (node (lf 1646665) (lf 7379517379178834346028) (lf 1646665) (lf 1646665)) (node (lf 7181262891) (lf 882810542271004722) (lf 7181262891) (lf 7181262891))) (node (node (lf 116558702747794) (lf 3539327) (lf 828753594659766310) (lf 116558702747794)) (node (lf 26941189365777) (lf 9150485859658302554128) (lf 26941189365777) (lf 26941189365777)) (node (lf 63228026200147) (lf 927851479636181044) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577880279) (lf 13556768842) (lf 16577880279) (lf 16577880279))) (node (node (lf 121508719730843) (lf 927848736091652124) (lf 14093533232) (lf 121508719730843)) (node (lf 135801968418983) (lf 1117009263874179096) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608357357961290) (lf 882810539452432392) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2056415) (lf 91268592222216) (lf 2056415) (lf 2056415))))) (node (node (node (node (lf 1204357) (lf 3408135) (lf 101164197019656) (lf 1204357)) (node (lf 221207) (lf 900827139132686376) (lf 115460666966066) (lf 221207)) (node (lf 8120639529) (lf 7379472334386467536924) (lf 8120639529) (lf 8120639529)) (node (lf 8389369947) (lf 1004403881369075724) (lf 8389369947) (lf 8389369947))) (node (node (lf 92918464454791) (lf 3326259) (lf 107761535320076) (lf 92918464454791)) (node (lf 30239724199943) (lf 138551552344116) (lf 120959835799626) (lf 30239724199943)) (node (lf 8657543217) (lf 1134999473396023336) (lf 8657543217) (lf 8657543217)) (node (lf 1597603) (lf 105014367191076) (lf 1597603) (lf 1597603))) (node (node (lf 26939175837705) (lf 3277149) (lf 93469494558756) (lf 26939175837705)) (node (lf 33538124898341) (lf 1116971880478343184) (lf 33538124898341) (lf 33538124898341)) (node (lf 129207314800843) (lf 9150512896649229615148) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577896691) (lf 14966784056) (lf 16577896691) (lf 16577896691))) (node (node (lf 84626873552489231146975240) (lf 963859940119330832) (lf 882798990016774186) (lf 84626873552489231146975240)) (node (lf 1089973376620322978) (lf 981877083783626776) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1744981) (lf 7822257256844736544822) (lf 1744981) (lf 1744981)) (node (lf 8255332411) (lf 1826924) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 2483101701) (lf 3326229) (lf 120955406614536) (lf 2483101701)) (node (lf 1564823) (lf 837764099630121004) (lf 111063023042616) (lf 1564823)) (node (lf 11585104750433446281242) (lf 1008892084880834588) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 123709890977949) (lf 860277698713649172) (lf 123709890977949) (lf 123709890977949))) (node (node (lf 9597722763) (lf 3440961) (lf 6789140490831622602772) (lf 9597722763)) (node (lf 8486322021408760414342) (lf 1116994973108994106) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1613893) (lf 9150512894450206359592) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 1004406082405629994) (lf 7449927751) (lf 7449927751))) (node (node (lf 5570207763) (lf 3244397) (lf 97867541135396) (lf 5570207763)) (node (lf 90671650296583557193433100) (lf 6715389541134645952528) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7315628045) (lf 6863008546213539004462) (lf 7315628045) (lf 7315628045)) (node (lf 112434676543674628493180980) (lf 122608163848252) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10537361555) (lf 10939170840) (lf 846774590507466800) (lf 10537361555)) (node (lf 64325524332597) (lf 954858784151683096) (lf 64325524332597) (lf 64325524332597)) (node (lf 117112149942421) (lf 9298113886230101524552) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727329366077) (lf 630578721870413832) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13221798021) (lf 3490079) (lf 9002749775282748817420) (lf 13221798021)) (node (lf 10805813393) (lf 1135001675037114412) (lf 8117477222917199183932) (lf 10805813393)) (node (lf 4094124085) (lf 8265105201110486532124) (lf 4094124085) (lf 4094124085)) (node (lf 778327) (lf 891794096455729172) (lf 778327) (lf 778327))) (node (node (lf 3020136461) (lf 3408201) (lf 6936777493816350752788) (lf 3020136461)) (node (lf 12416524455) (lf 1008919577168183374) (lf 12416524455) (lf 12416524455)) (node (lf 47833655336967) (lf 9297942734051098345516) (lf 47833655336967) (lf 47833655336967)) (node (lf 1876137) (lf 108864469516336) (lf 1876137) (lf 1876137))) (node (node (lf 46731190542357) (lf 3187075) (lf 9002902910864219226148) (lf 46731190542357)) (node (lf 25841409253391) (lf 954842291477315600) (lf 25841409253391) (lf 25841409253391)) (node (lf 13893181585) (lf 9150593962542034059310) (lf 13893181585) (lf 13893181585)) (node (lf 8121147495) (lf 107759388057668) (lf 8121147495) (lf 8121147495))) (node (node (lf 51129237020685) (lf 136352529055768) (lf 12616958000) (lf 51129237020685)) (node (lf 65424633159703) (lf 900822184887795736) (lf 65424633159703) (lf 65424633159703)) (node (lf 118211661586583) (lf 1564767) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104597278908) (lf 6567779555349635563528) (lf 139104597278908) (lf 139104597278908)))) (node (node (node (lf 13356032135) (lf 3309867) (lf 76973062094860) (lf 13356032135)) (node (lf 88255274414894044227608610) (lf 107214866432052) (lf 120959433146436) (lf 88255274414894044227608610)) (node (lf 33538661785629) (lf 6715398561528040243240) (lf 33538661785629) (lf 33538661785629)) (node (lf 942187) (lf 860288694903832612) (lf 942187) (lf 942187))) (node (node (lf 3154255887) (lf 3539279) (lf 9002902902068126203924) (lf 3154255887)) (node (lf 96218878664843) (lf 1008926176385433690) (lf 96218878664843) (lf 96218878664843)) (node (lf 180324806475784) (lf 9150404810258172526636) (lf 180324806475784) (lf 180324806475784)) (node (lf 137454725709994) (lf 12819251250) (lf 137454725709994) (lf 137454725709994))) (node (node (lf 1237015) (lf 107212047581200) (lf 990883183661023270) (lf 1237015)) (node (lf 3288703017) (lf 774704900767711256) (lf 3288703017) (lf 3288703017)) (node (lf 50033618214931) (lf 1117002666804314164) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577650871) (lf 111057922941002) (lf 16577650871) (lf 16577650871))) (node (node (lf 121506840682637) (lf 981874339434151964) (lf 120953527566384) (lf 121506840682637)) (node (lf 9076653869361651925142) (lf 1135026961187029016) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003542139091) (lf 945830694914506760) (lf 138003542139091) (lf 138003542139091)) (node (lf 137455464071358) (lf 765686710691774472) (lf 137455464071358) (lf 137455464071358))))) (node (node (node (node (lf 1204359) (lf 3293449) (lf 846751503984590856) (lf 1204359)) (node (lf 778263) (lf 963877533915988008) (lf 7231970454783723536440) (lf 778263)) (node (lf 12416630952) (lf 8264916049926136627228) (lf 12416630952) (lf 12416630952)) (node (lf 68725987057749) (lf 882810539720867852) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 7379454313395251101828) (lf 3424567) (lf 7748542315054057996300) (lf 7379454313395251101828)) (node (lf 88859811120685952419553314) (lf 981884785264377910) (lf 9003002010946742485066) (lf 88859811120685952419553314)) (node (lf 1441222253529727008) (lf 8264961092519480180776) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 7315693637) (lf 1004403883113906214) (lf 7315693637) (lf 7315693637))) (node (node (lf 10035244966473436872712) (lf 3440993) (lf 846766893926055972) (lf 10035244966473436872712)) (node (lf 59927477723179) (lf 7379400270195359711248) (lf 59927477723179) (lf 59927477723179)) (node (lf 1053955576127045770) (lf 9150548925446248644652) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577880275) (lf 1098983324787834936) (lf 16577880275) (lf 16577880275))) (node (node (lf 10330428900450345598984) (lf 1008895936393117712) (lf 93465736511530) (lf 10330428900450345598984)) (node (lf 33538930286643) (lf 783720896249823256) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327135158341) (lf 9150539923744552026166) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980599003) (lf 120953527591004) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 2483200005) (lf 3473689) (lf 6051198665889813790732) (lf 2483200005)) (node (lf 8191210140627507527822) (lf 927836092177694764) (lf 120958627840056) (lf 8191210140627507527822)) (node (lf 138001394393267) (lf 9150404801462079504412) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103322218709) (lf 860280997248581652) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 11476787339) (lf 3547567) (lf 90169885884436) (lf 11476787339)) (node (lf 31338833174565) (lf 954873085252239432) (lf 31338833174565) (lf 31338833174565)) (node (lf 117111478853765) (lf 9150548923247225389096) (lf 117111478853765) (lf 117111478853765)) (node (lf 6912794663) (lf 12819185706) (lf 6912794663) (lf 6912794663))) (node (node (lf 10403094675) (lf 3482023) (lf 7453313358275015016484) (lf 10403094675)) (node (lf 95119232770189) (lf 7895981161854204739600) (lf 95119232770189) (lf 95119232770189)) (node (lf 1495254456089477132) (lf 7600959373956556062766) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 139104933028069) (lf 891820484734795844) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12550627475) (lf 109962102112280) (lf 1098976173398310960) (lf 12550627475)) (node (lf 33538661720085) (lf 109955995041816) (lf 33538661720085) (lf 33538661720085)) (node (lf 134705007206549) (lf 8265123239698251857992) (lf 134705007206549) (lf 134705007206549)) (node (lf 114852675792889672658419772) (lf 666607514862911496) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 4764803079) (lf 3227941) (lf 6936741460621285212172) (lf 4764803079)) (node (lf 1335331) (lf 900827139535339566) (lf 120958896275516) (lf 1335331)) (node (lf 33539064504365) (lf 774711498374479912) (lf 33539064504365) (lf 33539064504365)) (node (lf 1827031) (lf 945837291984273428) (lf 1827031) (lf 1827031))) (node (node (lf 95118293049483) (lf 3244363) (lf 9002812830075578630164) (lf 95118293049483)) (node (lf 11342749833) (lf 963886881576763476) (lf 11342749833) (lf 11342749833)) (node (lf 98531217785703672605851654) (lf 927836086473228332) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2040009) (lf 120959097602096) (lf 2040009) (lf 2040009))) (node (node (lf 83417800140907063963435012) (lf 3416479) (lf 120957285662756) (lf 83417800140907063963435012)) (node (lf 11142328842871013425166) (lf 7379517363785671557136) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 15101141137) (lf 1008906378532012084) (lf 15101141137) (lf 15101141137)) (node (lf 7986798679) (lf 13289119814) (lf 7986798679) (lf 7986798679))) (node (node (lf 85837127537679366701088780) (lf 89620667072540) (lf 909834881834975280) (lf 85837127537679366701088780)) (node (lf 11437512781245968597014) (lf 954873077803057176) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 999917328870719638) (lf 1004384089891045384) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1056863) (lf 7453223270889304653832) (lf 1056863) (lf 1056863)))) (node (node (node (lf 40133315338247) (lf 3457325) (lf 6936804511016068513804) (lf 40133315338247)) (node (lf 95119098552453) (lf 113262784528436) (lf 9003002007648207601732) (lf 95119098552453)) (node (lf 139100906021037) (lf 7895990182247599030312) (lf 139100906021037) (lf 139100906021037)) (node (lf 1990885) (lf 882810541331480612) (lf 1990885) (lf 1990885))) (node (node (lf 5301985295) (lf 3293523) (lf 115458653700116) (lf 5301985295)) (node (lf 102816082649227) (lf 1117015865977405536) (lf 102816082649227) (lf 102816082649227)) (node (lf 13490512009) (lf 9150422824656682041388) (lf 13490512009) (lf 13490512009)) (node (lf 8389500973) (lf 105015306715186) (lf 8389500973) (lf 8389500973))) (node (node (lf 5838659591) (lf 774708755769425936) (lf 97867675353126) (lf 5838659591)) (node (lf 11215841098488869093392) (lf 900805692213133336) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 102158438020455122562727954) (lf 1008922871206674484) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13872528070710259515448) (lf 14093639762) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 121508719730837) (lf 1134996726765027356) (lf 101167015591986) (lf 121508719730837)) (node (lf 3825655861) (lf 756690502795198492) (lf 3825655861) (lf 3825655861)) (node (lf 8191345281055680184474) (lf 990896930509520904) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658034785) (lf 882780298319101960) (lf 8658034785) (lf 8658034785)))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 74774038839304) (lf 155653)) (node (lf 8117414157133615939724) (lf 783718705078321192) (lf 9002893911361545863218) (lf 8117414157133615939724)) (node (lf 8120639543) (lf 8264898035527627112476) (lf 8120639543) (lf 8120639543)) (node (lf 53332555817045) (lf 1004384090159480844) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 22541666230281) (lf 3211569) (lf 828739304498331660) (lf 22541666230281)) (node (lf 1026913085091496068) (lf 123158389325876) (lf 120959567364166) (lf 1026913085091496068)) (node (lf 138551150198940) (lf 900812289283096616) (lf 138551150198940) (lf 138551150198940)) (node (lf 1892547) (lf 945860936114782244) (lf 1892547) (lf 1892547))) (node (node (lf 11745222795) (lf 3424599) (lf 6789149506826970382372) (lf 11745222795)) (node (lf 8633913990596238000266) (lf 756683904919994384) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1663051) (lf 8043681230626878980140) (lf 1663051) (lf 1663051)) (node (lf 1990771) (lf 1004406083345154104) (lf 1990771) (lf 1990771))) (node (node (lf 14429642887) (lf 107212047810576) (lf 9002857875967457067046) (lf 14429642887)) (node (lf 92487031301390908245950482) (lf 783718697226534936) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 120410819158163) (lf 1135024762163740724) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712130805) (lf 1098993770618060882) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 1597579) (lf 3440913) (lf 882780301003620360) (lf 1597579)) (node (lf 1564833) (lf 1134999476013858856) (lf 7453367412465659838520) (lf 1564833)) (node (lf 16644513960) (lf 7822203199355556839452) (lf 16644513960) (lf 16644513960)) (node (lf 8389369941) (lf 12818939916) (lf 8389369941) (lf 8389369941))) (node (node (lf 2885787659) (lf 3440955) (lf 115458116829196) (lf 2885787659)) (node (lf 127005338443943) (lf 1135014320695902262) (lf 134155183489116) (lf 127005338443943)) (node (lf 581699) (lf 7600959370658021179432) (lf 581699) (lf 581699)) (node (lf 2007269) (lf 14966636582) (lf 2007269) (lf 2007269))) (node (node (lf 9731940489) (lf 3162467) (lf 90167201628196) (lf 9731940489)) (node (lf 33538393350157) (lf 7379454313390888255504) (lf 33538393350157) (lf 33538393350157)) (node (lf 5033730061) (lf 819750793317351470) (lf 5033730061) (lf 5033730061)) (node (lf 2007157) (lf 1004411581171810364) (lf 2007157) (lf 2007157))) (node (node (lf 6107144219) (lf 1135014318145765392) (lf 7453331375972059414570) (lf 6107144219)) (node (lf 33538661834773) (lf 963864884028997656) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327672045589) (lf 9298113878533520130106) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846250171) (lf 6051162634893771505672) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 11074084997) (lf 3391773) (lf 738667307924226060) (lf 11074084997)) (node (lf 6509830173) (lf 981891932693938220) (lf 107764756545596) (lf 6509830173)) (node (lf 138001260109979) (lf 7896107269240841109532) (lf 138001260109979) (lf 138001260109979)) (node (lf 1008927827197329564) (lf 860288693830090772) (lf 1008927827197329564) (lf 1008927827197329564))) (node (node (lf 1155085) (lf 3342661) (lf 801722100888240148) (lf 1155085)) (node (lf 31339370061861) (lf 1008916280780783688) (lf 31339370061861) (lf 31339370061861)) (node (lf 8412670170696942895236) (lf 783720896652492844) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781927) (lf 105015306240048) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013756563) (lf 3252619) (lf 846766897147379748) (lf 12013756563)) (node (lf 95119165653132) (lf 783705503489703952) (lf 95119165653132) (lf 95119165653132)) (node (lf 12322920488879339913230) (lf 9150485876150976970798) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1135043461982863588) (lf 1004418178778546244) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 8043618171440365453450) (lf 117660831105048) (lf 945857082320945200) (lf 8043618171440365453450)) (node (lf 93091568025198314593222676) (lf 123151745187864) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1098995421161226388) (lf 9298122896727891165262) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139105067245757) (lf 7453151213295266594824) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 10134560903) (lf 3211559) (lf 828739301008605196) (lf 10134560903)) (node (lf 1351843) (lf 1008901984982138926) (lf 7748542345840383574084) (lf 1351843)) (node (lf 68723570860061) (lf 7822194198753371848744) (lf 68723570860061) (lf 68723570860061)) (node (lf 12987084341976450695200) (lf 105013293449236) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 6346382602072256233604) (lf 3457357) (lf 9002839851673342902292) (lf 6346382602072256233604)) (node (lf 32438613270539) (lf 1117009268907638868) (lf 32438613270539) (lf 32438613270539)) (node (lf 8486430125394151096454) (lf 1116987273641361452) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925227) (lf 1004403883919212594) (lf 1925227) (lf 1925227))) (node (node (lf 117108525670533) (lf 3383707) (lf 6936741474914936373286) (lf 117108525670533)) (node (lf 104465350049934) (lf 7896107262643771342864) (lf 104465350049934) (lf 104465350049934)) (node (lf 50033618231379) (lf 1008908577555300404) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130791) (lf 1098987173548294214) (lf 16712130791) (lf 16712130791))) (node (node (lf 121506572230805) (lf 878304192388087836) (lf 108858899480624) (lf 121506572230805)) (node (lf 135802102669479) (lf 1135017065582231576) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398278219) (lf 860288693024784392) (lf 51133398278219) (lf 51133398278219)) (node (lf 974943) (lf 747672308155727880) (lf 974943) (lf 974943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293443) (lf 9002812823478508863496) (lf 77978150488493595035746308)) (node (lf 270359) (lf 819747502097350696) (lf 111062620389426) (lf 270359)) (node (lf 8120639541) (lf 774704901304713244) (lf 8120639541) (lf 8120639541)) (node (lf 6241869909) (lf 860285394758287372) (lf 6241869909) (lf 6241869909))) (node (node (lf 79790579942186610048679940) (lf 3195187) (lf 103363488743436) (lf 79790579942186610048679940)) (node (lf 30239321546759) (lf 136352529055796) (lf 8117513259410799607882) (lf 30239321546759)) (node (lf 1564855) (lf 981877083783725096) (lf 1564855) (lf 1564855)) (node (lf 1925283) (lf 14966620196) (lf 1925283) (lf 1925283))) (node (node (lf 13892968591) (lf 3473755) (lf 765702099828031524) (lf 13892968591)) (node (lf 33538393350187) (lf 900799095143333904) (lf 33538393350187) (lf 33538393350187)) (node (lf 7181393995) (lf 7896134299634698403884) (lf 7181393995) (lf 7181393995)) (node (lf 7986896979) (lf 945860937456959544) (lf 7986896979) (lf 7986896979))) (node (node (lf 31337759301653) (lf 900827137522073616) (lf 11140956198) (lf 31337759301653)) (node (lf 133603213631667) (lf 927833887449874456) (lf 133603213631667) (lf 133603213631667)) (node (lf 8929188018558074372242) (lf 1117015860944044084) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2056315) (lf 14967079004) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1089541) (lf 3178773) (lf 111059801817096) (lf 1089541)) (node (lf 1564827) (lf 107213926858796) (lf 882806689282687032) (lf 1564827)) (node (lf 67623924949035) (lf 927827290380206108) (lf 67623924949035) (lf 67623924949035)) (node (lf 105181121531399715726983196) (lf 122604942622732) (lf 105181121531399715726983196) (lf 105181121531399715726983196))) (node (node (lf 2885902347) (lf 3350935) (lf 990868891083964428) (lf 2885902347)) (node (lf 6715398561535624495238) (lf 981886984287633466) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1630403) (lf 9298059825442386935848) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 1004403883382341674) (lf 16443547813) (lf 16443547813))) (node (node (lf 1204243) (lf 3342691) (lf 7231925407792333471780) (lf 1204243)) (node (lf 59927477723173) (lf 9150341744470226436112) (lf 59927477723173) (lf 59927477723173)) (node (lf 7315628101) (lf 1008901980485484590) (lf 7315628101) (lf 7315628101)) (node (lf 68727329169461) (lf 12819333180) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6107127819) (lf 94568939094040) (lf 107763548586026) (lf 6107127819)) (node (lf 64324987412501) (lf 1135001672419213336) (lf 64324987412501) (lf 64324987412501)) (node (lf 134705007206611) (lf 8265069196502723313736) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727732019261) (lf 6936606350433440595976) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 13221601413) (lf 3522845) (lf 7453223273088327909388) (lf 13221601413)) (node (lf 270353) (lf 1116987276527599660) (lf 108864268189756) (lf 270353)) (node (lf 9224227824150619963546) (lf 9298059818845317169180) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1135030266232471708) (lf 882810540257738772) (lf 1135030266232471708) (lf 1135030266232471708))) (node (node (lf 1946296333) (lf 3260743) (lf 990873288056373268) (lf 1946296333)) (node (lf 10920724719606218129416) (lf 1135017070347386952) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 56630151028807) (lf 7822203208151649861676) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892521) (lf 107764957872176) (lf 1892521) (lf 1892521))) (node (node (lf 1220629) (lf 3449251) (lf 882795694166409252) (lf 1220629)) (node (lf 1433647) (lf 9150368766067990708240) (lf 1433647) (lf 1433647)) (node (lf 999912930287337614) (lf 8265096203806836424750) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1135043461982748884) (lf 990899682979577924) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 18143888187405) (lf 136347495194648) (lf 1098979471933243440) (lf 18143888187405)) (node (lf 65424767508519) (lf 1008906378532012056) (lf 65424767508519) (lf 65424767508519)) (node (lf 12618104422856248672278) (lf 9150593986731289870426) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139105000128700) (lf 6125057697579801018376) (lf 139105000128700) (lf 139105000128700)))) (node (node (node (lf 13355835527) (lf 3162411) (lf 909804095509233676) (lf 13355835527)) (node (lf 1351717) (lf 1135014320159031342) (lf 9002920942854914785348) (lf 1351717)) (node (lf 4094009373) (lf 9150359772062875484200) (lf 4094009373) (lf 4094009373)) (node (lf 843877) (lf 860280998322323492) (lf 843877) (lf 843877))) (node (node (lf 774704907278172292) (lf 3440975) (lf 107762072190996) (lf 774704907278172292)) (node (lf 90068884478223274941366282) (lf 1008923977362178134) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 40136939708425) (lf 7600878308063751618604) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846250187) (lf 1004410480989077554) (lf 16846250187) (lf 16846250187))) (node (node (lf 116558232961156) (lf 109964249595939) (lf 846767993437683750) (lf 116558232961156)) (node (lf 3288719401) (lf 9298059812248247402512) (lf 3288719401) (lf 3288719401)) (node (lf 50033483997203) (lf 954873077803057204) (lf 50033483997203) (lf 50033483997203)) (node (lf 16577880247) (lf 14966931530) (lf 16577880247) (lf 16577880247))) (node (node (lf 88521223348365) (lf 954852741669879836) (lf 14764703792) (lf 88521223348365)) (node (lf 135801968320663) (lf 1117010363385823256) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608357357961242) (lf 882780300131205128) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056383) (lf 8117315064743311228936) (lf 2056383) (lf 2056383))))) (node (node (node (node (lf 1335429) (lf 3457287) (lf 8117396129536604045320) (lf 1335429)) (node (lf 221199) (lf 927848736896958504) (lf 120958225186866) (lf 221199)) (node (lf 8120639513) (lf 7600833263271384809500) (lf 8120639513) (lf 8120639513)) (node (lf 6241869853) (lf 860290892316508172) (lf 6241869853) (lf 6241869853))) (node (node (lf 92918464454789) (lf 3391797) (lf 8117450174931155845132) (lf 92918464454789)) (node (lf 56628540203047) (lf 900827140072210486) (lf 13556875338) (lf 56628540203047)) (node (lf 8657510449) (lf 7379517376979811090472) (lf 8657510449) (lf 8657510449)) (node (lf 8929278100447367282850) (lf 1098983323445657636) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10035172900632860393480) (lf 3318163) (lf 765702103854563364) (lf 10035172900632860393480)) (node (lf 24741897609229) (lf 6198808649475800924176) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410416439435) (lf 8265096202707324796972) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846332147) (lf 990896933730746424) (lf 16846332147) (lf 16846332147))) (node (node (lf 10330320810210796666888) (lf 963877532305375248) (lf 891806189405732906) (lf 10330320810210796666888)) (node (lf 1089971177395601554) (lf 1008898681950502936) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51132995625029) (lf 7822320307239519846454) (lf 51132995625029) (lf 51132995625029)) (node (lf 8255135803) (lf 16376127604) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 4630585349) (lf 3375385) (lf 9127690248) (lf 4630585349)) (node (lf 1826967) (lf 878304193461829676) (lf 909828287046959160) (lf 1826967)) (node (lf 11585104750433446215706) (lf 1116978477548339228) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 139103053766869) (lf 738671709124853780) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 10403029131) (lf 3473729) (lf 6936714443421567451156) (lf 10403029131)) (node (lf 8486322024707295297670) (lf 1116999922454822970) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5704851525) (lf 7896161319033439420456) (lf 5704851525) (lf 5704851525)) (node (lf 7449927719) (lf 882810541734133802) (lf 7449927719) (lf 7449927719))) (node (node (lf 5570256915) (lf 3309933) (lf 9002812838871671652388) (lf 5570256915)) (node (lf 90673421238059478307651620) (lf 7379472327789397770256) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1495254456089526340) (lf 7822239238048180518958) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 139104933028083) (lf 1098983325056270396) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537361547) (lf 13086654488) (lf 882803388063301680) (lf 10537361547)) (node (lf 31339638464533) (lf 1008901980485435416) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470319253) (lf 8043744296414825070664) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727329235005) (lf 6051198663690790535176) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 7231862348606289805445) (lf 3522847) (lf 6936723446222775697420) (lf 7231862348606289805445)) (node (lf 15100813469) (lf 95668450787374) (lf 909830486070214716) (lf 15100813469)) (node (lf 4094124077) (lf 9298140883638609985564) (lf 4094124077) (lf 4094124077)) (node (lf 778319) (lf 909832138022010900) (lf 778319) (lf 778319))) (node (node (lf 80999653353768227677749252) (lf 3424585) (lf 7231925398996240449556) (lf 80999653353768227677749252)) (node (lf 11342766217) (lf 1008919579315667022) (lf 11342766217) (lf 11342766217)) (node (lf 56629748359175) (lf 819749693805723692) (lf 56629748359175) (lf 56629748359175)) (node (lf 16711983305) (lf 115461539381296) (lf 16711983305) (lf 16711983305))) (node (node (lf 29138736029701) (lf 3219847) (lf 111061680865316) (lf 29138736029701)) (node (lf 61026049810471) (lf 1008885487811067920) (lf 61026049810471) (lf 61026049810471)) (node (lf 1843407) (lf 837769590141796404) (lf 1843407) (lf 1843407)) (node (lf 8121147479) (lf 122608700719172) (lf 8121147479) (lf 8121147479))) (node (node (lf 51131384569877) (lf 138551552344088) (lf 990895278289027120) (lf 51131384569877)) (node (lf 11437233557518980268054) (lf 1116994970222805016) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 135804116164759) (lf 134153237332063) (lf 135804116164759) (lf 135804116164759)) (node (lf 1056891) (lf 6789140484234552836104) (lf 1056891) (lf 1056891)))) (node (node (node (lf 7305658333200028598407) (lf 3326251) (lf 1098955282677366796) (lf 7305658333200028598407)) (node (lf 88255274378863047984037892) (lf 109962102112308) (lf 13154222148) (lf 88255274378863047984037892)) (node (lf 68723570810909) (lf 6862972514117985091624) (lf 68723570810909) (lf 68723570810909)) (node (lf 106994141370981130044981282) (lf 1004403882979688484) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5301739535) (lf 3162451) (lf 7748542319452104507412) (lf 5301739535)) (node (lf 129204361732267) (lf 1117012567442522202) (lf 129204361732267) (lf 129204361732267)) (node (lf 13490512069) (lf 9297978762848117375020) (lf 13490512069) (lf 13490512069)) (node (lf 8389501035) (lf 11946156082) (lf 8389501035) (lf 8389501035))) (node (node (lf 1677910035) (lf 734172510832263184) (lf 1098969576328527910) (lf 1677910035)) (node (lf 26941055115281) (lf 85765396856856) (lf 26941055115281) (lf 26941055115281)) (node (lf 102158438020456222141603906) (lf 1135017065582231604) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9150697582724241866934) (lf 122609103372362) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 121508719763613) (lf 1008895937198424092) (lf 134148204101680) (lf 121508719763613)) (node (lf 9076653869361651826838) (lf 1117015860944044056) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003542139083) (lf 12818907144) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658067577) (lf 801715503818473480) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1335431) (lf 3326217) (lf 9002857859474782650376) (lf 1335431)) (node (lf 10551960966120767406094) (lf 1008898686447255592) (lf 7453331383668640809016) (lf 10551960966120767406094)) (node (lf 136351858475176) (lf 9150359765465805717532) (lf 136351858475176) (lf 136351858475176)) (node (lf 53332555767837) (lf 891817738975625228) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 900812293645844612) (lf 3506487) (lf 111060070252556) (lf 900812293645844612)) (node (lf 88859811084653856798556166) (lf 981891933365026870) (lf 120960372670546) (lf 88859811084653856798556166)) (node (lf 1441222253529661472) (lf 9150404808059149271080) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 7315693605) (lf 1004406082137194534) (lf 7315693605) (lf 7315693605))) (node (node (lf 10035244966473436856328) (lf 3473761) (lf 882795691481890852) (lf 10035244966473436856328)) (node (lf 59926403964941) (lf 9297861653864642740240) (lf 59926403964941) (lf 59926403964941)) (node (lf 1053962173196812426) (lf 8265123224305089069100) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577880243) (lf 1099000916973879352) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330428900450345582600) (lf 1008913528579162128) (lf 6789203553321033809962) (lf 10330428900450345582600)) (node (lf 31339638579237) (lf 94561490010136) (lf 31339638579237) (lf 31339638579237)) (node (lf 46734814781461) (lf 8265123229802647207990) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980598971) (lf 1098999268176199772) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 4630683653) (lf 3490073) (lf 666609713886167052) (lf 4630683653)) (node (lf 1318945) (lf 954870334929666092) (lf 12348915768) (lf 1318945)) (node (lf 103916399583387) (lf 7379535384781250838556) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709890928797) (lf 105013292957716) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 13624270987) (lf 3178821) (lf 9002749779680795328532) (lf 13624270987)) (node (lf 22542605918217) (lf 963880282359513160) (lf 22542605918217) (lf 22542605918217)) (node (lf 125908377182341) (lf 9150566937645734903848) (lf 125908377182341) (lf 125908377182341)) (node (lf 2023655) (lf 14966669354) (lf 2023655) (lf 2023655))) (node (node (lf 12013707411) (lf 3178869) (lf 101166076067876) (lf 12013707411)) (node (lf 103915460059277) (lf 8043555114444149587984) (lf 103915460059277) (lf 103915460059277)) (node (lf 1695823) (lf 7822320302841473335342) (lf 1695823) (lf 1695823)) (node (lf 139104933028053) (lf 909834889686761540) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14698111123) (lf 109964249595928) (lf 846777889042399280) (lf 14698111123)) (node (lf 64325524299813) (lf 113254932578328) (lf 64325524299813) (lf 64325524299813)) (node (lf 134704470204565) (lf 9298167929425630068808) (lf 134704470204565) (lf 134704470204565)) (node (lf 114852675792889672658288700) (lf 6567707497755597504520) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 4764852231) (lf 3260709) (lf 7231889365801174908940) (lf 4764852231)) (node (lf 303139) (lf 954858789453594670) (lf 12617351228) (lf 303139)) (node (lf 33539064504349) (lf 6715389554328785485864) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827023) (lf 12819005460) (lf 1827023) (lf 1827023))) (node (node (lf 86321394720901) (lf 3260747) (lf 6936804515414115024916) (lf 86321394720901)) (node (lf 12416524425) (lf 981901277938794580) (lf 12416524425) (lf 12416524425)) (node (lf 98531217821735768159698950) (lf 954857684640104492) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2039977) (lf 122610311200816) (lf 2039977) (lf 2039977))) (node (node (lf 83418980840614172431630340) (lf 3441021) (lf 11006738468) (lf 83418980840614172431630340)) (node (lf 96218744414351) (lf 9150404794865009737744) (lf 96218744414351) (lf 96218744414351)) (node (lf 1646737) (lf 1116992771199516724) (lf 1646737) (lf 1646737)) (node (lf 7986798647) (lf 13288333382) (lf 7986798647) (lf 7986798647))) (node (node (lf 85837127663781805736280084) (lf 107212853116956) (lf 13153894448) (lf 85837127663781805736280084)) (node (lf 101717107957927) (lf 963880277192015896) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568553951382) (lf 860277697908342792) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1007735) (lf 90169080578056) (lf 1007735) (lf 1007735)))) (node (node (node (lf 40133852209159) (lf 3359023) (lf 7231952416195958210572) (lf 40133852209159)) (node (lf 125905692598437) (lf 116561319460916) (lf 1098986069003436100) (lf 125905692598437)) (node (lf 139100906021021) (lf 8264925063722461151272) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876163) (lf 882795693293994020) (lf 1876163) (lf 1876163))) (node (node (lf 9731956875) (lf 3342675) (lf 120956211920916) (lf 9731956875)) (node (lf 129205167055019) (lf 1135030262339436640) (lf 129205167055019) (lf 129205167055019)) (node (lf 13490512009) (lf 9297996777246626889772) (lf 13490512009) (lf 13490512009)) (node (lf 13429788191944845590572) (lf 122607492759602) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 5838921751) (lf 774698305241579536) (lf 101166210285606) (lf 5838921751)) (node (lf 1466419) (lf 1008892084880637976) (lf 1466419) (lf 1466419)) (node (lf 102158438020456222074355730) (lf 1117009263874179124) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13872528070710259515448) (lf 14966997074) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 121508719730829) (lf 1135014318951071772) (lf 9002839868166017318962) (lf 121508719730829)) (node (lf 31339772813337) (lf 6862945485923151052828) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956933029675162) (lf 990866691188293640) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056889) (lf 891787497708060680) (lf 1056889) (lf 1056889)))))) (node (node (node (node (node (lf 286725) (lf 3227907) (lf 1098953083654111240) (lf 286725)) (node (lf 8117414155484147122316) (lf 878297596123529256) (lf 108863597101106) (lf 8117414155484147122316)) (node (lf 66524279136281) (lf 9150341751067296202780) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510321755) (lf 860277698176778252) (lf 6510321755) (lf 6510321755))) (node (node (lf 40133852274697) (lf 3244337) (lf 7231970430594467725324) (lf 40133852274697)) (node (lf 1026915284114751620) (lf 136347495333923) (lf 13288439878) (lf 1026915284114751620)) (node (lf 1135011022429847708) (lf 927833887449972776) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1892515) (lf 945846088077295652) (lf 1892515) (lf 1892515))) (node (node (lf 13892706443) (lf 3359067) (lf 6936723459416915230756) (lf 13892706443)) (node (lf 8633913991695749628042) (lf 774698303697911824) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6107553867) (lf 8265042159511796252716) (lf 6107553867) (lf 6107553867)) (node (lf 7986913395) (lf 882810542673657912) (lf 7986913395) (lf 7986913395))) (node (node (lf 14429905047) (lf 819744752043212816) (lf 7453367402570055188518) (lf 14429905047)) (node (lf 92487031319405306755432466) (lf 92362466721816) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 133605092909203) (lf 1008926169741606964) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130745) (lf 1099000918718709842) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 1335443) (lf 3457297) (lf 7453376393276635529224) (lf 1335443)) (node (lf 1826977) (lf 783720904101576748) (lf 7748515317645549535288) (lf 1826977)) (node (lf 1531963) (lf 819740897712701468) (lf 1531963) (lf 1531963)) (node (lf 6241820701) (lf 9396019212) (lf 6241820701) (lf 6241820701))) (node (node (lf 5033271307) (lf 3506491) (lf 120955675049996) (lf 5033271307)) (node (lf 100616656707719) (lf 900827140340645946) (lf 16375513196) (lf 100616656707719)) (node (lf 614467) (lf 7822320299542938452008) (lf 614467) (lf 614467)) (node (lf 1876165) (lf 1099000915765919782) (lf 1876165) (lf 1876165))) (node (node (lf 10805715085) (lf 3228003) (lf 1098968476816900132) (lf 10805715085)) (node (lf 59927477755949) (lf 7822176171160722800656) (lf 59927477755949) (lf 59927477755949)) (node (lf 7315628107) (lf 837765192095268910) (lf 7315628107) (lf 7315628107)) (node (lf 68727597867093) (lf 1004413780195098684) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3959644179) (lf 107212852920344) (lf 103365502009386) (lf 3959644179)) (node (lf 64325524299827) (lf 981879282806915096) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327135043605) (lf 9150593969139103825978) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846119099) (lf 6124949611188743929864) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 13221568645) (lf 3440925) (lf 6789140486433576091660) (lf 13221568645)) (node (lf 2214797329) (lf 1008900885470511148) (lf 8117450201319434911804) (lf 2214797329)) (node (lf 7010609527555859234970) (lf 8043681221830785957916) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9298167940976811344028) (lf 828743701672427540) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 1946263563) (lf 3162439) (lf 828743699055116308) (lf 1946263563)) (node (lf 26940786647049) (lf 1117002669690388552) (lf 26940786647049) (lf 26940786647049)) (node (lf 1026937276495052932) (lf 6715398563727063498796) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15503777959) (lf 105015708942384) (lf 15503777959) (lf 15503777959))) (node (node (lf 14161240211) (lf 3277175) (lf 9002857874867945439268) (lf 14161240211)) (node (lf 103365704237196) (lf 6715398548333900709904) (lf 103365704237196) (lf 103365704237196)) (node (lf 13893198023) (lf 9298059828740921819182) (lf 13893198023) (lf 13893198023)) (node (lf 1135043461982863572) (lf 13154902084) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1286173) (lf 119859854393368) (lf 12348489776) (lf 1286173)) (node (lf 1499191) (lf 136347495333912) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 9150593980134220103758) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139105067049149) (lf 81372987424776) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 11208302727) (lf 3227943) (lf 846753699786522636) (lf 11208302727)) (node (lf 1368227) (lf 1008913530592428078) (lf 111063828348996) (lf 1368227)) (node (lf 4094074925) (lf 7895981175048344272936) (lf 4094074925) (lf 4094074925)) (node (lf 1585337444088922144) (lf 122605479493652) (lf 1585337444088922144) (lf 1585337444088922144))) (node (node (lf 702640716170477700) (lf 3490125) (lf 103364025614356) (lf 702640716170477700)) (node (lf 58827831877675) (lf 1135023667417153620) (lf 58827831877675) (lf 58827831877675)) (node (lf 8486466154191170060422) (lf 1135001672419278892) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742795) (lf 860290894866645042) (lf 7315742795) (lf 7315742795))) (node (node (lf 85771907383428) (lf 3408255) (lf 93469628776486) (lf 85771907383428)) (node (lf 26941189365801) (lf 8043681215233716191248) (lf 26941189365801) (lf 26941189365801)) (node (lf 63227757764691) (lf 1116994970222805044) (lf 63227757764691) (lf 63227757764691)) (node (lf 16712130775) (lf 945866978798223434) (lf 16712130775) (lf 16712130775))) (node (node (lf 103914386186381) (lf 900827138327379996) (lf 13556596784) (lf 103914386186381)) (node (lf 135802102669463) (lf 981897974504865816) (lf 135802102669463) (lf 135802102669463)) (node (lf 51133398212635) (lf 1004403881100640264) (lf 51133398212635) (lf 51133398212635)) (node (lf 14093889000144529899614) (lf 6789149491433807593480) (lf 14093889000144529899614) (lf 14093889000144529899614))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 7231952413996934955016) (lf 1106053)) (node (lf 270351) (lf 878301994170105896) (lf 8117477217419641045042) (lf 270351)) (node (lf 66524279119897) (lf 6715389547731715719196) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725718605909) (lf 1004400582834143244) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 79791760605864921497911300) (lf 3277107) (lf 846753703007846412) (lf 79791760605864921497911300)) (node (lf 56628540153895) (lf 138549404860468) (lf 945866979670638666) (lf 56628540153895)) (node (lf 1564847) (lf 1008898681950601256) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 990896932388569124) (lf 1990851) (lf 1990851))) (node (node (lf 7600842263877932630150) (lf 3490139) (lf 6789167521225479897124) (lf 7600842263877932630150)) (node (lf 26941055131661) (lf 954842291477086224) (lf 26941055131661) (lf 26941055131661)) (node (lf 58829979607051) (lf 8043708252224643252268) (lf 58829979607051) (lf 58829979607051)) (node (lf 8255332403) (lf 1004418177973239864) (lf 8255332403) (lf 8255332403))) (node (node (lf 18143619751945) (lf 927831143100301328) (lf 801734195516145706) (lf 18143619751945)) (node (lf 133602945163411) (lf 954855485616750616) (lf 133602945163411) (lf 133602945163411)) (node (lf 8929206032956583854226) (lf 1135030259721961524) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8389615707) (lf 1564780) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 872488965) (lf 3277077) (lf 909801898767892488) (lf 872488965)) (node (lf 1826971) (lf 819749701120606252) (lf 9002893914660080746552) (lf 1826971)) (node (lf 11584825526706189451290) (lf 954848888547082268) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 123709890978005) (lf 1098983321835044876) (lf 123709890978005) (lf 123709890978005))) (node (node (lf 5033385995) (lf 3375425) (lf 1098955282677858316) (lf 5033385995)) (node (lf 8486322024707362447522) (lf 1008908582051905594) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1663171) (lf 7822347321140702724136) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 860290894329774122) (lf 15369543845) (lf 15369543845))) (node (node (lf 1812111379) (lf 3178861) (lf 7305712384087305895972) (lf 1812111379)) (node (lf 59926403915789) (lf 6420241635954756255760) (lf 59926403915789) (lf 59926403915789)) (node (lf 6241689613) (lf 1116988373152989230) (lf 6241689613) (lf 6241689613)) (node (lf 112434676557187077582389300) (lf 14966816828) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 6107389979) (lf 107213926793240) (lf 11409391658) (lf 6107389979)) (node (lf 33538930286629) (lf 95661001654296) (lf 33538930286629) (lf 33538930286629)) (node (lf 121510330785941) (lf 9298086864632337252424) (lf 121510330785941) (lf 121510330785941)) (node (lf 70926889558125) (lf 7231754255613330292744) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 11074183301) (lf 3359007) (lf 90169349013516) (lf 11074183301)) (node (lf 6509830161) (lf 1116987273641484332) (lf 891816087560699964) (lf 6509830161)) (node (lf 9224227823600260169882) (lf 8265096193911231774748) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 794719) (lf 1004410478975811604) (lf 794719) (lf 794719))) (node (node (lf 3020038157) (lf 3293511) (lf 1098959680723877908) (lf 3020038157)) (node (lf 101716168335525) (lf 954876383787122766) (lf 101716168335525) (lf 101716168335525)) (node (lf 43435608825863) (lf 8264925065921484406828) (lf 43435608825863) (lf 43435608825863)) (node (lf 2040037) (lf 107758515421232) (lf 2040037) (lf 2040037))) (node (node (lf 15944596496403) (lf 3506553) (lf 9002893903664964468772) (lf 15944596496403)) (node (lf 26941189349415) (lf 819734300642934800) (lf 26941189349415) (lf 26941189349415)) (node (lf 15101190345) (lf 9150539919346505515054) (lf 15101190345) (lf 15101190345)) (node (lf 2023543) (lf 990899676537126980) (lf 2023543) (lf 2023543))) (node (node (lf 33537319477269) (lf 136350381572120) (lf 882808885621522480) (lf 33537319477269)) (node (lf 30239992635415) (lf 1116992771199516696) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104422856248573974) (lf 105012756471820) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1139548161054572732) (lf 6272631650169745866760) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 11208417415) (lf 3195179) (lf 9395634188) (lf 11208417415)) (node (lf 29140078370853) (lf 107214597963828) (lf 115461874925636) (lf 29140078370853)) (node (lf 8389107757) (lf 9297933724652820332584) (lf 8389107757) (lf 8389107757)) (node (lf 942181) (lf 105014366699556) (lf 942181) (lf 942181))) (node (node (lf 774704907479523460) (lf 3457359) (lf 9002893894868871446548) (lf 774704907479523460)) (node (lf 90068884532266470469812234) (lf 1135024766928781398) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 180324806475844) (lf 7822239236948668891180) (lf 180324806475844) (lf 180324806475844)) (node (lf 16846250155) (lf 891817741525762098) (lf 16846250155) (lf 16846250155))) (node (node (lf 954848892909928580) (lf 123156241842243) (lf 882796790993518630) (lf 954848892909928580)) (node (lf 26941189333009) (lf 8265105194513416765456) (lf 26941189333009) (lf 26941189333009)) (node (lf 63227623530515) (lf 981894675969933364) (lf 63227623530515) (lf 63227623530515)) (node (lf 16577781975) (lf 990902975072010314) (lf 16577781975) (lf 16577781975))) (node (node (lf 121506840682645) (lf 954870333855924252) (lf 884784) (lf 121506840682645)) (node (lf 7010591510958326464662) (lf 1008926169741606936) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357895706) (lf 1004410478170505224) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023647) (lf 765686706665242632) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 1597573) (lf 3178761) (lf 828737105475076104) (lf 1597573)) (node (lf 778267) (lf 954855490918711336) (lf 11946262578) (lf 778267)) (node (lf 66524279021593) (lf 7895981168451274506268) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725718605853) (lf 846753702135431180) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 756683911430455428) (lf 3424565) (lf 882782500026875916) (lf 756683911430455428)) (node (lf 56628003266567) (lf 927848737836482614) (lf 134153975529546) (lf 56628003266567)) (node (lf 1441184869865881632) (lf 7600878305864728363048) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1876069) (lf 1099000915631702052) (lf 1876069) (lf 1876069))) (node (node (lf 10035244958226898321416) (lf 3375457) (lf 801730896981262372) (lf 10035244958226898321416)) (node (lf 59926403964965) (lf 6346382602065745772560) (lf 59926403964965) (lf 59926403964965)) (node (lf 1053962173398212802) (lf 9298113870836938735660) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16443662547) (lf 105015709368376) (lf 16443662547) (lf 16443662547))) (node (node (lf 10330428900450345598996) (lf 981874338628845584) (lf 11408900138) (lf 10330428900450345598996)) (node (lf 1089973376418857106) (lf 1116985074618007576) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327672045651) (lf 7896107283534492270646) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980599027) (lf 16375513183) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1409392645) (lf 3408153) (lf 134149546344456) (lf 1409392645)) (node (lf 1564815) (lf 900814494413422636) (lf 115461069619256) (lf 1564815)) (node (lf 103916399648939) (lf 1134992876326256668) (lf 103916399648939) (lf 103916399648939)) (node (lf 121510733455517) (lf 747678908379611156) (lf 121510733455517) (lf 121510733455517))) (node (node (lf 11476770955) (lf 3506497) (lf 7231862348601457147924) (lf 11476770955)) (node (lf 1384489) (lf 1135014320964337722) (lf 1384489) (lf 1384489)) (node (lf 4899512325) (lf 9150539916047970631720) (lf 4899512325) (lf 4899512325)) (node (lf 7986798663) (lf 882798991828877354) (lf 7986798663) (lf 7986798663))) (node (node (lf 5570453523) (lf 3342701) (lf 6936804524210208047140) (lf 5570453523)) (node (lf 90673421238059478307651596) (lf 7600833256674315042832) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1495245658788495372) (lf 7379535394676855488558) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 136905641320661) (lf 1099000917242314812) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12550643867) (lf 107214597963800) (lf 891810587452260400) (lf 12550643867)) (node (lf 64325255864357) (lf 1116988373152940056) (lf 64325255864357) (lf 64325255864357)) (node (lf 134705007206597) (lf 8265105225299742343240) (lf 134705007206597) (lf 134705007206597)) (node (lf 68726792364093) (lf 6124985639985762959368) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1105927) (lf 3178789) (lf 91268860657676) (lf 1105927)) (node (lf 15100813457) (lf 107214061076526) (lf 9002920938456868274236) (lf 15100813457)) (node (lf 4094124061) (lf 9150593952646429409308) (lf 4094124061) (lf 4094124061)) (node (lf 1843423) (lf 909808494965243924) (lf 1843423) (lf 1843423))) (node (node (lf 86321394720907) (lf 3457353) (lf 7305712375291212873748) (lf 86321394720907)) (node (lf 101716168319113) (lf 1117005970372755534) (lf 101716168319113) (lf 101716168319113)) (node (lf 56630687883271) (lf 837764092583641132) (lf 56630687883271) (lf 56630687883271)) (node (lf 16711983273) (lf 1564720) (lf 16711983273) (lf 16711983273))) (node (node (lf 46732801155093) (lf 3375485) (lf 909817291930681380) (lf 46732801155093)) (node (lf 11142049619144025096206) (lf 1116971880478572560) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 1695889) (lf 954863182198259764) (lf 1695889) (lf 1695889)) (node (lf 8121147447) (lf 1098986074036666436) (lf 8121147447) (lf 8121147447))) (node (node (lf 51131384569869) (lf 774708756574732316) (lf 103361341259824) (lf 51131384569869)) (node (lf 11437512781245968695334) (lf 1135009369000722456) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 135804116066455) (lf 860268901815189512) (lf 135804116066455) (lf 135804116066455)) (node (lf 1056887) (lf 6936714436824497684488) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1122313) (lf 3375405) (lf 6936777489418304241676) (lf 1122313)) (node (lf 88255274414891845003001860) (lf 109964249595956) (lf 134153572876356) (lf 88255274414891845003001860)) (node (lf 95509714816837451367415836) (lf 7379481348182792060968) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1892581) (lf 860290893927120932) (lf 1892581) (lf 1892581))) (node (node (lf 3154239499) (lf 3195219) (lf 111060607123476) (lf 3154239499)) (node (lf 129205167038635) (lf 1135026965952036954) (lf 129205167038635) (lf 129205167038635)) (node (lf 13490512069) (lf 7379535393577343860780) (lf 13490512069) (lf 13490512069)) (node (lf 68726792478765) (lf 14966734898) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 3691192343) (lf 756694357259911184) (lf 6789203551122010554406) (lf 3691192343)) (node (lf 3288702993) (lf 819740897712504856) (lf 3288702993) (lf 3288702993)) (node (lf 102157552558725185994768402) (lf 1117005965339246644) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2039929) (lf 1099000918181838922) (lf 2039929) (lf 2039929))) (node (node (lf 103914386137229) (lf 1008913529384468508) (lf 6936804531906789441586) (lf 103914386137229)) (node (lf 9076653868811560468630) (lf 1135043453861691416) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733373595) (lf 9127583752) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658067553) (lf 828737101985349640) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 1597575) (lf 3178765) (lf 7453367386077380771848) (lf 1597575)) (node (lf 1319067) (lf 1008913530189774888) (lf 103366441533496) (lf 1319067)) (node (lf 16644513974) (lf 9297933718055750565916) (lf 16644513974) (lf 16644513974)) (node (lf 8389402717) (lf 909832137485139980) (lf 8389402717) (lf 8389402717))) (node (node (lf 900812294115631238) (lf 3522871) (lf 8117477196528920117260) (lf 900812294115631238)) (node (lf 88859811120682653817520134) (lf 1008906383028650038) (lf 14093746258) (lf 88859811120682653817520134)) (node (lf 1441222253261226016) (lf 9297978760649094119464) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 7852564549) (lf 882796792805621798) (lf 7852564549) (lf 7852564549))) (node (node (lf 9731956877) (lf 3490145) (lf 891802890870849572) (lf 9731956877)) (node (lf 33538393350181) (lf 6346436645261274316816) (lf 33538393350181) (lf 33538393350181)) (node (lf 8634058124478159274122) (lf 9150593961442522431532) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846315731) (lf 882810542942093372) (lf 16846315731) (lf 16846315731))) (node (node (lf 1269787) (lf 1116982327450206224) (lf 6936777505910978658346) (lf 1269787)) (node (lf 31339638579221) (lf 819749693805658136) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135158293) (lf 9150593966940080570422) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315739) (lf 134153237332076) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 4630814725) (lf 3244315) (lf 6936642381429482881036) (lf 4630814725)) (node (lf 2214830105) (lf 963864889196724268) (lf 134152767569976) (lf 2214830105)) (node (lf 138001394393259) (lf 8264979100320919928860) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103322218653) (lf 122605479002132) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 11476885643) (lf 3195205) (lf 6936723450620822208532) (lf 11476885643)) (node (lf 31339370061863) (lf 963880284506996808) (lf 31339370061863) (lf 31339370061863)) (node (lf 1026937276696404162) (lf 9150593959243499175976) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1892551) (lf 990896932791222314) (lf 1892551) (lf 1892551))) (node (node (lf 14161191059) (lf 3277173) (lf 828752498637864996) (lf 14161191059)) (node (lf 103915460010125) (lf 8264916043329066860560) (lf 103915460010125) (lf 103915460010125)) (node (lf 43435743043599) (lf 7896107279136445759534) (lf 43435743043599) (lf 43435743043599)) (node (lf 136905641205973) (lf 909834883244310596) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12550627467) (lf 113262784528408) (lf 882806686598234160) (lf 12550627467)) (node (lf 64325524299797) (lf 116553870114840) (lf 64325524299797) (lf 64325524299797)) (node (lf 1098999269653364932) (lf 9298276015816687157320) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 114852675792889672121417788) (lf 6789068426640514777096) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 4765048839) (lf 3309861) (lf 93467883945996) (lf 4765048839)) (node (lf 319523) (lf 954870335063883822) (lf 134153036005436) (lf 319523)) (node (lf 68723570860085) (lf 6862963506918730334248) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843297) (lf 9932890132) (lf 1843297) (lf 1843297))) (node (node (lf 95117487743109) (lf 3342667) (lf 7231952420594004721684) (lf 95117487743109)) (node (lf 828755251310133384) (lf 981901280086278228) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 127008023109831) (lf 963864884029063212) (lf 127008023109831) (lf 127008023109831)) (node (lf 1646761) (lf 12818677808) (lf 1646761) (lf 1646761))) (node (node (lf 83418980840616371454885892) (lf 3506557) (lf 134151425392676) (lf 83418980840616371454885892)) (node (lf 855780147877691534) (lf 7379535378184181071888) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1843345) (lf 1135007169977434164) (lf 1843345) (lf 1843345)) (node (lf 7986667575) (lf 14966898758) (lf 7986667575) (lf 7986667575))) (node (node (lf 85837127663781805736280076) (lf 819744752848519196) (lf 990899676335603760) (lf 85837127663781805736280076)) (node (lf 101717107957911) (lf 981894675969933336) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568553853078) (lf 105012487651336) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1007727) (lf 8117306057544056471560) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13745036271621) (lf 3408175) (lf 7453313345080875483148) (lf 13745036271621)) (node (lf 774711505958748292) (lf 117660831105076) (lf 111063962566726) (lf 774711505958748292)) (node (lf 139100905906333) (lf 9150368779262130241576) (lf 139100905906333) (lf 139100905906333)) (node (lf 1876131) (lf 891817740586237988) (lf 1876131) (lf 1876131))) (node (node (lf 9731956871) (lf 3424597) (lf 9932996628) (lf 9731956871)) (node (lf 6862972516324592599178) (lf 1135030264486920288) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1646789) (lf 7600959372857044434988) (lf 1646789) (lf 1646789)) (node (lf 7449960527) (lf 1098983324385181746) (lf 7449960527) (lf 7449960527))) (node (node (lf 12282159251) (lf 878296495001272336) (lf 9002839861568947552294) (lf 12282159251)) (node (lf 32439284441139) (lf 1116978477548142616) (lf 32439284441139) (lf 32439284441139)) (node (lf 120410953392339) (lf 1135023662652096564) (lf 120410953392339) (lf 120410953392339)) (node (lf 1693419988264583224) (lf 990907379560972370) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 6936696433977169445004) (lf 774711497837576227) (lf 103366038880306) (lf 6936696433977169445004)) (node (lf 66524279136309) (lf 7379454319987958022172) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029609626) (lf 105012488142856) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056865) (lf 945830694041813000) (lf 1056865) (lf 1056865)))))) (node (node (node (node (node (lf 155655) (lf 3260675) (lf 6936777487219280986120) (lf 155655)) (node (lf 8117414157133615890572) (lf 92369915904040) (lf 8117459203021131530290) (lf 8117414157133615890572)) (node (lf 3825639465) (lf 9297915703657241051164) (lf 3825639465) (lf 3825639465)) (node (lf 68725987057755) (lf 860280996711710732) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 40134926016521) (lf 3326257) (lf 7305757406889440149516) (lf 40134926016521)) (node (lf 1368103) (lf 136350381572148) (lf 134153707094086) (lf 1368103)) (node (lf 138551150084252) (lf 954855485616848936) (lf 138551150084252) (lf 138551150084252)) (node (lf 1990891) (lf 12819136548) (lf 1990891) (lf 1990891))) (node (node (lf 11745222791) (lf 3391835) (lf 91270471270436) (lf 11745222791)) (node (lf 1417261) (lf 79168327057424) (lf 1417261) (lf 1417261)) (node (lf 7181295691) (lf 9150485875051465343020) (lf 7181295691) (lf 7181295691)) (node (lf 7852679251) (lf 882806688410271800) (lf 7852679251) (lf 7852679251))) (node (node (lf 963870385950048390) (lf 837759150552727568) (lf 107763280150566) (lf 963870385950048390)) (node (lf 92487031319406406267060242) (lf 819747494782369816) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8929206034056162730178) (lf 1117012562409111604) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712114361) (lf 14765514844) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 1597587) (lf 3490065) (lf 108860778528776) (lf 1597587)) (node (lf 1269911) (lf 878297596391964716) (lf 107764488110136) (lf 1269911)) (node (lf 33539064487979) (lf 837755296490618908) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718556701) (lf 14966423564) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 2885804043) (lf 3522875) (lf 9396125708) (lf 2885804043)) (node (lf 100617059360903) (lf 954870335869190202) (lf 1098999263142969436) (lf 100617059360903)) (node (lf 680003) (lf 8265042157312772997160) (lf 680003) (lf 680003)) (node (lf 1876133) (lf 105014769352746) (lf 1876133) (lf 1876133))) (node (node (lf 10805715081) (lf 3260771) (lf 6789203550022498926628) (lf 10805715081)) (node (lf 59926672416781) (lf 7895963147455695224848) (lf 59926672416781) (lf 59926672416781)) (node (lf 6241738765) (lf 900815587817979950) (lf 6241738765) (lf 6241738765)) (node (lf 68727597867061) (lf 945860937725395004) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 6107127827) (lf 92369915805720) (lf 846770195682263082) (lf 6107127827)) (node (lf 29140480991253) (lf 1008900880973791256) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544200348022960848916) (lf 7822347338732888768584) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 9298289549712696230074) (lf 630578717843881992) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 10000375941) (lf 3473693) (lf 6936714439023520940044) (lf 10000375941)) (node (lf 270361) (lf 1008913530458210348) (lf 882808888305942588) (lf 270361)) (node (lf 9224227824150620029098) (lf 8265042150715703230492) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1135030266232520860) (lf 860290892853379092) (lf 1135030266232520860) (lf 1135030266232520860))) (node (node (lf 1140957189) (lf 3211591) (lf 846758097833033748) (lf 1140957189)) (node (lf 31338833158153) (lf 1117002671837872200) (lf 31338833158153) (lf 31338833158153)) (node (lf 1630279) (lf 6862972516317008347180) (lf 1630279) (lf 1630279)) (node (lf 2040039) (lf 122607894986800) (lf 2040039) (lf 2040039))) (node (node (lf 14161436819) (lf 3375481) (lf 7453367401470543560740) (lf 14161436819)) (node (lf 846771849111306380) (lf 7379481334988652527632) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13893197967) (lf 7822347324439237607470) (lf 13893197967) (lf 13893197967)) (node (lf 1117027414004498644) (lf 13154115652) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 15944730714125) (lf 123156241842200) (lf 990893079265738800) (lf 15944730714125)) (node (lf 31339772796967) (lf 900819985864507416) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269653250196) (lf 9298167936022699835476) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104664395965) (lf 666607518889443336) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 13355786375) (lf 3309863) (lf 882782497342357516) (lf 13355786375)) (node (lf 1400995) (lf 1116999921649516590) (lf 8117477227315245695044) (lf 1400995)) (node (lf 4094074909) (lf 8043555127638289121320) (lf 4094074909) (lf 4094074909)) (node (lf 15101304993) (lf 1098983322371915796) (lf 15101304993) (lf 15101304993))) (node (node (lf 774698310208405636) (lf 3359055) (lf 9002857866071852417044) (lf 774698310208405636)) (node (lf 32438747488267) (lf 981902379597906006) (lf 32438747488267) (lf 32438747488267)) (node (lf 8486466157489704943750) (lf 6863008545114027376684) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742763) (lf 1004406082942500914) (lf 7315742763) (lf 7315742763))) (node (node (lf 954848892909928580) (lf 3473791) (lf 801731996492890150) (lf 954848892909928580)) (node (lf 3288719405) (lf 8265042144118633463824) (lf 3288719405) (lf 3288719405)) (node (lf 47834460741651) (lf 1135009369000722484) (lf 47834460741651) (lf 47834460741651)) (node (lf 16712130743) (lf 13557555274) (lf 16712130743) (lf 16712130743))) (node (node (lf 121506572230797) (lf 927831143905607708) (lf 111057922768944) (lf 121506572230797)) (node (lf 100617327796375) (lf 1117005965339246616) (lf 100617327796375) (lf 100617327796375)) (node (lf 67626072694859) (lf 1004406080123928584) (lf 67626072694859) (lf 67626072694859)) (node (lf 2056439) (lf 7231871349203642138632) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 1138821) (lf 3326211) (lf 7453313342881852227592) (lf 1138821)) (node (lf 778273) (lf 900812295390167080) (lf 9002920932959310135346) (lf 778273)) (node (lf 3825541145) (lf 6862963500321660567580) (lf 3825541145) (lf 3825541145)) (node (lf 51133398294557) (lf 860288693293219852) (lf 51133398294557) (lf 51133398294557))) (node (node (lf 79791760605869319544422404) (lf 3309875) (lf 7453367388276404027404) (lf 79791760605869319544422404)) (node (lf 56627600613383) (lf 138546787147828) (lf 9002956974950468698186) (lf 56627600613383)) (node (lf 4094107697) (lf 1116985074618105896) (lf 4094107697) (lf 4094107697)) (node (lf 1990819) (lf 990882084351082532) (lf 1990819) (lf 1990819))) (node (node (lf 1187857) (lf 3539291) (lf 6936741473815424745508) (lf 1187857)) (node (lf 59926672416811) (lf 1008885487810838544) (lf 59926672416811) (lf 59926672416811)) (node (lf 99740291233317385788735498) (lf 8265069181109560524844) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7718199347) (lf 12819300408) (lf 7718199347) (lf 7718199347))) (node (node (lf 31337759285257) (lf 954870333050617872) (lf 846770192460939306) (lf 31337759285257)) (node (lf 837769598262853778) (lf 963862685005709336) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8929206034056095482002) (lf 1135043453861691444) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615675) (lf 884831) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1409359877) (lf 3293461) (lf 115457848393736) (lf 1409359877)) (node (lf 1237135) (lf 878301994438541356) (lf 108863999754296) (lf 1237135)) (node (lf 11585104750433446281258) (lf 981870486713958428) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 139103322218715) (lf 1099000914021089292) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 5033517067) (lf 3408193) (lf 738671705970737172) (lf 5033517067)) (node (lf 8486285992611741450374) (lf 1008913531397734458) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1728707) (lf 8265069178910537269288) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 846770194809847850) (lf 1892455) (lf 1892455))) (node (node (lf 3422724115) (lf 3195245) (lf 7453286336677250744356) (lf 3422724115)) (node (lf 59927477723149) (lf 774698304234946576) (lf 59927477723149) (lf 59927477723149)) (node (lf 7315431437) (lf 1135002771930906670) (lf 7315431437) (lf 7315431437)) (node (lf 112434528969722038816768052) (lf 105015977803836) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 85232590957988797898440714) (lf 95668450738200) (lf 828760191729549360) (lf 85232590957988797898440714)) (node (lf 33538930286613) (lf 900815587817930776) (lf 33538930286613) (lf 33538930286613)) (node (lf 134704470319301) (lf 9150539933640156676168) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727329366109) (lf 76974940848136) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 13221666949) (lf 3408159) (lf 738667311950757900) (lf 13221666949)) (node (lf 794657) (lf 1116999921515298860) (lf 111063291478076) (lf 794657)) (node (lf 1548349) (lf 9298113862040845713436) (lf 1548349) (lf 1548349)) (node (lf 778331) (lf 891817739512496148) (lf 778331) (lf 778331))) (node (node (lf 1946263557) (lf 3342663) (lf 6789203541226405904404) (lf 1946263557)) (node (lf 11342766245) (lf 963883583041880142) (lf 11342766245) (lf 11342766245)) (node (lf 56630687899719) (lf 9150368781461153497132) (lf 56630687899719) (lf 56630687899719)) (node (lf 1876169) (lf 122608700391472) (lf 1876169) (lf 1876169))) (node (node (lf 29139004497941) (lf 3539321) (lf 108862657576996) (lf 29139004497941)) (node (lf 26941189349391) (lf 900799095143563280) (lf 26941189349391) (lf 26941189349391)) (node (lf 1695945) (lf 9298113871936450363438) (lf 1695945) (lf 1695945)) (node (lf 8121147507) (lf 107764958199876) (lf 8121147507) (lf 8121147507))) (node (node (lf 33537050976269) (lf 136347495456792) (lf 909830483788398640) (lf 33537050976269)) (node (lf 65424633258023) (lf 1135007169977434136) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116164807) (lf 12818571312) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104999932092) (lf 738665108900970504) (lf 139104999932092) (lf 139104999932092)))) (node (node (node (lf 13355901063) (lf 3244331) (lf 990868890009862156) (lf 13355901063)) (node (lf 88253503491431971867082756) (lf 102265520603188) (lf 9002956971651933814852) (lf 88253503491431971867082756)) (node (lf 8389107741) (lf 783718697629237288) (lf 8389107741) (lf 8389107741)) (node (lf 942183) (lf 1004400584444756004) (lf 942183) (lf 942183))) (node (node (lf 1171471) (lf 3490127) (lf 108861583835156) (lf 1171471)) (node (lf 102816082665643) (lf 1008926174237950042) (lf 102816082665643) (lf 102816082665643)) (node (lf 1477220814650114056) (lf 8264961094718503436332) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 15772246187) (lf 909832140035276850) (lf 15772246187) (lf 15772246187))) (node (node (lf 116558702747780) (lf 89619861536784) (lf 11140464678) (lf 116558702747780)) (node (lf 3288719377) (lf 756690501989793816) (lf 3288719377) (lf 3288719377)) (node (lf 63228026216531) (lf 1008916274136809524) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577781943) (lf 111063493083210) (lf 16577781943) (lf 16577781943))) (node (node (lf 103914654638221) (lf 963877533110681628) (lf 16375513136) (lf 103914654638221)) (node (lf 9076653869361651925158) (lf 1117012562409111576) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733439179) (lf 945860934235734024) (lf 121510733439179) (lf 121510733439179)) (node (lf 2023615) (lf 93467615510536) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 1138823) (lf 3211529) (lf 103363220307976) (lf 1138823)) (node (lf 188431) (lf 954870334661230632) (lf 134152364916786) (lf 188431)) (node (lf 136901614297257) (lf 8043555121041219354652) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510321749) (lf 1004406080392364044) (lf 6510321749) (lf 6510321749))) (node (node (lf 900799099506311300) (lf 3359031) (lf 108861046964236) (lf 900799099506311300)) (node (lf 88858040197222780681601030) (lf 954870335600754742) (lf 990902975944425546) (lf 88858040197222780681601030)) (node (lf 1441222253529727024) (lf 7822239234749645635624) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 7852630117) (lf 1004400584578973734) (lf 7852630117) (lf 7852630117))) (node (node (lf 10035244966473436872716) (lf 3408225) (lf 828752495148138532) (lf 10035244966473436872716)) (node (lf 33538124898317) (lf 702640710196887568) (lf 33538124898317) (lf 33538124898317)) (node (lf 981897982089117834) (lf 8265105209906579554348) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16443662515) (lf 122607895412792) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330428896601853558792) (lf 981891930814890000) (lf 990885382684278826) (lf 10330428896601853558792)) (node (lf 8929061901273685835922) (lf 1134999473395925016) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51132995624981) (lf 9150485880549023481910) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980599019) (lf 16376389748) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 2483134469) (lf 3424537) (lf 990866692060708872) (lf 2483134469)) (node (lf 1826959) (lf 900827139401121836) (lf 9002956965054864048184) (lf 1826959)) (node (lf 103916399648923) (lf 7379517370382741323804) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103053766813) (lf 1004393986301149204) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 13624254603) (lf 3522881) (lf 7305649324896429572116) (lf 13624254603)) (node (lf 26940786663461) (lf 927851487487967304) (lf 26940786663461) (lf 26940786663461)) (node (lf 97926681115941660810297348) (lf 8265105207707556298792) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986798631) (lf 945860936517435434) (lf 7986798631) (lf 7986798631))) (node (node (lf 10134659219) (lf 3285391) (lf 7231952429390097743908) (lf 10134659219)) (node (lf 103915460059301) (lf 7822194185559232315408) (lf 103915460059301) (lf 103915460059301)) (node (lf 1495254456089526284) (lf 7822257252446690033710) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 139104664576213) (lf 891820491177246788) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14698127515) (lf 107214866432024) (lf 11945787440) (lf 14698127515)) (node (lf 64325255864341) (lf 100059182432280) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510330671253) (lf 9298122893429356281928) (lf 121510330671253) (lf 121510330671253)) (node (lf 114852675792889672658419804) (lf 6272559592575707807752) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 2617319431) (lf 3195173) (lf 765688905688498188) (lf 2617319431)) (node (lf 123156108116112) (lf 837765199141748782) (lf 115461338054716) (lf 123156108116112)) (node (lf 8389107771) (lf 6420241649148895789096) (lf 8389107771) (lf 8389107771)) (node (lf 1827035) (lf 945860935041040404) (lf 1827035) (lf 1827035))) (node (node (lf 95117487743115) (lf 3162443) (lf 97866467393556) (lf 95117487743115)) (node (lf 12416524453) (lf 1135020368882270286) (lf 12416524453) (lf 12416524453)) (node (lf 98530627489893313900199942) (lf 900814488306352172) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15369576617) (lf 1826864) (lf 15369576617) (lf 15369576617))) (node (node (lf 46732801187861) (lf 3391869) (lf 115459727441956) (lf 46732801187861)) (node (lf 11142328842871013457934) (lf 1134986279256490000) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1843401) (lf 981884780365135924) (lf 1843401) (lf 1843401)) (node (lf 7986896951) (lf 1099000917779185732) (lf 7986896951) (lf 7986896951))) (node (node (lf 85835946946058649289785356) (lf 783715955829489692) (lf 1098981670956531760) (lf 85835946946058649289785356)) (node (lf 11437512781245968695318) (lf 927851479636181016) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1108007568553951430) (lf 666607518017028104) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1056879) (lf 7305649318299359805448) (lf 1056879) (lf 1056879)))) (node (node (node (lf 13745036271623) (lf 3391789) (lf 97865930522636) (lf 13745036271623)) (node (lf 88255274414894044026257412) (lf 113260637044788) (lf 990899677409542212) (lf 88255274414894044026257412)) (node (lf 103916399599773) (lf 7822203205952626606120) (lf 103916399599773) (lf 103916399599773)) (node (lf 1925349) (lf 1004406082002976804) (lf 1925349) (lf 1925349))) (node (node (lf 3154239495) (lf 3277139) (lf 9002920916466635718676) (lf 3154239495)) (node (lf 129204227498123) (lf 1117015863829921888) (lf 129204227498123) (lf 129204227498123)) (node (lf 1646791) (lf 7822257251347178405932) (lf 1646791) (lf 1646791)) (node (lf 8389501029) (lf 990896933328093234) (lf 8389501029) (lf 8389501029))) (node (node (lf 5838675991) (lf 878294295977984016) (lf 6936777503711955402790) (lf 5838675991)) (node (lf 3288670225) (lf 837755296490422296) (lf 3288670225) (lf 3288670225)) (node (lf 102158438002440724053245970) (lf 981901273039798324) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1693423836756623476) (lf 14094426194) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 121506572181645) (lf 1116999920441557020) (lf 7305739413381651562546) (lf 121506572181645)) (node (lf 1515577) (lf 6346436651858344083484) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675210) (lf 14966390792) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056893) (lf 846751500763267080) (lf 1056893) (lf 1056893))))) (node (node (node (node (lf 1204363) (lf 3375377) (lf 107761266884616) (lf 1204363)) (node (lf 1319063) (lf 1116985077504344104) (lf 846777892263657528) (lf 1319063)) (node (lf 136351858475176) (lf 783712100559470620) (lf 136351858475176) (lf 136351858475176)) (node (lf 6510321693) (lf 1004413776973873164) (lf 6510321693) (lf 6510321693))) (node (node (lf 900812294115631236) (lf 3359035) (lf 909804097791148044) (lf 900812294115631236)) (node (lf 100617059377319) (lf 1008913531129298998) (lf 134154512400466) (lf 100617059377319)) (node (lf 1597507) (lf 7379535391378320605224) (lf 1597507) (lf 1597507)) (node (lf 7852564517) (lf 12819152934) (lf 7852564517) (lf 7852564517))) (node (node (lf 9731956873) (lf 3514795) (lf 11006246948) (lf 9731956873)) (node (lf 26941055082509) (lf 6420223621556246741008) (lf 26941055082509) (lf 26941055082509)) (node (lf 6241738821) (lf 9298167914032467279916) (lf 6241738821) (lf 6241738821)) (node (lf 16846315699) (lf 882808887433527356) (lf 16846315699) (lf 16846315699))) (node (node (lf 1946378251) (lf 1116999919636250640) (lf 101166478721066) (lf 1946378251)) (node (lf 64325255864371) (lf 900814488306286616) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327672045637) (lf 8043681238323460374586) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315707) (lf 134155384815724) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 9463472261) (lf 3277083) (lf 81373255860236) (lf 9463472261)) (node (lf 2214830097) (lf 963877534184423468) (lf 990893080339775544) (lf 2214830097)) (node (lf 102816351084699) (lf 9297996768450533867548) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103053717661) (lf 860285395295158292) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 13624369291) (lf 3260741) (lf 6936741465019331723284) (lf 13624369291)) (node (lf 26940786663433) (lf 981894683016511560) (lf 26940786663433) (lf 26940786663433)) (node (lf 954873085387358340) (lf 9298167911833444024360) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1892519) (lf 105014769844266) (lf 1892519) (lf 1892519))) (node (node (lf 12013723795) (lf 3309941) (lf 9002839860469435924516) (lf 12013723795)) (node (lf 846771849111306380) (lf 9150359758868735950864) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12322848423038629232654) (lf 8043681231726390607918) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 139104664461525) (lf 1004413780731969604) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14698111115) (lf 116561319460888) (lf 891813885987192880) (lf 14698111115)) (node (lf 64324987297813) (lf 117653515960344) (lf 64324987297813) (lf 64324987297813)) (node (lf 990909030104334484) (lf 8043744299713359953998) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 114852675792886373586534460) (lf 6936642379230459625480) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 79187223900077411688054791) (lf 3326245) (lf 765688909715030028) (lf 79187223900077411688054791)) (node (lf 352291) (lf 981880387217866798) (lf 990895279363031100) (lf 352291)) (node (lf 33539064438813) (lf 7379472340983537303592) (lf 33539064438813) (lf 33539064438813)) (node (lf 1585337444088922204) (lf 14966489108) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 95118293082253) (lf 3375437) (lf 7748461254658811691028) (lf 95118293082253)) (node (lf 1400875) (lf 1008922875703066708) (lf 1400875) (lf 1400875)) (node (lf 8486466157489772093634) (lf 981879282806980652) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16711753897) (lf 134153237332016) (lf 16711753897) (lf 16711753897))) (node (node (lf 83418980840616371656237060) (lf 3539325) (lf 1098968476817391652) (lf 83418980840616371656237060)) (node (lf 104465350082726) (lf 7600959357463881646096) (lf 104465350082726) (lf 104465350082726)) (node (lf 123159128375440) (lf 900822184887795764) (lf 123159128375440) (lf 123159128375440)) (node (lf 113038991888536552793096246) (lf 990900782491205702) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 85837127663781805736230924) (lf 878301993364799516) (lf 107759387836464) (lf 85837127663781805736230924)) (node (lf 135802102669491) (lf 1008916274136809496) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798001593970114710) (lf 860285394489851912) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007711) (lf 738665112927502344) (lf 1007711) (lf 1007711)))) (node (node (node (lf 40133315338245) (lf 3506479) (lf 101164465455116) (lf 40133315338245)) (node (lf 1026915284316102818) (lf 119859854393396) (lf 115462009143366) (lf 1026915284316102818)) (node (lf 103916332482716) (lf 819747494782468136) (lf 103916332482716) (lf 103916332482716)) (node (lf 1925351) (lf 909832139095752740) (lf 1925351) (lf 1925351))) (node (node (lf 11745239183) (lf 3359063) (lf 134150351650836) (lf 11745239183)) (node (lf 8633913991695816810658) (lf 1135043458626453624) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 13490495625) (lf 7822320301741961707564) (lf 13490495625) (lf 13490495625)) (node (lf 7449927727) (lf 1099000916571226162) (lf 7449927727) (lf 7449927727))) (node (node (lf 14429642899) (lf 878297594512916496) (lf 7453331373773036159014) (lf 14429642899)) (node (lf 32439284424723) (lf 1134992876326060056) (lf 32439284424723) (lf 32439284424723)) (node (lf 133605092925651) (lf 1008923970718318644) (lf 133605092925651) (lf 133605092925651)) (node (lf 1693423836756623416) (lf 990907373118521426) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 8117288054694580748428) (lf 774711505823563816) (lf 9002857882564526833714) (lf 8117288054694580748428)) (node (lf 3825655849) (lf 7600815248872875294748) (lf 3825655849) (lf 3825655849)) (node (lf 9224371956382669815962) (lf 1098983321566609416) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162371) (lf 9127198728) (lf 3162371) (lf 3162371)))))))
set_option maxRecDepth 524288 in
private def p36169 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a4a9d2c683003a0ac2224c48908914e8e37380a30ce60bac4958873915621ca64dc40f0802326a9d0c05109894e7e5e683ff17294e7609e858ca737005400e8094a733019415853978cae19642c353958d861fc29c9c2ef088d0e0e1308382a7230c941979042a71f1e6c224538d895e162a9c5c3ff178d20664898818a713099435f82aca70f03c41ac444b8912112a9c2c4890f36112a9c1c1b504054e0637780c106054af63f987270f7542ae2468362a13f427c82f9059061e423282fd2af0616417a84fd05720ca0c64838509d86464af2176c25f01460bb284ad07f031e40fa849d09d212a424c29090aaa12b427484f851f2129427e292909da13e4274295908ea6ff350c1b78b68a6fb4b1c9be84010826356a9bed2c7178a100c5db537b809a059293bc5270a4649da9bcc25f015e0bb29bbc263067a0a129bac7450e2a16fa460c91311810a0e356805105054dce3558742a6e304c401c83bf0b3a4c049b7d2f902b520be489882e84fb012413e48f78d3e096c47b88f3126e254442d893b04ea1054397428580920a12418c8c3115620c29b6c05101d94b2636292c8a6d71fdc24c536981be0364959806900514d9e34d86e704be028c98d82eb26cb001442a5363911220aa9b0c2810fe14d7e3c287f0a6bb02bc175488992a222229adc263009a0a0a93dd35b0d3e1a6c93d535ba2961a5c8a648bd828e163a40bc81711794d6635380eca6af12ac035810b09cd0e3601492cf071a0fc29aac6a726a70ce402480eca6a302dc28b534f836e06cc28b534d8cb24b4401481b104714d2e456887b92c621ea331c64d0cc60764421c9170f2b256442142818f2e1e5434940ed84c60a02074c0e9001e03b2157c265055d4d2605b8518a593099496453478dd6146428a80210f3a1a4a109c5e90bd614a41098116a68b1e6431b87cea687068c2f65341816e146a99fc79d0b0217ea99ec64d049e4cdc331933b916a247648f891ca6730ffc99bc24f09394cd602392e300514cce3c981ad08614cc624487a30fe14cbe32a863b0cd14cb632b84890f4a1fc2994c04f0981081e390814707250816102821d040d4c4e1d585a5025e0572988c273261f0234985c857102f254c40b48098246140404c46958d2a1a9c352913b244e096c01e880926164ca413b530b8d4e4c4c89d480d808e0592404c85d101a2304404930f2439202642d8809127a1a8c91e86a5244e48ec353913b0d2a19ec33b8521262214ac91892392616146c98b85ef0e0e48d2987c6a5244e48ec297907f0a4214ac918923903f64c443529227247614bc83f930f202200fc995c12301c94c3e352922709421a9c89d803d0d4648f433d8677261e13ac91785450a314ca635292270d4e1a8c91d852f20fe44ec91e83bf07760ea4870921d23f24c9609d9324a64f07142f087a90c914c9602381f502c94c8e3cd87f0a6430c1c075531f91fe258c419530b8b4a167c2cc90e1247248d409e930aa61f1a5433d8677096e167c2cc930f0a354c2e33d86790b221664985531d8f5e168c398531b84b600dc1968276a63307140ae4931928624c2090c1ef0242038a98bc3bb262b1ec43985313a4760c848e253118a4214bc91880b720fd4c3e91c85ef24694c363b8818507e14c2e91a85ef0b194c2600b800f012d4c1e011800f09814c1600b800f0246025a981c59d02620572980c69f077e09da97fc771030a176a97ec24304361984426896312294bee0ae92f990b620b649b882ca5ef1e0c3f852f580961302979c1770ea64bc60cc92ef8efe4bb641d891f12994bae0ba875507b21dfc44b8963128d05be3cc85fa82d31a9c13f409f82de00440b4409d813e003404e52e5895a4b92974c6bf05a20f8403682b0a5cf4b8c0b252e58dde030428c52e3827204dc11c52e19112254449d52bb891a0d822a5c65b0a954ace0f081eb01b208e409b826501ca00a40f081eb2565235e13492ba919b219c48988cc918b254446b48019002231296cc2630505238e49c88e290d712a496c400592a221aa000c00500021b9c17552db901223da463c6a525b52236404888c9007200c46352df8d5a4b52431c86312a6222a96ec95310c54b6e25484fd09814b6635485bb09890d76246835ca5af12a427984c090c32544430486f928621ba96ac26305094b4e48d882592722092968c17f030600a2967c18102fa00a2966c799036e17ea965c0f106de046229bc6f9019a14da964c07105611d2e048809300511d163a586790e894b1e20583f908122f32962d2c320ae0cb48cc52c386420c7c184905ea58309941ad82fca57f456c88f8327209941468af9125064e4142839c32d064241ca95ec327061a469a95dc13b0e2e0e4a919c1b3036e146a911d2bb246614bc91152bb8a52148c91551fb8a52148c92351f584ca007434182b2a2670884114820284e7096c1395129a26647d48949145073647fa899d1fb07620e641d69132a2530e7c1da9128a57344641d491b0a3eb47d48fdd1fb074a0eec89351fba27e0e848fd51f5a26a47d41d49220a56f102420589d0a56b01a4959c06d04714ac602584c4a073011c0b64fa19f463e84016803120713e867d18fb3006e3e827d1c02f006a00e47d152af865e0c9418c9056a55b0c64192832b22154aae95590a70a5a4a82955c52f0a564292954c24f0931) (ReplayFast.packedGroup 6 0xddc2ae8b54a7e7032c08d53f18e020d629f7c6a509790dce647836d06e634b4671833706be1a9c9dd48bfa5b622fa9f6c7bd27bf24ac48b53d9978a35c42ab8d8b1b1e187422787f7048e323c9eac40f09324f0e45a891d27a121ce439884ca76b01349d9c6a725b14eb60bb8194a74718849e85393836e361a9c8c81312294dc6030806304714da6405883ea6cf1a749ea535d8f1a24e29a3c0f302314d0e0219358a67318746c5531d828e1c841ca531786c20662989c7bb0d2e1ef2109c64f04254c060239368a5fb097c9d1438d89160e32975c64d25f90aae13282aaa59709949ef52778ea64f0a47bc3b511ed198e1218662a0bf4e2c93a4c9b8646417a330c7f90cc125a634b931c92cf1a7c98b4965880a4baa4b1c48927b117ae32785ea92c314a493b49598f2e1fc24abd3b32759254e195939092a312349c9494ba76a326a4a2c25b26e1250e1969366927b1ba49ae49398c9e4d0a49bc0392601247e3fe9338824300fc0904913895a4d1a486c03b2625202601f880884df096c13742eb84be0baa287c4a50a1d22e612592ca853b097414e429984ba0a6214dc25d05350a5e12e829684eb096c13a427184b609c213bc25b04ed0e1e1308386870b09841c24577894e15da26bc4a309ad136625184d889b7128c26d4573894e15ca2bdc4a70af515d625385748bdb193c2f645418ca615022f4c64f0bd120f645c883c916f22e445b48a79172229a44ec8b91139220645c8880905322e4414421b923e086a424c91f1091239648f88e491df247c47748ab923e2432413c91f104d20ee48f883a801722ac00548879156221a42fc8ab10bd206e455881a912322ac448480b9226202a47cc91311f1203e49c880e91db24e447648d59272235243cc93910f123f64a588fc912b252c44a49039296240a469c94b11a524ae4ac8956920f256448348e192b22382450c9591141224e4ac889290ef256443b492392c6248a409c963102524164b1890491ff258c47f48e792c6239a44fc963113d225e4b188968ebf24dc3af4811926e2042494c9371279244649b8910915324dc45441af928606ba46cc94311b122164a188849107254c441485192a221423ffc9510ffd23ce4a888f28fcb259c3f2492792d21f92492c9650fc9248e4b087e48ebf25143af4673924e19ca429c9250ce521464918672909b24ac339483f925219ca10dc851043520f6429821a9027213410d41af907a06ba408c83f035d017e408805e901f204c02f400b901e002a405c80b0015201e403800a900b201400547ff8ffe002a9f5c04f0b6e13122e5c6510b95173632885cc8a7f194c29f45438ca6150a2bcc4a70af14fa632686608cbf193432f53d1849e4f2a9e3c2cf278d4ef624493bc82df195c0b7539984ca4e62958c4a925614e8625493a0a74f099c9d3538f89124e3a9cec4af27390a16131828484fb098c13e53378ffa4cda9bcc6e926f14d3e256934ea6a312b49a848bd8e4222f29a0c4ad26814c6e34d931aa65f094c997416984c605a29a4c4ad26914ca62549328a5eb12a497a533f8cae4cfa966c63725990d7e246835e84ff098c13f42fd84ce0bf2180c26706010bfe13382fe898712a426144c1895213022fbc6570bed12fe25484be898b12a426244bd895212f228ec4ad0a39145e25685168a2b12b428a43ef89160fba1f9c48b07e50fd624583f48b0f12bc2c3444d89121132223c489088d111624484448563099415842ad84ca0ab2159c26505650c0e1338302a58302e4960438f84d20e3a1c9c2690725163e257858e8b1312bc2c444e5895613922efc6590bbd177632c85dc8bb719642ed43ed89160fb21f8c48b07e10e5e1348396872309a41c8439584d20e52182c2670609139e25584e689c712ac27144df8956137a270c4ab09c1146625685188a3712b428d458d895e16322ebc6590bad176632c85d88cd3195433445ff8cae17fa2fdc6570bf517e632b85f88bfb195c2fe5233895a48ca9d2c4ab27a14e5e2579396a703099c9c046918d224e929f3c6ab26b50a0e1318282a5ff196497f420784d2081a986c48b26194f9602588c6a5d30994974486b809e21aa9f1c6a30e854d8e097838326c605729f0c195106f24641b0c94b106d0aae1b082aaa7bf1afc15853dd827a05b2427c84f04354f6e01d84b690d3252c4344899929622629ecc2ef08894f5e0418ff4a7ab1cbc25b88c1127d4f4e417893ea7a301c436284e6a79f041c0818028896f128425b53cd8d06007415753cb8c9a1ff433053c9a196474c0e7906ea7174e2c2ce859921d54e2e87c85a524d9324e9c58b890802324a9c5c40f2715162e257858a86c7123407f8362a78f098c35f9359001a0ac29e2c24108aa06840ed53c38ff219442f58563120a241c4b18959122a2404330820b0b954ede3fc861b276e4f06121892103b6212e45c884aa77f093c9d545eb835a1e4c2b185eaa77b1e6c22346658c9a19929ddc6bf0dc14ee648c8949929625229dbc64d0486186c33053b58822104c2018b86a767104420989a8a143148429790a0a6db1ab49b6539f8fce1f22418c4a10076056c41884b68b171c842c54c9b99364e7a9d8c4af0952170a7c2ce691f0a166c7ab458b828e162a9d7c0cb16214eb6510840f13a14eae32687fd0cc24cec24d53a988aa2aca9d3c4ad0dde)) (q (ReplayFast.packedGroup 6 0x45a35ac6210fea4fa2165c1a103571e3c21940cf859606ac067844f0aba362c35a8d8f08fa504467183671a5a03fc855829f25fa06ac2ae8d8b28b3093c3fe8664a5fb1ff42278705924222dc9be92a88d6b06ac2ae8d8b049e1ff4165844f0c3a4eac9f48921116e4aa435a8ce306ce515469646b5889e06ac2ae8d8b0ffa093c30e93e9122e24ac06784771aca1e3c3dd93130f7a1bcc22781ab0aba362c3fe8921116e4aa448a88e70c9a15546ba855b1ae20b2c5448a85178a51542008d2d01f21c0449185430e0a1ad4264875f8ebe19ca0d5cb5503565162472c49b0f7a1bf649588ae8357033c12981ab0cd11ac61258375019a50aa0d5c5531aea03cc2ab8d710496033c2278a89150a180431e86310c76363c6c38d7b0fee1e3428284b3018e126c1ba836f19c611dc6b281ad28b6242c487890511c623b445389550a6614d42a0853f086610c43dd93130d62069e38492fc818f12cc282878d01e622d445788ab11de239449585ed0bd2150429f8535262606ac0d385690dfa1ac426680c726d1517e46a891aa8b3033c5aa8d8b286e0dd4671847d1b1e0dbc69687fd049a0b2c2278a8b150e18749f48921116e4aa41fb937d053e51641af876f0ed60bcc3c85459853e0fcc11790aaa86f113ca08543185c210caa14c9030b994c5e03a9316a82f178c6c353d9849a0214975c665106e06623c8c6d10d2505363cd92ea819f1e44067814ca78b012c25f40cf9866090c3c880cf19c60b2c22787fd0c3e505c9f48367124234b445b80ff215650d49544791819e338c5aa837528621e446c58c33019e338c5aa80c9047e113c2a98d7501e6045c40f882511ce22cc23f849b0f361f5c975c5410a0614146c3862f27b11e465aa80cf19c60dd43c8488f8342211e0ee8795122e4f2a3c8d417186510b642f88c2869f021408d818ba5a619920b7c87b103d033e0b78b55019e05362ae8d8a819f30cc165943108f205bc5aa861f0ffa35940d08241089e2a24542941727d2245448b8921113e1e5445b81dd278a4aa406780c5178a51540a6818b080234b4975834f01ee10cc216880b0f22223c1c1416fa86e362c32a94311866090423c8d650596113c5458a8728b20dbc696848d0da21b2c14087f1108e180431286130f9235ec6c387110d260bcc95d835f04520a7c0b7857d0ee5211e06581a103ba211c4129429178951763178668a8b71e4c28285eca8b350c4a1b8d8b28b230cc23c8d650342090422780cb2856045c3ec881f1042209440987951166075c24a818b1789516607985531ae950dea1884791aca30cc30f9436a8af0bcc37854378ffa30cc0d08241089e50dc9f4545581fe513aa29c49928a350040cc544fa6fa513614f90aaa8974b3c1f9544981f2150aa18d431090d51063d285fea86350c4a20848327f25114696544781ba035c01454458ab615546b88d751866363c6c5862104861fd49f4891511ce1c0407c85410a86140c28284c91b0e36043d281c1288717fc2fe857d0c9551066198d8f2862362c31087f504860b2c2278b550906032c9f49433124234b445b82ef26d650fea1a835ea87b13243ae943b82f61732a1cc1a10c42090ca1bc9170f2a032c0ee5435853e4df2a18c4871b1e50c4241543386de03c4a15543198660b2c2ae8b55019609043fb844f0aa635d4079942b06de34b4a16c2ef06be0a7ca16542f808e0392a16cbc526fa50a4199936aa857126c1998116a853155c2a98d711aea0214a13c0f3022550364828840a7b307042fe484f8f2a213a4afc7bd1097212c4af4373835a1e4c21942cb85964f646c58c8f089e0dcc619847d19c61ff4127837128190dce1b993d91b16323c22782430c3e1ff49d593e90586248445b92a885974f646c5824f1b1e1fd4647844f0c3a4fa49d58921116e4dac16182caa84b06b42f6542380ca0aba9fac2af07e94fb69f693e88413082421953d9991e113c9ec86550aba155c2a993f516aa35c46ba8087049603cc08c881f104a239c459849509360ffc3eb8d5b0a82150c24585050992361c6c087990ee21fc2a10c6bf055d507e0db85fca83b021c08c541b8d8a1392a0cc1a30c2a1e342f65417889e5056121861f275521de38886928667209c45a4331849e1ff424d88af10ee0cc4199853127550dce22782cb06e6323c23e8ce306e25024a09cd8b2823093ca07c7fd281b126ca05c8b5123a1992a04c63d27fd501e3fe849aa807010c96c53f381fe4aea9ead33b27d10dce5e28c3306e6362c30f83731b16323c61982432796113c49088b70ffa4fea99cc0b701d5210e0ee884327d10dce6198c8f089e2f141b993d516aa0ddc041823d267222d441393f2a7ab180412ac2550cd10dcea018bc51ae2157404e8b55191e022416593d520020dcc7ee53d5a7aa2f12a02c0432765500e5e2855916aa323c211840f06ee47129eacb55186608f4227862f1b0e032c0d181dd0f2a22bc99cc40f06ee1252165d3d51b1e0b2c99c5401907622d2165d3d50c020b2c9ffc2530cd14ff6259850523b14f565e28d8f191e113c9ec8d8b0fea09249ea53fb881e4aa29ecc423178a323c20793d9011213a49fa8ff50aba0272165c2cb27b121a6473881e8597323c5e28089186608f46c7844f090e120c207936b116221a4165837706d62d5469693f981fe4fde17792baa7eb) (q (ReplayFast.packedGroup 6 0x33c3fe855515162a1c4788ce3123e30cc4b1846d08a6363c6b281b5271e1e6c9c292e5150a0be407f90ab1512323c5aa80db1db2356c20d820707fe17fc8e1933d282e470276cc2a7071200a25aac25103fa04a4020813b00ca00a2544c0c7019e23c454280ff21561554671855d1b16247c619896308da363c2298d65036a4e14972879b271e1ff414f82070bfe361c302937d26792a160678ce3018e15746c5891f1866258c2368d8f08a635940da938505be1ff42aa8d751a5a1c0407c835710fe520c48e93e892c7031c2ae9412923f187c23593aa91e3031c2ae8d8b019e1ff42ad88f11866037ca41933d27d24eac48a892110f6239c45b89631a5a03fc8559455191e247c6ad82a906921a9c3704963818e09442aa8d75019e03e4a3d94730ebe361c16f8637036e363c22b94631ac923c6063855d1b16033c3fe85551aea187c9f493ab122a11bc22a887b11ce363c6b293f91a5a03e4a3d94731b0e0b7c0e0938491d3070411c41b385de4e120d5c1a1035506c60d881b30051238e06786010c0a4e4a0d5c463035522060ba81989053114c358475f819e4e0c1018d65033a06dc6c3947b28b60d5648388e8834f06d49c2414d8cca20dc0cd40c7829a2d540678a8b150e031c1aa825306ee0dd41b78c8f1a5a50b42ab85531aea03cc3348d711b1e34b467180cf04a62a2c5438a890c0218c431d8d871af61d1425981a71aca06d44b182ef1db20d7c07081f7053e12fc103905e834f14143c687f708ae06b4a2d890b121e241447188ed114e255429a85330a7e4ccc21993130f76132c0d34355818e2d540a680cf15162a1c1bb836f191e34b424683551b1e1b2c36886dd0502157c3e587cf0cb618fca1587f086ab362c0a687fd16aa092c063837519c60ddc647836f1a5a520c9f48921116e362c1aa8d6527ee1c2e08585378dba157a1aac7fd08ae4aa436e855f0216513a109c10b2155031e5aa824b029a0d5412980c719c6154c6ba80cd01e6045c41088e1042619a21e5c7f708da1ac2109c6010c6218f46c38d8f0a0a14da063c355029a094c2ab8553018e03843348d751ae218c431d8d8726a235ec25f93fc818f0d542a98d750aae35c40a6825316aa19a4067825304962a2c5438a89150a1804318863b0c7a361c6bd8d8f0fee084c6968ed91aca115c063849a84271fdc38080f30ca62a2454286010c6218ec6c38d7b0f1a51ec28284b311d223c447688e1120e20a444088b70fca14cc1099387093a0f2c35b870b0de61bdc2b1875e9db7239c2a04ed9836a258c17793f703fa04ec19f804d279d0d560a680cf1b160d5476c8ce31db6432c6c791d30c0a51fa8e9c0cf23a6114c6b291338f361f3a865c61d08da474a76dcb5519c641b406787fd049618040f393e92756246c229846d104a35946c7811725fa12243cd938f270a03bc0798d2d016a42ac6ba80e70cb61fc400883e90e360e4a76cc3551b1605343fe8b5504962a2c89980e101b251c4a418ed91db64fa499e891b104a045c08d92fd01de34b485592b32195520e067861d0c0a363ca3fd3451b0d51c63fe8a8b150e18040f381f127d24cf448d8825022e4bf407780f31a5a35d4246865b04724b3c9be5133a0da0d565aa94710186033c0a68d8b16aa092c1aa8d2d28fe081489993f721563594a418d8f0fa20d24a42c2cf27cd520e30e845723a551fe0618d8b019e1ff430093e927562454482947f1b1e18fc31b8d87068a0d2417786a71aca4e843c981ad0bda14a4a40c52323bd51fe06784571aca0bbc1a24355818605340678a8b150e0d54102947f1b1e1f443e7834927ce1aac3658280a8ff030c1aa8d8b0c3a47aa1aacb5501e2362c067814d0ffa092c30093e9122a239c1aa8d8f0c7e18dc6bd8d87069251ec6ba854f1ae21a9c25993a123b551f63b487f086ab2d5412580f11b1605343fe860127d2246c4128119122a21ec99e93ab08ae35940da8354a8f71414a3cc7010a810d5624480cf15162a1c1a2834905be0bd4a3983551aea0b0432d8c8f04f61b2c34994778f3e1124a3ac71b0fe151ce3808356a197432c0c78bc4a8e30334671546f809a4b52a36c6ed060951ae3d1844aa7274e4c10154398f3218bc3e743c98ffe215413b414da87230cc5aa80cf15162a1c2a98d75029a0ddc1b78c8f1a5a50b46c78629079150b624686550da21b2c14087cf0f961fc431c942b8e221d1a1e4cb55186650e42a98d75029a0dbc696837519c60ddc64780f30ca6032c11f846f079250b46b243c988de06843c7946710821e5444f8813115e10c4219936b07920b7c6ad829f06bd05365aa80f3019e30cc065823f022e207c410882511ce1e54459814d1aca1154a33849b0fae150429291d4829b08fc06780f30196045c41288b328c2363c40f88e7029a1f5c380942b1a5a11ac671946985de4fdc1149384a8cf068422a81dca8c311bc3fb849aa87330cc6c5861f16aa032ca1c8c8f06ee5182a32c82512364f2aa1ccc331b16187c5aa80cb047e033c5458a870ffa4fa448d882525fa34b4246946106ea338ca1c8d8f0da21b7436582810abe1f2c32d810b0fe24aec38882f30d2550e667189170f2a08fc067846f287207746b2819d03460bbc6c394638f4a112aa30c23f0ffa4fa448d882525fa34b49d5811708d611540778ce327ee359297ec0f106de) (ReplayFast.packedGroup 6 0x547e0678274aa3b01640c7808eaa371224245848d07220e3c340801905653bb6244848b1dd95466244848b1eaa534c7744f63860a0d02776ceed29a63d8aa8bc16d08fa1d22a8ac0b50609544e0fd8340aa231224246950f8dde030418254fd8d4a53f2a86c82f02b953f6a7e8e9eaa171ffc42a8274a9fb122c246950b29fa1302a85c48b091a1b749c455098cfe1462a83c4890916534aa82c111063e4c42a81c43126f154062018b08a9ff12242458390a9fb003435f82b2a9f7215442e87ff105e03140ae54f989161234a7bc6c500e20acaa4fc18f293d53d633f8017056553ce35284fd265153c604b94ef802e0392a76c34101d553ae2a292e4a9d317bc9a054e78d5216d495854e58912122ca71c1470e420e5aa70c0450981537e35292b0a9bb24c437d54db8bde1922a6cc489091a531aa6bc40119e15356201840102b64f4e9e9872ea9a71c5c1c854d188aa359aa67c4270dce0bb2a66c6a30e8d40e60fb9038a99707f40e794c9984e115c61a54c7816a0bf2a62c03902b64be413a54c38d7a1392a60c70f026a15daa5fc7ef0f1152f613b872f297724a442d54b98912122c1c8838f0cf252de00892d889ff011427f84c0a91f4b4ca4754b587fe10045c254b380861aac96c54b188d24daaa57c78f124552b623484571abd52ae44b88ac885b10b413954a984ce09941af54758e3e51d2a53c78f0f7930ce01493cf1865529601c826ea947032c11f81dca9431aa497a5479a57642ac17982a30d25360607c94788d6b14bc87544738c0e1e343fa82430d6a11cc6c0549f80620b1c34f83b5293b023c985d30b04e9526e0e087a50bf5526639d87889b0f1fd46c340fb81f603f40145497866612720cfc0c5033e0772a4ac1a10f1e10c2a49c76f07e95246126827aa91f093433245cb82ee1d4c2e5548d90be21324afcbf517a6118c4af489d8cca520c44e8920a9174b442ee5335816a099c99a54898486068c3048842a757090c9d55445880a5112a43c89f0595520e20281750eaa0f62822d48320c60c848225483865a0c9c88b547fa1060c7c89e547783a6075481f5471a702099c2ff80bd03760c0c3448028a57f4afca38832d064241b2a38d1ed063e429aa31c1850bbd51561248198a89f1d4c3bd544582ea50a294bd09312c2499c2979296828305140a08238a87b4a4c853852324e5314e30e861f0c0a314aa16c61d0c3e2dfa955d2ab24e150ae30e861f0c2e313aa14c7f925d709249755417801a005c0755413848e11a43fb84090931501e24481b504714ff60da844a9103021444053fba2324194189918e86e7114c1708372a7db2284457534ba6960d5a0d3c47b034d21e6127940690eb1e4ca12433585c2114c19a887510f221ec45983570fae126a9c7c1b5271d4f7e38b8746a75706843c98609086622940ee41b3836a06ca9c9c107054e42aa0c5c24d031604629c8c57d0bb54e163268177272219928e1d1c303760e3a9c1c05705394d3611783f4a67b02140cc51c3840e470c1c853178dda0c0a989c14f047a076a959c78d0f79226e41d889aa3a70ea480251c38e3e17ea865c041012d417e0be83ec91db23b448d4ed986fa4cca6c7c13b071d362e0c285dc9b0f4fa46c0d3df0f7535ee3fa93ec9aeb4f3c8554d71895e12b42fc4d65803205926add42911d534b60dd823899c7212c0ee48a5909222924afc1a10f1e257c0ee4c8f808e038a619c2f125752f162be92fe96ab042c95d4a8b901621c2544c7a305ea112a543c48928ed2a169b8809492c71b04272491f836e18c410148fd827605aa478c6770d0e1d1a474c6ab04fd238e483891690ef126c2d3c1dd05f3212445a427b81e6045a067c42d096d031e5458a87018e15742ad85551b1635c46ba82f90ffa093c0678ce306ce0dc46968c8f091a03fc85582a1053e356c13d8c3304a2169c06a80db269a36043afd43d0e0b23fc48a86648b4f031c13d8c3304a20be40678ce306ce34b407f90ab06e2323c14f8d5b0aba362c12787fd11c604a45e2937d27d205d498b891884f7031c17c80cf19c60d9c69680ff21560dc4647829f0aba362c12787fd0c3e11ac38293e8819f031c2ae8d8b019e0be412787fd0aaa35d413d825101be520c9f48919122a24841b08905116e169c69680ff27f204a46b28075178a1d7c24784570332363c108945b28fd1d7e3fe92a927f6515464745a7818e15746c580cf0ffa093c13d948327d22454473891911fa037c12885551aea156c6b8870101f21d7ca3d85410a86361c28184c7099206dc31a8d8103fa35ec0a584b30b4e15842ff87e70bad09ee063855d1b16033c12787fd0aaa35d45458a871866187c9f48915113e241413d8d2d091a03fc9fc90ab2576359416f82f303421154a2d84331b0e1e2c3c786571b1e1f2c3f893950d4621da13dc0c70aba362c17c87fd049e30cc30f93e9122e24ac3ca891511ce15546ba855b1ae22a2c543836b0e0203e4a3d8c8f0a82150c6c384c90cae360413d80c3023a037409280d728ce4b446b2848911d109ee61980cf11e211bc22a8d8f1aca1e640e0844906921f2c3e7871704f618cc3a348f1819e156c6b888f10f320d243e7827b04f218cc2608d7b23f612cc84248f18aba362c619861f049e1ff46c794451aca519c3c785290f790be6063855d1b16093c063855d1b16)))) (q (q (ReplayFast.packedGroup 6 0x1fac3e5872d1d663adc6e78eac8e5b0edc04786e70e5a1ec478e8ed3069a3b22769c5a500760edc245848d29aa348a396c08f04ba122c2468d2f1aba2a3c149840310a224ec3964ed1811e1fac2468e011c724ddc3e58e471c760ec473e4e0fa9723d8470782d71c85383e244848b071e0e4433c8687091a007c182812b29723734a83815929ca023c3f58e0f1c323acc9bb87cb1e3a3b447654e7d8f620d346974e0f811e1fac2468e0f26ee1f2c73e8ed31e4e3adc768c34d077a1ec46974e0f85ae383a73ec7eb0f96373c16b8f009b9f169401d8489077a1ec498a8d67127e1154a864dcd9c5237346e78f149c430ce4a6c4dcf8912122c1c8867926ee3cbc2478edc9b9b0b5ca5c481790c20a6a0acc1590d3a1a5c7a741598912122ca7c869929a63e72054c37b01521a8434f951881533d847a2881702b255047a28f61102e056470094e51c42166c0988dcd007a0efc3838dcf04ea02a442e885b105e24a40ad84130e5d373e04782b71c11056672d808f1cfa1dd46e78ed102b20adca824ed18912122c1dc838f2a0e3e0479981fb1da23e720acd4e529fe056401e8489091609d442e882f02ba07147c083970e2e3e4a6e7c03d29ca122424585a5077e373c13a885d10b620bc494872f0e060e5c09593191f01373e1df85a5007a023c12e82b705723b941838dcf126d3b960748ed3038a1c1c9e993029cfb539473e859b0b4a541c7c14e7d807a53942458ee51dda39f41df827510ba20bc7be81c526064df478554fd802e039a7bec48909163e041c74e7d9dda00f4135808f050e122424581591efa09d442e882f1182057425b81c509d23e041cb86810cf239f4a78c03f29e13e06008801f01c93df6244848b076654e2776ceed011d3b96a9d848909163b9438183909dcb122c20d83bf07ee00f4a728489056a09d4a9f885b12521cc43d48f8112ce25a47938f7d1ba307ec24148179e8a00f47b094e5011e37441fb82b91dca395ca838e67102e1664383827510b624a4a7e4ee5811e374415c8f45007a0ecc13a885b1252388ca988ee4a9ff166c7bb4ee5811e00f415c83b304ea21644428ee482b304ac0ac4ee5811e0ae4a7f810f011e1a1c38b8ee51dbe3b041a6830906f154c62d294ff0e0653f639787752a6137467a28f6129fa3742aa0d5071c5954fe1df827510aa23cc09880a90e0e19442bb553baa0e3e4a6e8cdd11cb554e6a698f189ba35394a83803d1f2637447bb80a9877e02a413a55058912122ca698ede9b9f3b4c6e780a8a9fb023c15b82b50916106476240a98e0e167409884a7011e097442a885d10b623cc41789290aee15e4981815b0e5e1cc43a981770f1a18540d1823d0fe61dfc979894d00ae22ac10d87ff015217b298ac59d0e0e4c52a7cc37b2a313d86244848b1b1d0ba614982e910a13d7e13a8eed856e0ae47624ee589121234a8a4ed18a563e6a74fc28705b939f616e86e09c3b16643974e1b8d0e0e426fec1231bfd37e619682729bdf0c8418a8ea69bbf381ca888e1c9bab1c549c64817876a0efc721408f9d3e122c24694fd27120b3c1699537011e022c7a28817007a00cc6ed48178916123435f82b3003200349c482cf102e39b46ea848f1ce937560b281f503f238142968e8c902f122c24686bf0566006402a800d27120ad416994f90d42205c1d6839b2a363b947768ddf1d8613ac0b281f52a0a382a40bc6a1091612349c482b5102e09d2461c1f501d5205e42e88c1091612349c482d31be653e4a9c848b091a1afc1598019001a3b4425b408b811e54dc0458f4482b304c4461408b891612349c482d30d7e0acc00c801700aa003415a94f902b2396c01e86a1076609d442e882f1032205c6ea815b02be04bc09881c51186022c6ef4dd5831e37ca461c489091653941cb87171f05205e35083b31be612cca4e408b9c36022c08780e482b3122c2469389059e3a1a047d5370916123435f82b3002e01540069389056a0b4c16794f91186056434e808f1cfa376c71884eb0066063c2d29527102e12da047c08f1be6063c72d408f8d3a00f41da827510ba2064417808f021e022c6ea85a502b604bc0988ddf29ca37ba047c69d007a0ed413a885d103220bc6f9808f1c3613ac0728e4f038a16940af41599cf237a47658e4b0d3e0ed4018818f04ea217441788190116043c0888e1901ce039418381c5128a05647a0812f29ca3ba2461d5371e8a122c24686bf0566006400b8055001a4e2415a82d3059e53e4a9d8ed10d3a37e40198dfd096e54f4461810f10be3d7c7b083b504e93d8673681111c093d7e07380e5060e07d41398e75091e39b26fec4eb1ebe14ac7b04df99bf214ac6fe553b8d3a122c24686bf0566006400b8055001a4e2415a82d3059e53e4768953b03ee03940878df32a7254f6019953caa771a74a9d8e7d1cda376c702803309d60444a9ec4b7102e0232a9dc69d076a00f413a885d118212dc6f9953989d63d62768c59102d5386e047808b09d63b440888e1aaa6f122c246938905a23c3a439c6e910e64de2a9ac0c50ffd54ce597836f198554c6245937ca9eb1224245848d05fe53d417e552f86de315aa96c1f902cd54ae0bb944f2a534bb40ca54b58bde161a63fd4b518fd549e02c808ea93b00e40c782c7293954963438742aa471c5409e85b327195486006801902d5) (ReplayFast.packedGroup 6 0x349423782911ace03d431c883d1ac624849e5415b811e1224246815b1c8e381c71c84271c0a34920adc7090d4200f4047848b025e056c149885510b6222449483830e5e0f1c3ba841d1e01056e09787090d4200f40ad8e0e833f33b4350803d1c1638047098e6b1c5a04bc13b870902b7215442e885b111220bc4948385121a118c39840a79e8a057c2c88e870152029c0cf828d1c1638040ad8e2c851b067c676844f0d4200f42c8808f09120b8c146885d105e0f3c30081fb090618e43198ef105963afc7318cf71f390b2e047866b078e390c1658f188cd7023c244848b091a354c6128d231ab2355c9df834d27550f3e3f5848910c61f2424181c510ee05720cfce23033e3a3449e419f833e3a34431419f85c6067c778428d8d4200f47af808e833f00f40478f0f078e0ae4097808f02b2023c7188eb8814f3a1c7a286a1007a057c2c880a9014e382c700812f074e056c71683cf25f219aa0adc3a7089e1a8401e808f1c520b2c13b83150a42377a053ce871e8a057c05480a68157373c3bd40a785c61a8401e84a10b22023c12e82310fde228c67680a71c7e38e47318e67062a1b9c384827710aa217442888c10d5e1ae425b8e4f0a4213a472980b70a8a145c9c884de814f228c67682e3089e1a8401e84a10b22023c12e8ef1025e36447608dd31f3a0c5413b885510ba20bc460815d02b612dc0e2823d0a5613a4146805703121ffc05380ab109e067a6c8cf8d05c6113c350803d011e0b2c6f78276859704bc42a885d10b622244178929121a33dc1654ced9b2238fc1df8efc91473a34451893d927a398c1d38ef8927b218c1d38e9291471a8401e866b10ba20bc43183cf10ef04bc7498ef890c739842958e628cd71224245827704ea0c1c15a84810e76106a1e7c5910912122c0ae81c509061cec20e415f82be3d12174c01f01cd0a6634f870904ea0e0c145c88910a905660ac885504ea19b4335838310c60a620acc861111205620afc15f1d0e02a41458e2285cb204c456428b9de20a2c17285a11cb50b961458e5b1f0e16941d382e50d4200f4174827510aa00147c981fb011e097424487c7090a0c1c76a834d127a53fca6d8f6685d3023c15b8e8d1dbd0b9e120887685cb0b8c75c428b85c60a2c71c82e31d520e9c172848d1a52336c1b38ea685cb0b8c754812f074e1a8401e844f011e0c1c13b8ebf10aa217442d8889105e24a40ae852b1d7a0b2c7468ec085971c241c183850e621cbc1e383cf05961eb43bf894911450b8e19d94d885170a2c1748e3f1dfa0efc761808f091a0d34694428d9bfe37f4a78428b85d20b9c6c8844f05160ba46c886a1007a128475683091dbd0a2e09786a1007a1284047825d091212343848cf7126e09d41838ced05160a341448d3705c60b949b44cf78e1204bc42a885d10b62224417892907060e14486815b0e621cbc1e383cf085208f431487f303ba1dfc4a4884485cf3644350803d09423a4417383091c750b9e676808f0912123467b8ccb06fe0b9c1484d9187520e9c73342e985d23644746851f1cc13646057808f091a148477c83a7025e3adc6768d2905231a8401e84a104ba0a24148950a99db1224245848d1b2234cc1708cec85d30ba4350803d09423bbc72983a71ede0c5475642e99cae398c77c86a1007a0e9c174827706123b72174c4a105d13ade350803d09423a461838eac9caf0c5475b8e3f1d222154479852b1cc207ec3e386490bc217bc72b8381826a0e02748c6a1007a122c13b827307360ad47488e429d6f0c54350803d09423a3474983a71d5b09dc174c2e910a93a4e2958ef69d231e1c20d4e8d891207ec741c7c7090524ce35e893287031c3c2bc415f82be3caa174c08f04ba1224245848d1aaa3584694838105d10a4e0478275056e3b220afc15f1c450286047825d091212341498291109a1ffc37180a1060939fe2448e7599aa11546054e6b865638a20afce870152057c7a24e31869a3b52707c08f04ea09dc15b8307062253647534e05869a38ea0afc4891c0a057c71f83a11ac2109c707415f8d4200f42448223045612341dc8d611a52114c22a845704ee336c6168d7d10ba080406f863d105e23045a88d7902be12dc1b7824b0ffa0d3a702cef11c0a38c42908f8c9c633ae4a888f669c1f38e4703d5111ca614847314e058742109c244848b1aa6023c2468d25078e0d3476284890916354c047848d1a4a0a24640841d09661b7c6af4dcf916e253a6e6c38511222132499c54509bd1cb633b86870e8119be244848b1aa611546124159853219bc1c140a9815205643968e0529ca3a0c73c8489091612341c78d8f072204ac00f8e310e061a1c38b83051d2639ac6e68dcf090612040fd89331d1a1ebc7484dcf9d0639e471887eb09121ea4499847f03f61f22499c3071d221b9c6e789330df5373e2cd88f90af2178429093411cfd37362448687091a0c147358e931d0639e4718859b011e39d41de8dcd069a39b26e6c489091a34a469285c508ae1154697863f183d1cb6244848b2a0e0e44a5c86790e5a38b49bb8f331dbe123c16b8f188e5b1224245838f072219e4343848d003e0c14381812b1b9a541c7b08159011e383c768872d26ee38647038e09069a3b4a396cf612a0e37342458489072219e4343848d071e007c1828e0f1da21c0c095815929ca)) (q (ReplayFast.packedGroup 6 0x19163e38644905b1c5c1ca480f8f52191a3f2c6ab05091ef632c865705d91d6607c94728e1b03e4380934a8dff082c33245c9849e1ff43c6860708d252c42c4c6fd0f750f3e32c8657079d135609d937a89731c549cb43cf827a1622176c4af11790a6e1df8274851f22c44a4877e83971e940e0844a838f1fdc3c688e4818b1c343c7838480bf01c4a0d405b8c9a1864392866127721dea022c04500a23f6c02f893f0e0e20b42c8802b04b61a7c0628d53077e33b4147837b0396016c189893710aa217442d800511e620bc494857926061cc439781c703a21fcc3c687bd12ba2554455889f2a0617b20e5c3bf0e0e1644022800f2636215447985790bc2146c294902a80b700ac062893f0d3e20b42c88d5319da0efc12d8707094e0a6c49b894510aa217442d88f3105e24a42bc857726061cc4397864f02ee072c0e381d10fe61e343a987bd12b6257448188ab0b9a17b4052880b00b6086a14dc28f0056031449f869f105a16446a98ced00be011400783071fde0c0c21a9016851f031449f882d1aa601141478295865a40ca147c02b0d3e16441df825b0e0e011449b894510aa217442d888911e620bc494857726061cc439781cb0fe640241c1840525e505e602e829a82671afc33540c5809e0114062405f808a013c02f80c582623f1202fc82d127e04cc34386e30e0e12e42c8804500a2013c0158011001a129c02f8fb31f86096c34f80a502f221540628e0107760ed41ca83931f7e3ef4212843507b63edc7da831305da09cc4398871051e202a0bcc67f0dc6129c47988510ffe15dc2e484d51ab1031698d8fc680bf218c49f882d00be0eac13086e30e0e164401584a70d3e33b4062931b1b220f3c42a885b03962224479885112520e141c185790aee1cc4397879302f6101432787ad03321d64a438832818b24fc34f882d00be0eac13087070b2200ac0bc8937128a215442e885b111223cc4178929070615dc98187310e5e10140e587f325e5017e14a88630d3e0efc028804500be031433f86e30e0e12e42c886a50056129c47d8941109a15dc39787750dfe1354a7d8275056a1b8237fc4b9001a19fc2e484e5008a409a14ac86300a2011402f80c510be24dc0bcc31f008a400a062c25b1fbd017e022805100be096c7ed405f8d2e1b8c38384a700be0314428405f80be00ac34b884f0d0e0114028801110aa03dc7e68fd110ca3f5207bc32d126d031601581330cfe1c1c25c8591008a014400684a711e615dc2e484e5018a03dc3ff40c5814a3f641df80c51b2103de26a85292049017e0158697109e1b8c3838591094e097c18d80f700be214207bc31b0146097c01586970d0e1b8c38384b90b2201140288011001a215449b80f71fa1017e051825f000a0bb402f82ea82671a1c3718707097216440228051009e00ac008800d0dde203c0998fb31fbe3f3409886970636097c05180f790a637ba02fc4a711e61ffc2bc857702f203dc14a84d52666228402f4133901e0dec00680110056013c02880450d4a164425c8dfd0dde1b8c38384a704b61a7c3f2886f026204cc42a885b1bae3f1c7db800510a224a4196896712860bb4398872f0dfe1e3c3f98751124a2284218480f808a013c43187e5026a04c47dd47e58b221a7c00680110056013c02880450d4a12e46fe87070dde21bc42d89290e5e1cc43f9825b0dc6129c42a885111e619fc2bc85770c9e17243c684e511f23fbc3acc75904b6028c4a187ff0dfe05e407b829509aa203c3f248f99fe240a405184d50ffd21be98d827706263fc2429c67f0dc6129c438886f11f2202c42985770b9213546ff4dfd9bfa380670083a907563eca700cfbb077e3f426fec6ef0d0e19fc38384a7072a0e4c21284891bfa3ecc7ef8fcd02620edc12f80a30cde3f4c43883db11f2202c7e5857700ba17246ffc4e51fad37f637786eb0cfe0efc34f83b51bb23f1c7db8fbd065a19bc002885504e60ad46ef4def85da10941ca4ddfa6be1b826e9c6bd09c533b61948cec9b234bec98d4d5989ca3f02416c82d1aa5355e1dd832904ed354e022804f1f8933de3cc85f699db0ee40e792fb04ed20b6022802b001e24fc4168863808a01447ed482d8d3e0efc2ce87070262218c416903719da215442e885b11e620bc494857926064c9c3984ced84b624dc18f9002905b0efc12d859d0e0e04c40e89303105620b4479885b0af224dc2f085e3062640b47f88c258dde146a431c69f077e1674431493f808a40d249ec28b0709230632081b70c95228e320864b10ef06dc2ff4865886a0e52431c70702624c6c42a885d10b623cc41789290af24c0c39889690bc207143d486492061213e1de9315039e24fc41793028cdf1b9c18d82ec8cd70f6c158415d82ba09ca1e7d36f26350f363b89462859719dc33a854509c6005c28c4291807a09da146c13507420e141458276839b19b413b41c985360de44428864833f007c075415f856a10620aed2dd10ad056e24481f91d0503d62f7939c814f3a1c054815f1e8a029c07a8ef102b60e841d38e4682b73cac778808f0916056c1e38f0f0f0e10720adc489044608ac245815a81eb1644676819f01ea3bc20adc66f1aa6080431f84571ab903d6350803d0b22023c244848d02b6399c7998dd3025e383c42e882f02ba07140e981cd039219bc7cd83cd08aa) (q (ReplayFast.packedGroup 6 0xd342175465a8ca044a58fd52f163e0dc41b58b2c963f54bc58e8367163d54be1bb83752a5d4f060c283f49fc34f049f44b29849209145944e019c023f823dcc7b90fb61deaaabc7f50c324fa2aaac8250225554e10e85fa9ab7356c2a1531f82ee173498f8198aaa318842379300aa9f12ccaa6c50524c9552e0a585c4aa9305fc2c645cd82ee1732aa3c22707e955160ba83d6a16f119498a489d8ff222722e6c4c90ea6173244ec24911393b2676490b6aa87119c98a5541a5c6061aa9fc755080a1dfa68ac61d1a2954ee3fe92eaa4471d540ba92f0a0fb488c841907b0a4241f2816c5211f524d248074fb1aa7640b42918fb0aa77148481544db8d72136aa9cc3c5083905760ae8178aa631fe4976c19925da1deaa8fc89b290554760c283f2aa3300147b55511807a09d240bc81710a9543600c8096a9bb11ec3e7492da9ba2162000c92d126a001442f800104e54b4e126866525a6044a0bcc6b902f152ee0a194ba90af220c42b8272aa17241c45755018346338c959500ba0663f2693984eb250924f6384893c9c0309ac7008fc9074e402a105c9051f85066e01c8272832f066c1058196a76f055c9db54d58422076aa2dc1b90e952d6e5ad9501080a10345a64b5b96b6031c1fd8b10a8a701b41585113a9aa444a8a8c24728a542de8a890b7075644b28aac0b328b5452e98e83f4a09f452c827852322a9541609192be85ab0b549a155038ac61c12a7fc1c1089953ee03882aea80b01b4a025461a8c23f6aa7cd15b061e4442a6dd2f327fe03a2977c75525de2202889d113061a413aa6ac327061e41027f0ce011fc14e963fd82472749533e1238805851e12620a9d2a50a4249d203bc7270fe603cc32982450ef625344a3883b11de086ca578923032a06642a0812d015a1e340a7815300ee06be0d78804a97710dc1ca54b984921d540ba87f90cca24641b0889912920f5c0ca83ab0ef552ae3f987270ef552760078017013552569748238a90f019403183f4a8f71fe4a39c2490cc9519e30087c8a8c7362c68b5461857e441aa2fc8ef1299516e0f280e2a5f3011c97c543382ea4baaa0dc00d27a550161f082b0a7c30fd420c53d38166079407553c39fb64524275914ea757104c68353a5a90652ac24c53a188062e729ced45f0cc94e5e21d8302a5531fe49545385848e4bf29a5c1f9013d4cee12792a8a64f090c9545323a7c2199298cc4c90b994c5612792fca61708bc0945301a7a24cec7db52fd8ffa502c7db52fb965e102c59f52f983ea059400f80e2a5e707ec07452cd8282163a954c86f0cc949463aa877e89f713ec0338dd2a48b140404e5147a7721992878c0ff06b9335666a8cfb88d2114467d5089818e10245d4504ba11214848425049a096451c2949048a09714bc290904aa11b148c84650d5816a039a81bc21d045204a266acce508ae3352814c123007e039a813c709025e0e12812d025064a0c8c8275025a08e0c9c8a14ff1809a4d627efc0ff1fb309440944e67825e399a707c26526010a36387828c8527383c1494d91806e3642619d4a918650536124814c866b0d9c19a4fd784924e121a7c245069d0e36346838c9fa70ef498a429987520a6202dc7f300b53f461d9949c910309144404f9d849650ca1b2cf9d06c93b0e0a18ec29bf300dc6fc4fcd89124c8a07bc25b01ed3f2e18c94ce9f8f03e4a3d4fc3835a516a7e0c24b25f9198632686609ed70c6c7b54edf83023b7a7dec463292906ce23c81b29f770904a30491f84a6247a49bc25b126d3ede3fe92a89df3010c77c4fb58cae4b327d9c0f304964dac19981129f3b0db41b489fe9f370d9c1b589fe86cb25d41b289789f0706d42264f7d8d5a4dda7b5c0a30dce0baa7afc5ef0a35362e3b88d8a9e8b1aec3f84f338d4a13fa797c6a525e90f5e3aa83d69e4f1a9c16e4f1985de072a785c0b501624aea781d3e911da150a77ec01f002204940f880e49df30b649ac4ef7836e17ea777c06f09c13bb6113821f03fd3b9616d809c9dc701ac11c4edf854a0fca769ced321ae0e8485c4ed387720e8c8984ed184a203f411c4ec99d920ea41d390f09d9343541df92089d8b0b64a024ec3845a08ac760d47507293afe1238194938727044e1869296030904125824716013af6127824717e53ade75b852b0a42494275bd2450a4a4902756c45108aa30c2754c6ef018218dc28d4e93816a0c0a696c6571a593a4612094669d07100c2008bf29cd71fe4a274e678e120e0a382c7f904921c142e54e63a6a23daa730c7150b1d395e38b87429ca700e497d82749c9f048c2af4e47866e4aea721c00f25a938fe16a809a9c7700bca8e4e398caa196c2af4c8f83ea323a716c03f016a4caa714d4bb04e9384e0fb86429c17218440a4e07807a547a702c0b5060137fe6ff839b075a3b9a6ffcf0307423b8a6fec3db072137be1c9844c9ab310240ca9401093112e62d584b89aa70d340e44ced803e05924b3c1f912bb04ec0b249438d5a4e82322c1f90caa195c2dc8644879f16b41e7493f849e1ff49e1849c924b1f1c3a448f98cb2196c75193a51eb923962f18380917b04ec1ca48ab85aa500a148c6a10521136602e86b909b121ce094855e90e309243fc93e910df4ee43bf480f838a203a432c33d0fc9218e0fd87ca90a74c2ca93484f8cae196c06086ef0a39) (ReplayFast.packedGroup 6 0x47848f7911f238a432402c949ea32346649d0511ba3220c5488d511da23a0c548c95199a55a46641889122a9af463c18d91d4a55f0c5c9579198a743463c8ea8315223123b64768d809b3f535c9d08ba89873068c0d08d9e96eb2dd461c56498ff639d424e5647848e104cb22c75310092dd62098b749d07004c01080ea9b3b093c1238bde938f091c4e34bcb9d0636742098bcaa7574eac5cf5643825e0a62b20c0810331502ea059336ac7f051c2e1563d85de11e41a0563b81860cfa61ccc3908022df2b1cc24704822df2b1bc4af002a12a4013963582ca16fab19d3910c8d36767418d9cabf306ecafc41c98d720722b16c36f1a4d16062c0864aa68b11f49a243d3915a227cb1683d29cd71fe48a38e6aac6313ac848562f87ae58b61088430ab8718cc3e45269849a570a849c7250c32361a4b0d093252e2584298852d24d158ae31893feac534df483e55c38196570a0edc84911de076a6e7cdcf295539d673a88b0ac4f504c45889490e4e1df290dc26704c60cfa03bc40d0ea605dc03b429d80ba0a7290cd219243e148490d4bb397662c3a695c36f1a55589601f80e483bf053c0ef544f8e4e1fcc125840b2962373ca27562383f64ffaaadc24d2ab558861278664ac3f06d423b8448aaab1fe433294291236085caaa561d92561edab0dcfc72c3323b49f4486f8ff221bab0bcf81101958560f78256ac27051c2c656118c5e1f22b07d60f0812102c588560f818e104c583560d8eaa2c6ab05c7550806201226dc05d09b5582601f809696af09349544b1b8ff64cea58bcb1b08d211bc58b4b1b9636119c5ab5607a9de138ab02c36f14b14b4e3fc808527b2085c969528789d64a1ab01c2412c052ece1b78bb2ac07119c4025601827a16f2affc0130042039223ac7b508e93fbe82e81111fde0d347f4505da0aa0d3482e55739a820dbc5b354ef801a53baa2dc4132ae52dd62018b74839301740e4539d837a516a278d39d09e157f601e803921d557ee3fd8498abf357e42ff48058ff62012afcc5fd0b06192aafbc0592beb00c498854cf8ff6533aaf9c521203d57c6918923b2bdf148491355eda4e240c4941c4eb250557ae2418340abd3462c1a691ac9d934f0c7648e0109d649d41d49200abcf094406f8128abcb170c321530b843e4c2aaf1c0fd030201caaf0c7fb048e54aa6cac17702ea365276fcedf0719522eacd948aa56f4adc0638413136530fe228846708d230fa5bdc2470482093c5bd55df8a52454aaeec41308162ee2aedc26704c60d0a0efc4672b6e0be40ef41d78482119cadb82f903ad169e12084670b4e56daaecc44d0905575e4f2846714e923ae38b93728dff13242a188eb11ce240c48a86ff2631575605980b10471574e006800f021901ae03584e2ab2702ccac955d1817a08e28d3c321234d573e0f080eaaaef09242069576ab8f104cae355cd8c760952ae5c465018d572631e8254ab8f187c980428f88260a3aae2c17107e955de39387f92aed570e30f8842ab830c3c887509da13a427aa3fd04528fd568631a95a0a77310149dc486faab61d4c43755bf8c021712adeca37146a1a4aaddc4c90cca23b4a2455b98036138aadbc24108ce1262a6ac26504c60b7295ec2c51fd1337e12387fb2962188c23480ab115e1f6c49592bc847b053c233823c851f1d4c12387fb08de0a3c9b5423d847a535424c4a2786de289a66cccd90a0a337aadacccb06de2cdaa6ac8b1116a0d8442494d4aa5305d43aa952883b7076c0eb85271b0139d64a4877c981f39d42338451181d56ce3a19128ab630fc41f78181055d56be22b8ce6ab57554460640ab8826504c39380aaa7730924aad93b92b5556b6ab08b04ab571fe4928484b8c4e212aad4c26504d20fbaad3d3b90ef95356a6a8194aaef55dc9f4531f848a4c7aad2c7f30e4a1dea846d253211a491aad1c015004603aa877d0eb21de13ac7e255a18b023bda3bfc77f0b9928fe91d92270a5e41fa517c4af095628fc1e68a2eab3f24644a49590ab3b176c2eb818309c5566e25784ab0bad535e20994d6ab3306141fa92ff2b2f09a425787210d2556565258a4f0d25291e5228a470d25564e0f380eaab23100c928558f807e026aac6c3bd22b9562e1d59130ab1301bc1fa470582ee1c14a27859d26451dfe3a988ff128e1dfa878cd8b18c91f56133826521e11e0638a87468d6b43f435a903e8efb1e043ea877cab0f1f1c3a2457f8afe4bfaac2cb3f06de333aac1ccc906de2ccaaafd55f167956060659090a7ab093c3fe861d27aa101ca5855798fea55e2abfc36b198555f622b878f0e4a1eeaabdc10d047155e630e865ea64f1fe499355779232245c4a4892b0ef61f6c95e557588162eb2a44c0d1291155ce20480c6aae314c484855498bba55242eb4dbd9b7a36c43948d72aadf3f0cab3c3551f8d53e6ab394f88ebb03e40bd875c90971eec42581daaadb1cac063556b88da104c9b547b9929224ac3dc47bf8c461cac3df4d5b88264e123dcc7270f712e0e1b8836717051d76264875d1ab555a61b8836718e9559e1848321235955963fa92eaaac7104c2058b9aa58711bc60c5113a586444aa0fc637283d4c7e042931eaac30dbc5cc555f86de3332aaec8ef0a4a3602a94d5290ef5556e3fc8664aab3032c60843d3912e0f4aa97c01f003204321e9c89f07a6))))) (q (q (q (ReplayFast.packedGroup 6 0x13ea171cec51cf10a362948f4e82b31234244950f1e763d3cb2a8f4f091a1224a878f3b094a0a5c1838ecb011e030c171833901523c7473c80a71dd20adc34d83a104e2215442f8889051a14947a581f71c5a37a401893dd1e821c3c0ac428d852e0ce473c82e31e3a030c0548ee907420c1c7a7869b014e1234244950f1e7614947a581f71c5a37a401893dd1e820a3422a8c1e852f3d3c244829727025364b2a8f3a852f3d3c765848909161234759964f061e331c66282971986363c1be8ee8852f0a5c78e848b091a33142448cc71c963344774837d198533463f5848909161234a7195071e823d54240847f0b3a1f2431f8cca852f12342448cc70fd6113c22b842719a23ba4a8387ca82b304d405096bc800f056442a800710c20a5ab61c5450a3159562948e18ac9f023c1a68eb2ac5f010c16c809aa53b43f4939859b25392c3e123824b161d40ee2218ec28ebb1c043ae41d583aa40ec0e99064a6d70144b61425f84be028c3ff50df84ba437a727c6550cb6393a714c69f1c5259523dcc7f708164dac45887b9115d361e3838578902f012c07242eb857e593a0d4c81704e506960d281a915160baa1fec3fd06fa1d543c78d87128e52aa6c3c897113e58ba483c6210486361a306c60d0bd524063b285d68e7b241c48047358e7a1cd434956c584a2037c10148438486210a0dfc6bd09bd06ee0df81baabf700fcb624ce399c61eea37ec7bb0dfa57eab6bc6fd09355b563ce86930a2217f29b7d4a5007204bc9b755a592b62524ad24ef78e261c5477b444983821e9422441df8812077ab69c6a30e815b4635484bcad9f5a7438a87110462176a0ddc1bb005133b60078ceca5df10049775441845217fa978c7990bfd22fe0e094408f3b1e743d0869289871a7c2ca87b30776595210cc0890431105602784c28433105410c47e38d3a22fa390c721261908663f1820f04321f6497856cd8d761da434956cb809602dc07256c980924b62374c6530c9e02bc374850e9c7f010c71f40f58b5a03d245fc599096e22fcb63c64f0ca21c1c2b956c5816e00a2b61c6ad09815b063278651026215d2b5fc05909ad5af63878382ad77151427986c4a62300c407580e5060e043c98852df80a24b7a34bc7b10d2e1bea1acc0f906b15ae624587670fe15a661ba9698984b030461256b78aaa03fc85586c580e21b12b5ac6cd0d8e1a4a174c01105d14ad6009802101cd434e95a82b2a16b42d41df83a921a555660669558ad672c840428b84ad632ee40418b4e8d8b1b142715365a6ca09dab52c089010e2c1a98bc76d0bb944ae21e9316a16b42d41d5912aaadb42acb52835e9b7b19fc33b86e0914b51d41c841ab834206ac45294a29b5f36f4ab68d6b0e4e36baa5ec69f29795abe5fe808316f15ab6b568ae515fe1ca454856adaada2b8c3938a7aa92b525485556ab802e040c15890aaaadb1c94ab656a7a5ca5a9c28c56a9867603a238cc71d0e321fc22efc7690fe21c742ef56a782064aeab52c10306055a8e19b969ead43374c35e806b00e242aab4fc2d702d15a7638987110fe15a6e16893baad33092c236849aa83b0ddc125941cad2f0fe41be8fb727da10ba9f8c24b06ea114c24d4f1181f24fc2787cf111e1e08e2b4ac70105124e1ab49c7630ec21a4ab48c49d042e22c41b0933ca803103ca00545584965152b47c7712295525e125808306ee5156a4b8118a803020c1bb945528024cda99ec2452679144e289854aad1b174403784e4ad171d942ee56898cfe1a1c2c6801909c55a1e36087f09b4352b46d05287a4ea4a1c81a56858d5a130aa91cfb50f32548c3e4568380be42aa9e7d4a900524f3c03290aaad03004c00d80989cc3171c73085beacdf092c24d4da188a236821acc7011b0259bc1ac5657acae476aadcc6852b710cce125811306661262b3fca35146e00a2b3ec067013112fe02784beacf711a43fb8589282559e63758514acef1b243678280a29706146c592ff29f6452a8e3d1bd238e14ac8e45675847619a2a05c24f281559ce36686c7050159c63ac8d812cdf23bc43f566d8d961b44140470d8e1a21e2b35c6a10b3604c4a625669858a37e20eac1d103aa431ab33c5a5019d3f4e34b8fd2a4ef180c93b53dd83ee4f72aa2c4052a89512638094489bf31a6c6fc55a18f3a5682a0fc799283d54763b8951ca9f71b14a7d538f88f64e3a6e6c2611b99377e32d8ddeaccb461c15c9148a58b004400c809aa0834b14197831906564102962d2c5208e0c5482c52c5865a4b128d6c0130036026a888d1112359598e2088bf2acc303fc094565f927e34129b4cb81082631aa962c31b065e443a888d2c522220c6c82651ada35a429c189915aa34b422c8a083132349437e02e93688523099c1318340819f0a44350803d019d437686e90e30b32437ab2ec2c71fc548de34f91f2a44b48942d2859b246d4896916859d2449596e3848730acb3465418a91ecacaf47bc2d290c8a7bb011c2d693dc833f00440cf56558e0e1cc2b29cfcf062a3fb2b28cfff22de593e15d911eac9b47848ed84eb1ffd592e30f88478486211ab09d01122760aec8bd52c5862a4b12a4fd0b9031e44ea987c031261e09d29d0d273254a166494e5367807616949b347218e42584a956c69924f546fe8de91bf09d63fd28ccd1df23c613ac80151939ffe) (ReplayFast.packedGroup 6 0x1fac3f7848d0ac2176c0d58f870b6e3e343e587b10656359c6be8d8319ca11542b1815b186a3624a87887683571a7c22786010f66130c3e68d5d1a5e25046b3828910be114c138415b84d602a40ac85b729be0d1a054cf8d0912122c0548f9302b6534c778415b81523e4c1188235044608ac12e8eb90d6e056c74386ab009221947958475073206aa23ac8651e56109c0478489091a38c4692415b8d6e030c12e8eb90d3212c4135803d062a029c385827710b622a40ad81c503ea07dc7958f87084e11d20adc25d0d6e030c258826b014e011c0548f930a4214ac7b38f87016e056ca76470b8d6e02a47c983a11e563a342958f868d6f14bc711453f9f960e840028855263514de1a6951884bb1224246825c88630c1c24042a38912120a054c0a90b323ddc2d28e5b027a167c7c385910a5e40e471140a9891212340548eb904bb543c2908f6683574b6416b8f0e81531a6404782310fde02a40d585db0a5e14842958e231ece3e1c02380b703ee039408781231be63b5402b82bf2a7a13a427589331eb102a62978e5b0dce1a6425884a1011e388c05380a900923bc4384812f0756148429582a31ece3ddc12e882b127624347e981c51e560cf499c425d84ba222447988512d7a0e141c094c10d721adc21594250e7a50ea151c3ab025e1c2402486e70d321284047825d0a4214ac7b38f87016e17bc28b85451eb21ae44288dcd1056109c4868f2b038a0cf407541ab827a14bc290852b1c463d9c7c385ef0b5a53a4343858c834b1a0433c86e080f301e424689d1139a06945d4837506e22c445ca855d06c64fcc151829f17e63af45e687fd03561e6c17d86dd0aaa1b445f08be70d260d543af8bea86ab1964a3e41ab834a2ea41ba8b1106c60dc45ca93f305be15740d541a5818e06945ca842306ee101c588855d06c64fcc2ad855517e61afc17996a70dc2550c3528b7d01be41f20d2c079091a27444e6966d0da21b741aa8bf30caa0c3c0d284310442040c29b876b2d3a1c649cf87cb0c7210749a58be9097a13d229bc5532cda1b2c3c882f30de2517428b443180f21b741aa8bf30aa65a845f389cd13a219540d2966d061e2f84368848d21564fdca3c829f05a22f4ca3a8769179a031c5f5837d099247da1aac65d06aa03fc32e870a834b50fc1798f1d26f901e60d28b1106ee2e541ba8ba900f20d540d28b1100f2042c1bb853717290d5685592bb27ee0b7c0d5cbd31e0a031a0d2cbf500f22fcc30e81ab1d7a1fd49f481a52602245448b86f9113e24ac5d480ff25760b7c9fc8bd30f1e10bc3dd839f018d06ae236845717524fe45e941a580f22fcc75e8bf501fe42ac95d93011af61e3c5e982ef17520dc4a1a8b9480ff155497240798aba2c4403c8375175101e6390853f17a60c1c2ae8b1117ea0d2c2a9855706ee1bcc5f38be1172a06ac1af829f059e0d0c0618bcd08ae092c3c789cb139e031c765937d06fa22b47d9889f00fe01e421781a5086106ae5fa845705be0d545fa8b7d1d6606aa390c55d16222fd41ba87f704960ddc5d48b950e423cdc5be8eb308de4ebca80895f1e322fba79bcb1106ea0d545d4472197ea0d542278b1104962fd43fb8b7d275e3acc4af950105de4fdc5f7835f018e08a43d2932d050e0a7c963844d0e9a2f34765837b0e413c165f98287053e3c145e64f1d891a59b43f886cb0da21dac3494f0586fa114475e87fd258e5a5c24c87db0e4322c444c83d48a7f1c8429f8b948e430ddc9fc8b108a7f0bbc29f963d06822fd4227847716fa58e49fc835f16220a1c14f8bcd1d964df445888b51132212475994a30422068c1ec8bef0e9a4cb229fc2ef059e0d7a1aac55727fe4cbc2a9855d17c218043188be917ce2c445f780f30a0a092c3c6872117d6158c26485e906aa14fa390cbef0f1a3c1445687209e0b141447389051f8e14fc7e185e9176a131c5e9856127ee3ba611785d88e43031c76594b125fe0fdc3904ecb818e4df4a584eb397ea18a45be4e0b8b6a355e35484c4841b1a7c6ab411b80b20afc35c808d1c164e0a08ac115041a046a73cc1751079392e3fb81a30c2a0b9a471c6050a0a4fa447185ec9c330da407881168ceb0eac892445d8cea1a043a443fd88ba0ff26f4c2fd01725742698c2b905763fd2691d65d22d133462f88586998f489486e4cc38cfe1a1c1ca95b098e704d4b5e4c71aa8208e227dc26b216a480c1d390ec89eb489c91a859b21c112966c594fb2a390c3e24687f085c71d9c1f842978d4a1af427a86e0851b06c40fe4159811e1224245848d1d960a5c0ac8eb32c9e0a3470c80a91dd20b8c6f482bf061e0cf478e84271a6231cc1e382d71e090c3e765808f05c637a415f828d1c323d3c0ac8eb30dce593c14b8307091239e405383410d3600040fa84830f521bea171c2e31d960564b278489091a0c3c27d82db094a31ca27dce7902b20a340548ee91d96593c047848b091a3c141e3839b1a4512960ac828d01523ba4765964f09161234638837d18dd0c3e171828d01523ba470c8ecb02b2593c75982970912123419e82d91e3a109c63942e39d96023c15b82e2851b056414b8ecb011e030c1a1828d057e3b146f4428d82b23acc7a78ecb2c9e3dac4368883052e0c1c1468de902220de2146c1591d663d3c765964f1ed621b496e808f02f23cdc1468f3b0a8a)) (q (ReplayFast.packedGroup 6 0x12ac257817502ee2a7c1e68aea99ef1a3433d84a9095e1d0c2de49ef93be0f344f7492f895a12bc67b4627925e189c3108ae0925f27b430c89f49107220c497433f85de0cfa7f0c6311eed3f4e15a939a940b12ac2568f5492ff28141bb836b12fd28164bb836f14093f2e25484af1f253ece3b2959a9f274a6c938859925453e3625484af253649c42cd90fa9f0f0b649f34f7d8c2e182c5784f77836e35c2513c6230c162bd24beca2712fa0d9c4bf4a2786ea289a7b7c4a9095a2582471cf4f036e2b740da8aa7045206749ff8ae10ffa093c3c98f6711c62b327b3c4ab095a152a7acd49102de1d627aac10b0a953d3e7a78a7a95b32a5c1e68ad89e9f3d3c57284691eaa4ffc5704f559e9e2b946b88add095212b43038eb724bd3d3e33d868d1e9e1d1c3e84f4f9ae22b743468027002a3d3c54b8393271e2a9c1be89bf02d60fec100825315c211447db93ed26653d3e34680271e9e44cc1ca4f4f895612bc1e68ad9004e00544df816b0402087c7a782e3082e285a7a7c17704a2094c4c7940115c13d2e824904e9e830ddc5994f3b86ee2c520d5c46f035530fe0d58c3f29a13cde8a6922d076643b2795d6330c953c7638c858c9e330dbc63a4f0588164c52781c2430c123f82778c457294d3b2e23c8eca9dab52741824ecb88ee10eca2186469d7b029c0ac852f0a463dba6bdc621048635ea75cc6ed087a0c12759d1530a464132277c4b309dd3a361b8957e942b285430b8a1a89f742d427d4e8781f21c047814e7f86de31f2501c97506de280a73ed5d52af5396e590836f18dd38c6350842c9c471dc4acc4e21965e0ddc62c4e078e2a1d226f9d0ff21720ea486b4dcd876a0eb492e4d9198d22fdcaa88c6c9b13084c6c44d8f8cee54920a3c86d028e4bfa6c4d2e506bd361e24183488e731c542c647338e661ce4349442d807a10b425b4d838d0e0e526aec21325c934be241834485ab0cdc16a4d25a14616648544c9b8ece0fd25fac5ef0c8d2f361b5837716912df6afc8646962316e49a54a8fa2f60d348cf43858e120e124e7c349016a0d024e5c3391c09257e3508e0692a7113c84f8c9b255d2436227890d063a4092486c95322460ca483848a99152243458e8089160924360438085170122a662f8b3301062e7a436c771278120ae8dc83a7219913ee27d914c8f9b0bd43d1844c8f670bcc1af47b1aab22cca3c8c86d11060de22f9c6eb0be6146a3afc5450d891cf636696928e4330945aa8516817702ec2a385168e170d3463b46b78be659e2261c2b1271201a495d44bb80820194169809a806b14bc9008531006a13f486b84bf0b6e484a23ac5b7097d0b2e165854509820034007950909c500d601a800f118d00d621385310986484425d847500b200d42c1c4fd26d500d621385910a62484c89885b5006a485a23ad20508ea14c429484270e1612ec35b85828e1719dc33f870b09e6130400684e30a8a482a385d2070b6a48222c1c6770cfe13cc9b584c1225e003429fc54509c512ee23a86770a7d11d625d842708ea16a490844bb8a6212ec909453f89fe402225dc4fd084e16442da936b09761304022853f0a52160c35b920f2d86482235bc4270b2214a401a805722f2482cb5d92048b0744bcb61912c8a7f016429f921689771aa490b84270a6212ec90884c38b52484a25dc4a9084e12ec33e84c30052015435685910a7f44c401ac131094e00d412d83bf01ee3644a9a88548987109c35486ad0b2214a429884c3241604ac28d85e12262485c07b885511e6361c90844c38b52160c28d920c88eb14c4909442789fa4fba1bfc5ef0b190d1e1d483bb077e4342149c293074e0ee48ff4293a1ce0e8486c425d8342118c0ee420d8c2a5402101c51f0a4a49ca054d3750e8502860508e2301524f940ac40a181423b520e9c5b52b0d02867c680a11d0e023c244848d056e37e442a800502b6097475c40a19f1a028479580a902b2023c7be92df05060cdc71182b51d723b541a68f6b10da4b740bc8f5909e64daa0adc34d1ed502860548159044608ac227815b0142074c10094e703f9074e0e9844f0fd61f3c10180a1089e02a40ac8489091a539c7118f8d065e39fc106834704bb543c2948f66841b02a40ac80a10b6a250a101c0a102b6396c1d195071de1074e050815b1cb6113c05481590912088c11581d329ce388c0fe81cf0355074e0ad8e5b089e1224111822b1f0e08040e981ab987e5322050c15b1cb6113c244848b091a3e4c1de82031d0e00e434f820d03560a4c42a885b10be24a47c687b11fa6359c5478d5d1a5e3ddca728ef1025e1c2421380a0841b113c3f587ca84073e4c22787eb0f96056c72d83bd011e12340d58e211f1a3ae473e8ed48357056c72d844f0912088c11594cb1c45056e054815902b63a1c35693eb0912122c6c78ef103563e4c1d2815b1d0e113c3f5822304563e1c3e687b31ace109c22a8eb9186a388410141ab815221ac0ac415b8152056443584890916363c77883a10152056422787eb04463e4c0ad8f770b6206ac3348f870f9a1ecc6be86171b1906ae054815902b63ddc2d8813d1f261a7c244848b1b1e3bc438483a1089e1fac24690391f1a1f2c71187b11ace00dc106853f151e3574697837f10aa217c050c0a11d71056e7c984890916363c77883a1089e02a40ac808f0462) (q (ReplayFast.packedGroup 6 0x544d481012cfe12a425681b324ca1a242aa8ab70a0a4124212830323564fcc1708a58820326a4106898b0202279419f80c306ba41240d0855d15861ff430f845510850d764d4820d131612a40d984ad06ba499219fc9a902022794106898b095206cc2569265212240dc294833f06bb14142aa8ab6867f12b42579049157e17fc891878b1596118c2ae8d7b158504064d4820d13160c1c4b584a90366407c255926100b212bc93684ad24ca127c0e280df2bce42449858101005a149c05285d9156e49c40698abd0a0a207455f87ff0c6a159c55c420d895206cc80f84ad24ca0bac4d48023002a043c088909101ca08345029604841b2adc2af85051fc22afa0d9c20d137619ac17589a9004e00740118689002a12b40d9967f06ea0d9c4c58a590aaa4fcc55b8303084a41242829153063a493a0d9c66b135206cc4f2835d08aa412419f8aa486bb083450882b5137619ac01184a9002a12ac2568430867f19ac4d481b313ca184c1208925041a28444dd82eb004600541ae898b01ca0cfcb02435d8f3626a43468027146e296407f82ef12a242d41ae4a37935215742aa8ac3156e1ff4b0d41b3924a08344dd866b05d626a4256941f28122afc56187fd049e18149f48915120a2a4c55281b3146d2a4e7e18ab7140a28de1a4960501be262a492c307041a284415a89bb0cd626a45658925146e412455f84571eee18042164a378cd626a45658925060e083450882b513761844216846914e910b625484ad095e4504927925724b21a848fd81f7085a166c8724925841a284415a89bb0cd626a401184a9002a12ac25689e508de10c68a0924b202e493c3508059262247ea106c66b1352113c2189049154a24940618fd113ca568c12081a30c2611e40ee8acb10821fdc10689050a424d72492c9a90cd610c482485e1154a284415a89bb095212b44929297257e28dc23b84790c9216447188f4a886319ac4d48a9313ca26ec25484ad1fa2249494b84311d65249628f852d213510c6350866b13522a4c4f2842514220ad44928ab9085a18fc218492583f21a3433d8591124a45e27e8c4a9095e07d40fd85bf1572481c7c64a938046005425681c51fa23ec454980e49fa3071450882b5137619ac17589a90d1a009c33d8023002a12bc549898b01ca0dd40888a37209a428c350842d0b22166c6929517207d2a4e0d0844f0cd626a45498a590aba15545618ab70ffa187cb10870101f2210c48a85231db52a4e0e2842508fe28449f9810f056a26ec33584a9095a0cec7a5943d0d421b6c9064a11937619ac17589a9095a284450e837706e24f344c58a3727e603fc2ae93f92bce2b0c55289e5049e1154549833b25fa0b247d84a93a2820b1480b49bb8cd60bac4d4867b002a4b5454989bb14ea5814aeb846908a22b2c0d98aa493772a4c33d801525aa26a4335898b1376037caeb4a93952612b4927852124b52a4e33d9377137712a4256943d12cf1484297909a90a7148c84b48158db62822335c4ab095219ac2568815205519ae275866a902b1484805466b895612b493e852125090fee2e187c70b7d0bae4d4868d004e19ec24f84a9002a12ac25684af1ffe476c8f4964d23c2479402c803312d60bac15a866b223e214c54992d514ea0e4c8db813506fa259c40a952707f60b5c8e24967860e00143ff9379014a465419c906c90a719ac88f89a9095212acb2691db095a479425791e9004e214c3918599157216f49d8937b03ee148c8364853935212a4255964d14ea3ffc17591ef10a6052c8fb91c5081226ea429c9a9095212acb268a751ffe0bac25791e923b61a3433d90c90b3626ec55c818f029e16fc8e289e5082e18fc3a1466b93523ffc25484ab2c9a0bac15a91db0066478402c84af23d21a8433591c51fa2432442983cd157a259c8f783b50b32257a4b3c4ad23ca12bc8f4868d004e29d41cd91b7072a109482485e30ac647ac2dc8ab890a72a4c20083f910a519ae4d48fff095212acb2682eb095a479425791e90d1a19ec53a866b0e46259c8db83a1074e474486491f715260df482485e323d616e449251f787ee12ac25783cd082e2af456395e11375259e1fb868d004e0e4c20b8ac71376091cb24466b94ea12bc8f484a923b600548f7859907520eec1df8ab9236e474486489670b790bae00e867b0d0628448fb911f05d60b1c8b791c5277619ac3c391b723de0ea453a51f78cf6005496c4a1da8c20adc95e49a9935247dc2ab855b0db2267c50e899b0ff2104499d51f793520ddc8fb91ec93531b744d4520d8d1a19ec25584ad095e1484815928924fa0164a9e85910b321d1c94a520b8d4209ca904d0a90a464a52903c4ad095e147c2c99288a407009c81c51ff8c0218743028aff125e2bca8fdd1fb211547de25484ad2373476c29091e4943b1d343a9959b132528363f38788935328344d484091411283625584af0aae156c36c8a1d12ee288412687f92ab621bc48c8a1912920f349288a0c853b1ae414e5179895212bc8b4d38b24ea43fc2cd929ea29b1f9c3e5513395460f34576512f8c0a55ba896c0230d12069c23d81b52d8a0c02891c4ad095e4bc2876c1f90b8543762ae80e4a1b305949d850d18c5e24ba85ac29f07250d1e158836285270d1c149504f87c60ac24dbc9c5117e26da824c4ad095e2a9445f8abea04b) (ReplayFast.packedGroup 6 0x9d41cf8a0886bb1d9c1f74275873e02bc25484ab095e0ad413a926124da0b4c8c383c704ef09dc6394275856a0e7c3848101015e1a7413a85990e5e24ec4a0888910be31cc1e3951105a6441a13ac2b5020202bc25584af24fe455c01e82d304ea462442a83c710c20a7213bc88b25ba0a72080cec5015d01760da84448013002433d801525b2002416c80ae801302bc00e8015020213a402e800904ee025c05782db024641fa13bc0af002a13a400e809a8013002402e810109d202bc00e8015095a026c16d8523246102963a3917880bb002408084e9015e007400a84ab012e029402e88530407048c057405d80ba002429180a5895a479424780a480bb02bc08084e9003a005404b812301360b4c15a800900461a24836904d20aa1a8401e920b00ba1ae442a81a910c20d2c82e829d060a0f1c83b8435091e422a0e6c4ad23c9029621680af00460054256924f0aa207ec995400b8ca2193c2bd4009885a040424f84a9095612b4257926124ca49b48a48203070200242b4856b001642440e6850b0149073625483c8814b00dc12d835d04ee134ca46400b840612ec21685912405002625d842d095245241018591004e13342548101229249cc25d842d04060e0424f84ab24c212b493284af24da00243728591004e002c05281cc80131b9434d8009000615b413b896710aa132c462850e899b00dc0e6d0392121002e12d84cf099a132400587ff11f621540e644cf84b6143c26788dd11b6134442f92db039b07342bd44cf8016237428744bb820210b425484ab24c212b493284af24da452410183812bfa45e42c8868d0cf6127c25484af0e8e3ecc94e8a7d099e15944b343818b2212a41c090eb22f224941dc87c724850e06013801502d5080e2549149085a080c25d927507020e841d39243162243aa1c0c4a922920e041e4c69b24e50e0625784a924da080c09a870f2292096c256926509564984080849f079257f413b885511e60e042bb84cf09a2143442843c9895212ec93a842d02021a34013867b002a16e41e48a3b244e545c4b59242897712bc254926d0406452425692650956498408084e9015e127c34f83a90ade43ac1e492270ae209c425d96648ae312bc254926d015e21544448c73078e12ec8c343c989d202bc00e801505b6026a1aec25b0791080e2549149095e49b42569265095649842168101093e48041ae92750ade43ac2b883bb248607e410145718952127c08084ab24c212b493284af24da4524900835d24ea15bc34f825b085a1a340138393072a0f3445f8a7d14fe13442b8893721220f2601b80a5079124de254802721d600540fb81648adf1c1c34f825b007224dc098885510be23cc2bb8579099e1344426850d8a1a1ffa1aec4a9085a257487591492bfa040427480af0d1a009c00e867b002a12ac25684af07260e541e688bf0ade395c1ae83b3244e105c04d435d895e12b445f8723095249b493284ab24c228ac53e84c914f225fc92184770aa60d724bfc4a90f0e489c4b5c48f23b5259e12d869b0dca523413b456f8952452412d84af24da12b493284ab24c210b4080849f0f8e490c93983b90d361b9453f8a7d04ee15bc267948c92bb009c25484ad0b7240e4231462795ba24bc6b88f7715ca0874334862691c70b0c8ed442d820213a405784a9095a0bac091896085d702bc00e8015012d040625484ad0202159c2a8842d05d61df693892910a424a82175cf770d1a19ec344868305d6037c521855d0c0a291a175c2eb1eee030c0578075095212bc3be861d0c0a185c57a899715ba09342de873b23fe271420695548efb3ddc3be899b132e502430889a28efb0bac7bb877d27fe2bf43088af08efb005401180e71eee02bc03a84a9095e502423e8af10c16238c2de85bf0e461cec0a58af9139240941228193081a20ec4a6877c85d73ddc0618a2b14fe037c4c182eb0c2218145488951a8122a0a175ca7505d602bc03a868d0cf612a49388951019e2a0c2c88fcb28121d22216c5510186159c05780750c0207dc2168a751456037c4c182eb12a22a0ca04863b124a29ea4a8c24d28c90bae07982eb14f2281452a442d8aa2159c0fb8101095212b421683b921d643d429090fc885b15442b381fb0c0202bc254924302463f4c21649258d1a19ec2c8874922f1241e25484ad0cd7482493a45e787760ee487f4567815e008c00a932b0aa312a42568462835706ac61f4463a87a259c9328529212105b60b69178886312a4257863b0b790d764ed8a9114fe2a0c2f38906867f1e1c72b42eb81e203e44c1855114f1080e25480152402257487541b3804e0054a964101895a454c25491490a42456a057c4a9036612ac93082eb135219ec3418101015e1b847d98203095612a4080867b015e06cc80f82eb002a0b1496c93c2840728642648a13140a15544bf40af836612a415a80af067e490a057c1b3095212b493284ab0202402c2949091040657b480f926100b212bc936868d004e127c0fd95a3060e0cf419d93c32356096c018869b015e09cc42a80050ffe4de409a8425072a480219fc4ab0952040436d82b50366402c80f926105d60c94247922705ae0b449e1918700621a6c139885510c254e414e420d8d7206a2080c20d0046009c00e801513520404b3f81b30952262c07380cd212108360118027003a)))) (q (q (ReplayFast.packedGroup 6 0x2bc25584af0bb205c4acd874d00ea0f5c1e1824903261c8c95b95308acf1fe44e289b50c0a1596acf865e893f0924991419787ae0f0c0cb80af0d121a0c33d868d13860924a3d891b104a127c17580090202541224fc0750ab6153c0048993159e0334a1343d782e618e401384a9002a12bca0496348787065c0b984ab095e2bac1e68a9f13920f0c123855515a610140ba81cd15e2193c1eb889729060a1c1b18a6501f2204c0d181ad13ea2abc31f912c8787272425584af079a2a7c2028175039a2bc44cd824507860f5e419856b03310f0e4cd84d10c9e225c40983c307ae06b41bd938f155d10c6127840b1cd50f0e4fa899b034613444094193849212a425780af276216f403a814b0c02064c41b8660839b18cc49741978ace065c4d992b702e618fc4a88177095212bc3fc82491cd64c8c391954a832f4adc0cb81cd139242dc004438784a2037cb3041cd839a50240b941cdac6e065c0b9863f0c7218cc4d289c9138a1fe400484712911065e0b98027002a10340bb8009032e18fc31c8165276207343e3814f08e243920e6c0af00ea50a44fa4197815e01d4004840d095212bc2de85bf0e4607340a58197106a224c23283c082e705cc004423d895612bc3a9856482e705cc5488aff13a610342b4868d0cf61d0c25484af0ff608f4123846513f612646ac88b5029624742e286010c764f4457e41738ae205ca108c46908163eda0b9c68d0cf61d0c0138015256e15b40b980c71366091cab588b5123a0844541843121b108469e886072aa229fc37289da82e715b43fb92b710a219ec00a92d50d1a1d0c0b989d1282622d448e823d13ee08443728af915e6181c9e8423d804e12a400a84af038a08f40b295be842310c44fb41738fee05cc10894ab129e22dcadb8fb72d32178c4e442118d1a19ec3448683095612bc3a9875513860f344da41738e4e1fdc24f84a9095e504c12380ab116222b43dc87db0e9e1d443aa8361112a227c37a92ad2cf618042e2814b1d7e0f0c1e0821102e6096c18a8673086622341c3456d8fee1a3433d86890d0628ac4d695950ada02aa428c46908da28aa40ac7012b751cbe1b593be8dcb18d47bb46918df20022313c81f0225178e4d295cd12e115ee2b880ea89a303cc07884d08aef12b425789b68ae30c1c004456f895612bc54a83cd159d15b63a98755145d15ae03a80ae8ad312ac257817702ea44ca2b2c7552265143e25584af0ea61d544f7450dac3a245a285c7f728a913465698a0514c90be6237931305f2504a267c50526b913363c687f70f7512ee9f68fbc85cf0dd406482e6885b53e4b2c911e839b001c3ba837b0d1a19ec0e685670e860404004830700461a243e3938f06060f26a7c9190868f0c24189906c84eb08b43f841cd800e073413a83c90eea1a3433d834719ee1d021e4c027002a059413a83c9095212bc2164347879212a42579409068e10b62df8a7a868f0fdc39184ab095e052c54189b30ff20924a94952b14da0f3453e42758e46001c3ba837b02020024183868d004e19ec01186890952005425787430e8e16fc0a58165271e0c0c13a83a1099a07d488841cd800e142c205850b000e1dd4346867b039a10b425484ad24ca49c4257926d000e239447d8891080631ca0e6c101095a07341a39152839b001c3ba868d0cf60734216c5910e8d073600484a9095e29ec2df84bb099e10b418e851f0399133e0048307004612a400a84ad1186258225dc00925420c848f5442d895a12ec92743c9804e00542c8816b095212bc2688f8d0b2e168493643819a4a4242003c0af003a005400382b50a02026a003c007102a031a145d4f92389001e003868d0cf60f241d083a707521334267842d05161f1c1c090e0885b009c00a842d21fd133e1e483a7099e1342285c4a9095a134e91392310a3e48e2268c4a9095a12bc87585bf21ea43e487d85e30b26189a267c4a9095a0f241d083a70752133400a802702ca07d44b044cd804e12a400a84ad2486497492790e502d616e425dc51f24b10f261bd8101004e12a400a84ad2292454c1e49141074a3b4c28f915d22b216e40b543c98202001c89d8027002a09d41e4915d075642e4216c1f902c90f26346867b0f8e0e063c3874284eb0404256915309520d1c8a44007820212a42568275000e0e641ce839b228242e48a4915322ba0a2c1a3c51f22b10a2e2dc81b284ef09dc16182bd220d09de88f82b922dd001e00382b502020024057801d10124afa003c0070702040405784af223e47a4350951110aa222463983c5078e10b48b7400787020d1c0048367000e0a2c057801d002a0b4c1e48956800f040425584af000e455c13b914e800f1a8401e80072a210a2e08084af220e46243508c73051654421a3c009003a1a0c1e283c7099a0dd425d834712ed13360808009060e008c34491f50602441c184916489770f1c0808009015e0b4c883832123150e0605784a907020f141e39187085b0b4c348438189520e04257926d095649840578c7311164b7414e918705a602bc00e801514420f2636c809a870312a408088e3229109d600484a9073e09d41c083c90d220f141b884bb085a476a25dc4af23d110b634e870908590f261c0839f0e12040425484af2cca1a741e483c70572455c216cc731122250470e43c98202441c161916e8703) (ReplayFast.packedGroup 6 0x4040528007095a12bc0d388bf155e1fe41058fb52246278c0ce816d0a46198c0ab8a7082db12bc25688bf014a3ed44f18243224606743cc80070ff2197c48b88e10f2a077433d868d02e604040ce80a513c60c1c0b6820283bb12bc25688bf13c600742548015146651c4ad180d120b614e418c81dc8417001c05284af095a069c45f810102e61a3433d8741156a1c941eb42038e8e1f2a0d6c79b08f21f2a0d3c0a5035a069c4de85050aed069e00381ad04061fe432f8919129204040d3820b0a0a540c2b7420b800e040425584af15360f341058ae684072bc42828ad2835b15542a782ea834f001c2b594448327064c311820313f505b60528007089e4edc5388479145504062b880070ff605cc25784ad014a2a9c45f8add147604044f681a30c2611ac06882e71086263c2ae8ae0820305cc51d816d15ca12bc25680a5154e22fc56e8101000e008c34481b508f6069c9c78f4f06020dec300863d140a2b8456693d10a0a246444c81ad06e20dd450b898f06c60a1c14f8a9708060f520d6c173095a473c2328a7a82db05cc0b68553159a15744c780f3079600220b6c173014a2a9c3d484af095a22fc320868d0cf605cc3d48741095e12b40528aa7117e2b7430896ad085d02960d68691035a08f40b9816d13da11847f08add0c22040400387f30f1e0294b568a7b0f6e256c4a4877b081a26fa230c23d02e605b400381ad0fe61a3433d80a50e825ab4570861d13da10bc23084a9095a19ac0fd84572491118630e878f095a118421990a103f6115c92a44618c3a1484219c50d2af110be25484ad253249e429092a687af10bc7e5423d847a06b431180070e4a05b4346867b02e602943a0843307ae3f2a219c6230fe6143c4ef84032b4a55f211ec1ad0c461a3433d8173014a1d047e5823d035a001c392868d0cf605cc0528741004600542198fe100124c844834433835a001c392868d0cf605cc0528741085f192c1ebc3d7120d08f60d686230d1a19ec0b980a50e823f2c25584af079a06b4003868d0cf605cc05287410c82154c11e8ae70aba265ca278a7e847b188c39287f3047a2b3c7e1890512aa55f211ec6230f1e12a425684af0ac61834937928f120a14844aa87b6835b029425584af035a0f34576816d13f6001c0b98ae5040608f457a85eb0ac6242448185cb13a50f5e0fb9178847b02940b98ae502da27ec10184ab095e06b41e68aed000e3f8457e87f90cbe24644a489d30417093c3fc84130e09080e3008f77144d06b60d68453001106b60528aa302da27ec00381ad1fc23ddc57e86010ff2197c49088b7085d06b60528aa302da27ec0b98ae5000e2bd41eb8afd0c162bd43fd820b14d606b4380855315ad06b60d6864f040608f449388a708660b84004420b940a2b5c201820b115a1264125855d13450f5e0528af51546001c0b98ae50c060f5c48a889f1db22a42217c4031f6d0f5e330824913a5080e25684af0f161e4c43b8af4832718a43128ae482db008c00a81c502da03942a8416d8aba07140528173004612a400a84ad0c9615ec4b041679d6e494c923851f24bd02960528193125e1804891819d21a2001c2a880c30ff6090422a8e9110861e54457849908162a0a052c0a5032624bc3009123045208740ce84af1f6a43440038173095212b44fa89ed0ff2197c48c892111a63d9c2ad89e913ca12cc101812900ea2694277824902da14f493240a5832612bc7da80a502cd05b632684ab095e3f5c73c89ee82cf05cc4f680150d1a009c33d874702d902960138173095e064c7da801502ce0f5c346867b01490f5e0c99123033a4344003817315c2263c3fc926908b629ea0c9c193078715742ab82ea832f03cc3584101800e05cc25584af0201064e003817303262b7457880090ff2185c0cb8997049a199449088b727e1065e21280230d120c1c18193f314c2114c1b393be8327064c0cb4347849a556c066891b104a38620c9c1730c0a1e4c25484ab27a2245448d8905104a50947e18193140a15542a78347157229744c7836f11723f0403a852923310d1e00392770ae225f449f93bf0806114c5174193800e05cc5669277032615ba0cbc173095212b457081970aaa156c569954f1585065e00387fb0d1a19ec3448683133613442b88829148d064e3fc856482031d4c3aa8ad8800f0f0c2ad819715f20f0c1eb84af03262bcc7da8aff2af2245444f84ad10ee1e2c45f8ab302e62b8c2548ac7096602bc0048101000e45240918461068e10ba0c9c19715f20f0c2aa8ad507ae05cc5718617095212b42f08505032619049e88915122e239c48288e11f8e3f0c5338ab327f211ec527855b158e12cc2998535065e49020c9c3c30aaa2b540b9819315c50f5e1e1819702e62b8c1eb864315e6155456a81938326156c56343d7895a12bc45f8ab307ae065c57c89f7048605cc57186172752223a1ebc9f701a200221e1c99f0012065c57c817315c6185c12693cb123620940668e1914ce281456a83752921073625684af0bfe23042fb41978aba154c56a817315c612a42568557158e12cc0cb8fe12a9a2bca0cbc17315c6155c56384b3133e008c254801513ee0394ac04193895212b430585050966499a0b9c173032600220b9c17307ae2be495b93148327572c0b9c4ab095e065c1e683d7078605cc0e68567032e)) (q (ReplayFast.packedGroup 6 0xc1c071833483270d4411f810f04d2099c0da93bd00ba0084132801310da064c07184a9095e086c3288eaf15520b8451e44af86ae0cd451e817713550cd611f805d01e2098c13380c920820cd21abc1b504d2099c9de8356895306d41348267277a06841abc4971461086e02e836f01e209a41328813043622b443f966f092a1f5c3fd83f706ae0d7455882e114950d461348267036a4ef4087819309510c2e087819286130a44257826904ce06d49de805d04ca0c241858a3113aa29140d082430b1215c48b5842b06a60d442d3856f1459169e1be8a288b1309a413381b5277a12a22b7c64d04d209943fe8879116a22b410d856f12450c2e1348267036a4ef42548e83092d0c26257858906160c242d3458980ba09a413381b5277a27545228f9b09521a3c33e868b0d0a26acae386db2b2912be1318267068212bc1348267036a4ef413184a9233a443c012801314520e9c0b285888aef0e9c85f44af860e09a413381b5277a01741b384a9231d11161b3805c836b06d402e826304ce0d9c8c8442f888a1884217444593e2181c4f9442f8c2a2bba172c2e509290f46456887b116a03c4125938707a2086a0dac26904ce0a44528842f095e11bc22281b513a910be1488a51085e17ac347867d14521d0c2e585768bd728a423485cb0f0e15da217c42f0db60a44514868f04d2098c33e95b28bc71b7404b45a780ba098c13282670b4e44622bbc05d04ca099c2bb45cb8ae20174134826304ca099c95c83a90b4f443c1a691048b1301741328267218e42fc1a690bc8af709a4132841706b915de8eb9183069a46a22b8c05d04d20994133919d23620d348bb456d8a4a4082217c2910aee15b402e826904ca3e6c52889ff14621fdc22b842f051228b44368a3d0ca215744bc824b0ae259ba2bbc56d00ba0a447cd8a5113fe28c452287f708ae193412788790ae322d4456805d04d20994133916b231e46c4144835306a210a451694af043615be3a695c48937126c43c89c6885f01747cd842e8adb15bc511856d154209a41338445036a27e402e828906d609948b58467151915be1348267088a06d42b7857108d227622b8c46f0adf01742b8856f05120a444ff457184d2099c22281b50ada069c02e8263145a2a6450589dd06d658ec725456f84ca098c21281a704d2099c223878b088a06d48b19177220a0d0402e8f9b13fe29044ea83ff0c2a0904725823d038e00dc1d4869f26ca19ba2b6c26904ca099c22384450fce551a2b5c989010626e22b4c0e3092d159e2328a6e8acb0b0488345518d6227fa29ec0f328a914ce4c3845512e5143e31093be8a1b163c2e044ef84d2099c7c144d189a22bbc4f9860f15bd134626889f10c0627aa268c6090c362b6a257c457146112a625489d508aa28c2254c45308d6278217cc087011225ba12ac40f292d0176a54805d144a134425782f900ba3a0c95a81fb04aa298c27784a9260113be257805d1d0607ec95a825514c60084345861d0c0a29a452f85550a32507a268c26304ce4442257c2f900ba28941318267232212bc18491a6895f098c13395c12285125e1318267092e12bc823830d221d12be184831f20b1125e131826727f50be602e8a2508ca294a02ec29109a201742ae8a6280bb12bc02e89d70ffa0be453484ab14ae576c52981a10186125c2d342f980ba1ea417c44d180ba118217cca6913ae294c24182f9034e297a257c05d13ae180430f8a6304aa1186aff95da80bb1184531805d0c024ffa230c05d0c02118430e860514d2297c3cc87ce88c3017423e861d14d1017602e8a570522113c23e8a6908c2294a256c0df2bb5118624b878f0fee1184457892b0f761cac52d932f2602298a255c26904ce11e49de42f98346185417c89ae8953294c24bc409135d1186a0989ae80bb09a4133847700b9113606195da8867037c90d442f84ca45aa1ebc245010606420d3c1c1034d0f5626488e711fe150c3f0931887871afc1699398863307dc05b942e85d7016435c82bf1aa50b9e49f8d6e847b1fdc2c484968417283c5398ac127aa2b22101c0070f3e1e8cb5a41dd8d72437a0eaca231342021c56441cd875252f20d9c1d52791069e13482670f4a11320c9d5ff243505ce0b6846908ce313a0b6cd7d08de30b20a9d06b23b214bc8f34101831e3ffa057c7fd2815007619d912a802b13247434007815e001c00e80150db21b6c04d40a581920b8482b40279a62348a011d44910d222e2004c76707e5001e0808173078605b41e180230202029400381730d1a19ec25484ad095e00243a081930c82192c45f81cd155e2ad43c587f90e4a10cc947926b2142166c0fb90f68013008c08080a5000e05cc34680270cf612a425684af0e8e064c004926324d6167439490e914e240e40d981ad211e49040d38a2a80130404011867b0d1a05cc3a3819302a600220d3c4a9095a0c8c8ec4153860e12b425781a7251e16948798153213214bc94641a7860e12a425685990b3643dc0a9866a832712a425684af24ce4a2c2cc929882af1fe432f415383ee568a011c023002a055c0a98fe121ba15420a9c1570aa6040400381730d1a19ec25481930e82069c3928152834f2bd42828ad68327055c0c985510c7a008c00a90dc8327008c00a825527fe03947b74157820205cc0ab816d8c023df4497819282af) (q (ReplayFast.packedGroup 6 0x11347ce40e380ba03c40c9844f07f2125445a8827089a045a052c25904c60084133801301c602940b7911312f105be1b7805c814b029412c85690326113c02e8973131a26644bc824303420b843ac887f10fa247445094310fa61992052c2590ad201740528ad1148a27cc170823f01921d640b78e18814b008412c801301c6109402e80a5053a27641048a2901923d62052c05d04ce279c0528a38853b0a744ea8025002605944d5814f21910a7602e82e1019a3d6212cc37d0ad2064c22782592822266212cc19300ba09642188afb15a211ec23e8aad148a0b84b3887590a0621f4a0f88a106e62bba12cc3d1061201de0c9844f00ba09a4131826515a22a743fb886d1f3a59bc57480c3116a22b441388ef10f622e46c094491e2200b428184c9158201dc15d84fd1e9501de1328269153a21b457484c900ba1c044b6825914360a742bd886715ee2064a93807715010f460c9844f00ba10c456887f70ca61c047ce966f116a22b445788ef10f624ac6c087590866286c4498aad08ee13bc0d38a450f162bbc18d8923256617941e84893a95e1d5436d8af6886350dc0c9437d8ad201741b78445032601741348265133225e41b5847708fa25d44c389a113021e3c1be898510da15ec4c8899d07a71c9c218437d8326113c02e83f906fa0f4c7db45698ad219f4010868b0026118407185570a3222462608462911f0dac501436d80ba0d2c1b68a02899f559c26745698ad2064cb1195da8ad3098c13392b5222225e451c8569281229422b4c05d06de064c22787f71f3a59bc45a88af11de24ac7e38d81148214a429381a70ad228c2446c6a30e91222e0378ee291030304377830090a703cc1ba824b019a1ac428281170fae3b6c40f48518a361bac3e74843821200a241bc217033120d612690929053038406c860c8fc30b5c9ad4791861a1e447b54579826215e2342c6850cfa1b823ddc6cd04061ae40e147b7808e04e40f081648f471e643e5479d8166573a3c9c9590c05189e0798177010a0f54313477b8c5a19a410f93908ea311f4102474f8d7e099435192f72d3a1d2e37686028e7b1c5c355882d0722004414f92d88e6b23340bc47338816373ca584007800e1cca392c0071ae91c36003873c8e0b001c39a46f5800e57ea372c0072da91ae6003879c8d27001cb6641bb800e06ea146c00705191a4600393ce8363001c0d8468f800e59b2346c0072ce51a2600396928d07001ca25467b800e59da33ac0072d6919ce003939c8cdf001c61940fb800e03ea331c00728f1198600393348cbf001ca23463d800e383a30dc00726c10a0600382808c1f001c967460d800e4b42303c0070e9500a600380288c07001c34945cb8b9641422fbc71d0be2163a2f5c00725ee1bb439a45cb863e0c8485645a78cea44522c4c193095611f44f045778072073638481cc8ae314a4297918484eb08ac13a456f84d2099464d44cf8c22133a2b4c7f71de1159e23c94688a6711bc72544af856e34c2256c6592d9d12a63cc95c28937156cb5b449781e65072219c36d2d290d4e347835280030c5400043358d1e0cd2215c03d241510a638e8cd0880b093c587430f8caa0c3a1b2c36500b90f1e7cd805c803b02d400e42cb89e60b2a1c6c0512d09077e12381de86cf104ca6743578816580a1a9c76b1dbd02ae3fb80aa86a3103466f40018d36000219ac76b07190cc62028880862310049d2430b8ff65642148c40d297106d60da826304ce10b20dac1b5095a0a4452883098326113c172c61d277d0a462ae8a44836b064c227805d08fa06d414895c905ca0b84a088a4485cb0a44ae48269271e064c227941115590a460c9847d04d24e3c0da8209089e0174347867d0d161a1414889790496101c0788495116a22b4413887b05ca22e404382bb2b7a3c442a78a3885cb064c23e8269271e113c02e8a3104c60994880911506a60a24214842b145a15bc1844291832611f402e8269271e06d410482e104da261c95a8263019a410a104c05d14de0b8451441b5856a006c131826504ce004c0da910b22c20aec04a8fec836b09a49c7819308fa113c02e95c90aaa06d410482910e1a28e2148c269271e57242aa81b5041209b414842098326113c02e8aad15a2101c3ac887d10f62284456849b092a1f4c10442918326113c19841b58326113c02e8a810e1a29da0c9c05d04ce0b94185819305c2463c02e836703270b9402e81930aaa154c1488a4512f209341b7940e8327098c1338341036a064c34580210a32507c172805d04ca099c51c8a410a0a468c8bf834d239d0c2e1348267036a4ef4185829114620b9495a8496861709a413381b5277a0b940c9805d00421a2cae4855508662ab428c8a31283e0d9c5558605277d0b96172845308a20a445144309a8122912172c26904ce06d49de82910ace28c210dd0570622410a0c9c19304d2276413381b5277a2784172821b06120174170829113a90c26134826304ce46742bb910e85cb09a413381b5277a064c4f0845113b1086e012801302c9064e148819304d2099c0da93bd0042004c10d89790a6615a210dc55d0611064e1a8810f0042004c0c9830b01c60d5c19a821b145a05d44d5421b843606840c9805d06de0d4411f80f1021e09a401082650026038c51680cb20ea414c70a83c705c9086e08780210026) (ReplayFast.packedGroup 6 0x12403e82831c9a380c2978e6484c30e6411b8233044a08b413083a507460e842f2844d1e1d17963048e68889b1e1c74582d7084509867968399046e08cc112822d04c23c3a206c3990865098613083ab06f608dc20686a705ae5a8c9bb828325b24aec00683cf1c5e10bc2978f56879f0da47c582330fda1f1c3c38743083e1a049fa42619e5a397c130839906d23e2c1e785ed0c8a3c3473984a7026a3b14353844d0bca37949bb83371e2e3a647088eab1d8e015c01680a31516056a322c5ed00fa3a2a313c00d1ac9182678d807d1d2917b61b48f8b0c8a0ea47cb439987323b5a2b4c04d0b7223f21ccc22507323b1411b8609091e189c09486651cbe08cc1fb87ed07e215a41cc8ec5073a17b46f08111031e0fe458446658ad20e6435382370cca1afc167827f25b2003400882af27ee20b2332c5690e2e0e6411983f70d4e1fb41f992c70726004436d92d88c4f15a41cc86a707ee1fa4119822d0fda012443287e506724b64724844b059e0e741f994d31dcd18262b48399091e52141b48f8b0b720fdc3f6823307e619149f38ec50caa195c7098de7044a08dc0948e1702221b6c5ad456984660fdc3f68569050e0fcc3c492c68ad30e64353856902d251bc1678ea5076e38da2b4c39906d23e2c2b483b7073e0ec430485e51d2e3a6c09d81f926f5182635382371c6e392416786bf066e4b6495d800d055d15a61cc86a7046e3a942f282cf0d7e39a496c83af001a3cd472382ae873318243138e8b075a0fdc3f6823307320fc41b48f8b0ad21f1c79645698e2e0da47c5888d0b72397a1ccc3990ad1189e1d98e8a87330fdc1b48f8b11ae19146ff8e6f073239da304cf97076a3a2a2f6cee710ca38322f2c6a7059e4d6a017c02f007600cc6ec402f9c9a00bc6f644e78cb2196c35e84e68bc70bd42414589846e08cc112822d26fa3c3a2bdc40708122e22230c2370466089411684608ad737dc2758f488ad33a2c1d98e5e8aa301040b244ef8cb2196c0df44ab9bce13ac79144738d3e0ea4b2d44619e1e37dc0c78e5e863f389c745831f1dad1136353946e888b1a9c1424433846e08cc112822d1e1d10c600b8098885f3bec1d58f9e881b0e9c74543d18cae196c731437d85f20a621b9c00d29f90db67a187bd1dd50da61b4836d27ca0dcc7b9851f1ea50dce29585251e7d0db61b68e2b0a4e3dca1b6c5310a4a387a1b4c6570cb64d447c885311c4d0d960d185050a6a237c47389050a821f742f6433f848a189a189c61d127d0c26206962685f3091cb0542e58fea4f6214ec46f08ae2dda12ccfc3120a2454abc424388ae4c02105c03f1509077e3fb86290196077a104c61d2601075612387fb244505be7118097a9f6362a03ec6a70fc101de351833e804300844c0802100ee01f404b87fd0aa62a0204bca2900ba03c40c9844f0d6101f6010807d151a064c23e846080fb025c02e836f00f9025e03b85530042064c22782e5150101f64c080218042025c03b816f032609a4012801b04c619f41328267002602540ea8259041225d44d38a1f00fa103421191168413090c16084230411075604b81d480431b6401041d580ba0d2c4474021812e5a040b78269004a098c009802103aa380412c816502d60db4997899883ab075417c856a83ab25d45078085134d008632e80972d0205bc0c9826904c60084009829d256a03940fa847d1c02075418482f904150c260c9844f00ba0d2c50182e4853b025cb40816f04c6099c88895db11520d9412c40978db6025a104c05d04d2098c1328209053a0d34881917d075245d204bc097083a006c0098308812f1b74132826910da0c4c0c9844f0036004c04b836913722b14b238aba86d305bc0c9844f06d226744b7964713210da60c9844f06d202144e689c1049659121b4c05d06de0962189c01b00260fdc184c5e329a90b861df90ce853b09a41318267233644341d491a0848709a41318265048501f629d91ef00fa02141d483bf0d3e46348b390c302ca05ac0fa859120c20c4c1398e3110aa46cc40084d925ae46d212cc26904c60962104c26904c6472c88b83a9235d05be1048193089e0a740b782e11e0a2672170c16f0412017436d836b12e905be0b78208853b01dc2a9805d06de2662104c0770326113c02e829d0db610c42a9899915ee0b843fd820885c301740788193089e154c57b8a450ff61ac214ec0770036004c170854f01320a742a787870d090b8603b897505c2288c3fb805d0326113c7ce80c301e2576c2a842e18326113c2a9854f14361a149df873b1429045e1268116853b098c1328027080e445a12ccfcf23a63fca121d16722020ea48b941a78afa1762071c26904c6053c052d0cd21860ea4857407780ba15a412c80a504860a740d38aad13e612ac11f8afb15020dbc0718076834f069c0c9844f00ba0dbca0a41a78326113c02e89e10b12069c4fc842f06110a7602e824301e2029412c85690326113c170829d13aa1ff4358429d849a064c227805d06e60a741b480c91c322094459887886e7064c227805d0c120c261b793be85c3064c2278ad1148a2ab40d3885315dd0a7651881a71481090e05282590ad225cc4cc8987034e2654304824312f2064c2278445277d090e0d389950c12068c0c9844f095626844c087fd260211cc1db8f02814b029412c84608413)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40624a7c94f064a0c8c8414951831e43f24a7d079064e487a4a0d08d064e412a0d8c2b10362183c11c469180321a42032c2d300c908061148221040124ee0f881e7047123b6092893a863b0c7447691409277011c356879d0fa50c76190831d24b524de0c38238925f0dd45b04927a4420efc86d492582761eea032c0652b1d2486344842e921300443dd4907876e451247fcbaf0826350a47ec3b312bd23e622682b291df17ac07348ed864a456a475c4e701d501ce245825101b60354091811d0c1e01cc0d8823891cb04ec014482b83461e3467145a79056169a471c6a90b5e381a46fc3b3076e449228ec6b90a392376892907323e5236e1d983b722b9235e1a1843b069120ae1df882a91a744748f148cda242465c18a91f08d3f51fc466429b8d3e00e414d48cda08a4722462d5e902f1230e1b78b628e0b1d94ace42d58e0a0b52460d1c522760adc8bd48bf86de31e245bcb4706d62c8a455c3bf24b91eee27783928037006400d80170d8e1eea28ec6eb0a39229e35c85fc914b1b846de856309120c12450c6b9063d227e244820306d1224e88f90c9074e46da447c31f0b81222e1dc83bb219921fe6f983bf10fb0e9c90b487b874e0ecc8fc48798baa258a439d01709d6492a432c5af2da1214e2b49416909f23b49d148318e9a4aa23f8c25109cd1fb6349948a8fd314443d094410a951f9621a931c8fc3173c2f883688fa701b403482388f7b10fc11c47938d3a4f6a3acc3ab1ccd1d3e2dc90388e3301041e7470b877e599a358c5190a2e1bac2fd46ad824a12e2355c23903620f3a33ed49f1fb519ae2ce87408ccb16d4213402f805e222a105c02f04151986017874e8cb700bcb434659805e1e4a32bc02f114919560178e7c8c8b00bc78e463d805e31c230dc02f1bd1177e01785de8c1300bc76045ed805e52522f5c02f2ba9179601787188b3b00bcb4e4589805e434a2b5c02f2d7115a60178ed08ac700bc7a24551805e3f32277c02f28e9139e0179406897300bc3304141805e0502255c02f150d129e017937088c300bc4ac444d805e4e52225c02f0c7910ce017935e885f00bc30d440d805e4bda1e8c02f26610f3e01792e686db00bc9714369805e1fc211cc02f04710c7e017871925990b563448788846f00bc0f092e6845b00bc44584e2826717ac017c02f0a0204cc1168e270a5e3e42116ce4f005d089603282d3284104ce7a48f33005f00bc0998f910a5e389c29083d0826713f47a4402f845a37dc0998e8b005e13bc7ae8059044a3d243508e39021e4c3c1628ed6845b13a4112822c84670b146434225846e1954112865b27ca21ca099c133086608cc09986a705aa4d6c23042d59bee08cc0178ed705922e12119c2d5026608cc3f6878926fa0b3c1f942d585aa0da47c584b9026608cc3f68f7b063e11842b493e707e21b6c2c4431f805e196432b8bbd1782158c5df42d586d23e2c25c8f7b02660da47c585b90b6a08b42268591005e397c230813110621a647c8413385ae04ca130c00f0a2d08b627484ef05a904ce35392d9001a0a0c03e83691f1608dc09990ab045a0c7c13087c711d60f3a18fc78704c308cc1fb87ed04c21ef49f042d58ad63d72130c44f005e0da432a91690b864c046bc422d82661a9c96c8049050601f41b48f8b0466195432c8225045a1fb432b81fd084610643c3842f07e904ce11282370d4e4b640248129001a05a4141807d04c60a1c35f942125760bcc301870308461e1c099856b11f104ce3ba802f02663b8471e93671d9d04ce36c8c8306ee2d3a017c261081a00bc09982372d460b5c35392bb25b20034a108ea284c33b5c14382372156103409982d504c20b5c1414261863e0afc206802f026601f422582610cb2195c77a82ed0b865a8c16b870b1d750b561b6831f06da04cc16a8ec5081a04cc03e844b04c20da47c586550cb2195c6f0842f85da57921b6c40d06da04ca16ac287046e42ac206813305aa0db635688ab1bed0b5601783691f1607ec713840d005e04cc1b68ebb05aa37da1b6c40d005e04cc03e8e5f08960984186834d094e170c2b087bd06da14bc21744a786d23e2c32a86570c8211f4665431f881a04cc03e844b04c2196432b831f1dfe0bb47c2431f881a04cc03e8e5f04c216742d2836c8267098477a84a71cbe04ec01783691f1607e42558df71d1610349a58627101a16442db8f4909ce04cc7ae8ea30ad60aec18f44ab805e09841b48f8b094e3bd472f813b03f21542253c44b1f2e0efc745431f863e38c2225c02f06d23e2c3e3840d04c201dc77a402f805e3a2c22583691f16129c2dc8f2d0772397a253c6a3081a1e1c13093df1de911361b48f8b0b6a3d22225cf971e5a00bc1dd8e8a82670b44099402f805e09842258eff0d56103413082d705064b6477580491c1a14bc77d444b805e10343f4822d0cae196c226844b05ae1a9c14192d9001e00440248395105a1a1c7178f570a3a148c7ba444d889a213c017840d05ae0a0c335840d07331e1c211402f881a01f432c865707320bb4017444d8092103411b833925aa09f433b82cd2156272a1ccc2611dce0ef4720402f8d4e103416b92d9001a139c0248ec500fa0a0c0178399077a3ca46f38f211c2e3c8c25584a70262167434e8059096e22ec798825f1d62213c2948f2487331a9c20682d725b2) (ReplayFast.packedGroup 6 0x268c96f930b086a0fb4b1443758ede0fc21b8c6d90845067e11792e9215505e636686c70f0a10bc44f848082430c1c0b440eb833e0c1c0b492bf033e0c1c13e8121125e03ac2168179091a0074219432196560214654420ba69a42aa090c19f084603ae183819f04fa03ac0bc892f091a3c2c647812106420dc2090c12104150dc61ba80eb06e22c0a497c307033e03ac58f43278ede0fd2186c2dd1e4e4dda0cfc30d060e3be40cf82d32156040c81492be861b067c2468307064e05e418682d106be42ac081912b06d21b440758021125e1dbc17d847f28121202497c30d10331b6c20e430d90320c3247ec0110c11206618380eb064e03a44e68178864f206419382d7257d0c9e40c830d833e0c1c36886cb0dba4afc167946f2156084c4aa806b061a4dac19348198dba067c4e082d104261b2c855806b136e0c1c0bc80eb0db63c2c64789cb03f64f94855822f06be03ac0bc844f11fa0c3440c85bf0fca10741fa874d06ea0d9c5b44819861a03ac497881902aa25ca4e0c6dd0da2067c4db82dd02f203acb0a83071e16323c190830d1396079497a848d02f223f4b50805f02162d5411c801d0baa0da2186c0eb06ea2c2a0cfc19f061925564e08954864f2664193900a884b1bc4301419f833e26dc216419f860e1b6ca6c8179298e10d421280eb016a323c4db82b5139607ec23d8743033d273697993fe937726ec16e49cb860e03ac0744187860e272a075c30701d6061c4e5c169257d27266538ec91919271e16282bf221116062c08646938b4eeca4944858d8e1b34741848481d703ac183818704fa10b2075c0eb030e05e4183801d29b210cc21140eb8ab603ac07f848d030e0c1c1e38179138a094406a81e501b60d8c35f87d3036127160758187060e05e424693f306c6007405a86bf282e0ac41b4856b07d636f49cb8992890b227c217848481d7156c07549c381420da2075c30702f2270c0fa9417030e011c07585551ba65274ab48f2f04fa23f24e1c18717060c1c0c3827d02460c824e0c96b064e254234ec69d0d424ab48af47438d4616743a149bf818e2dcc9938bc2937b02dc2a549bb8d7e16224dcc59d0bca170a4cccfaf2c62425a3cec0470f39258e0c7966a927b147c94943218cfa0c844b148a191420da247ed3c30642402a3cfc6bd262d17162448369064b0f443cf429b8fde08c42ee41878b8a1b747978999060e1b6c36882b5030e0b4c0498363064a10b414d94c6864b0c1c07580b50859061e2e28999060e061c19282d106c6531c21643858de21a4a192c1870b8a1b747978999056a05e418394d505ba0a1c047893d04a2036c06a81fb03ea07942aa87d30052374c216881927024b041c2814124e6456c819923b1f920c9447e493d860e05e423f81878b8a1b747978999060e1b6c36886cb056a05e4244829b1d06121c0c3855105ba10741f2842d0876264a14dc42502f207ec0fa847b015210b421a819f90fe0a6a0c3c489060e05e40cf9417090e154449e842d0876264c1f58186927b1a4c3b882b305f64fca1c2c321229214848a9429b90320e14952915b242a0a6c097893c870b0c84898915d070a45624dbc1790da24dda4ccc1790da24ddc2e24969816e0fbc4adc7e7136d0e16097870912d24b841c245c58db60c3407f8363289a0b3c16885c4861b26e495f86dd0da21b6c167936b060e2664183969f061a256a4ccc88108c50c36183969f137651bc18689992aea2ed24ddd5e9064e41724dcc3071df24afa4d4c6ed135126de378876e936b04fc3dd49b38f4a53fa4c8c0a11321082e01f9155041526be2fc87a6935b0f941b449a9887a0bfa4d2c5e5271908d611182350251268e17e82ff001e19dc96a49a18b3a4dca4cfc02f09c9267616482bd1fd1265e00e843b132d266e4c985eb038526664b5818f064e40ca4cbc44d0b1126563e283689327049408e823893231dbc1b4498f8fce10e41f8498d891a0d7c95d806912f9262e03482b08d23005c3484989a27e449c1d590b0930f07a44b0498586960174246868906d1260e5cb8cbf12fe15ac9c28981880232724bfcc07172e3304ae38cbe92fb113415843658c260d923cfc79f0c051a46006869086ab0d543b6860290ff37cc43f958b22b925e65838401169925de2d290a8906b1644322916880b7093441a87db00b525ce1ba8b4e92e335f41048d78913b031c6aa889d1af1096630e825892a32544819496ba12a3eba4b3c04921a925760a0938c92ab255484a8fa892b741fc4aac3272475253e2d285a324e10c36860830d207d250632d84e28edf1dbc3b58602864b0c94190929c90cf1bac1b44819a1fa0c8485c45c5a6fa51fa222c23906aa061a192d149217216848ac43238282171218ec873248505e618e830702d20c1c0bc8445213a220418e92df128211141928323214d05e62228307063a4b7c15a896b0696259c4b886a71df20b3c16b92d528de2574109895b129e00340158dd300ae25cc275817910ce206471d808d12aa40f24b3c44512ce123c4a749758d1e1f3a4b9d24d064e421a4b8d247064e421243cc06f10f102e605c810c92df1834777496d81a2033458c496b863a0c1c36e8168888b0c74183844492cf0b5c18e4963a066254491d495da0320c9c7d5495ba0a60c9c8c04959832619ec3e549578d86413a4aac3270222)) (q (ReplayFast.packedGroup 6 0x5c4e3c51908c50ade4e38feb056e3f72460ca1d2ca1223e124886e84ef3ccc13b822527e6155409187f1a5ca118a3cec9df1a2509de01282b51df209dc21188c0878f34244fd87f0824310e4304402582be1d9c245812108c21b1c36682b50ad624840c983c70f8600920dad1ad1241048636386cd0db2057c3b385550aba15ac48989f5036a099435c85c502424fcc07f86ed1d260c0c7ec800f0c8e13044b0412182be06d436c82b50d8e1d9c36682650b8a122ca10800d0032130409086092b610486a10800d26b2060407e86c70d9a15ac13286b90aaa244c3b3848b003a1e1c1ed812108c604944c988a10f3a564c43f888f13dd06d64fa815f0db2155436686c70ad6157400e8363036a064c35c86c70d9a0ad40b48121143a285c50a41b58ad60ad4240848704060f1c0da49f582be155436386cd02463ccc2b589d59226118a4d5c27711811fc64fa89e081c7121c3f88480804b00740128a29003a004c4d581b513aa0594071415f803a28ac2ad855d02be47141b58a2f146e0d8a517ca2b145e1ff46664a37a78e0f0c519d011058a44ea518c695277528be6668cc51732332404494329457103c1ff8b9c944f283c9804a258b3a5332511c68d0f962886050840c943f02bc68e4a1997322e9c5d08ba50ffa093c7e386052c31285e419840f048e02240578ccd1a1e345c07c83d4942b27d46828d030c0a597a419c833174d284e0578ba6942305c40ba84e72b5e33ca507c61d175528266708467183128169618d1e94071fec3fb8d2093f7115c67a43d582ee0f52419c24f0ffa2e8c5cc8b9f102a2e821eac19907aa20ca4fcc46908ce30724fbc51d0ad527d62078b9e93e74c5468e43858fce0e124f8cce52aa2302a4f6c08f13da0b0415c8dda93df45a466d49ed811e378c15d8e70882310442078ba893d72e042008c5a93d30b1c15c8fe893cf4b1449b49e5850e0ab4226c08f0899278ea7d86bd2b1213924f0d3151a09223e2458097111d261e9a78986812f025c43649df8c2e3452310ccab194e18845fe49dd88ca11b461a49c18c3a27024edc58b22d1275e229846b184d274e245860f005208e40a183f482531574323406b80d608b40f2812893a32e4c2008c98939b100464b4937894e24da4e5cc9918f632dc3ae8cae938318a460149b7990232146468c6f225e322a4dac0eb238925ce2ef93170c0523362038411018d121632390ed0c810d66344889e862b122411c42ff96de2e5c2998b90859b0db40a085c285171bc438642898c1a183c4d441dd81d63ffa0c3c70d0cea16743c4416f8dda0bfa090c77102de0f448a540ed8946077206dc6ed06d1035681982c722b50076090801d0ece122c2ad8555059a03ac18386c70d9a03b40c38123024a4f9413e9191090a26dc06a80db03ca181c4c9860f036a283a0c3c30704fe4442076c01d024215ac366855b059a0c1c13386ed04063a4c17f956d06060a9c00780ed013625cc486401d803a061c09182cd060e09f49f285550ab6049409086c701d6464418a89b70c0e4fcc14587870f0a12140fa81e503f6595c4c988cd0b8e35ac4da8d3b1b26369c65284fb0512147c1ac428b803a061c09182cd060e09f49f285550ab6049409086c701d6464418a89b70c0e324c145401d859a061c183827d0242156c13394d9138200744e584330dda080c74949cb81d6324c195d1bb222e0cac8e4401d860e5364166855b01d600742198c93238927061838187062e4f9409180eb2c9926de6e9941b0459061e1668186865b03ac7048edd065a39b24d6c86d12df1b146c5495389160bfc30d86ed1359061624581848f7b2e142058b94830b06143de930c91a70bfc17e8677260d048646982cd024123b64a980eb29ae427a469c96f257e234c2164437886e264a469c2cd0ab636f49f2811d01d60c1ca6c83171c0a0d8c9dd88ed0d46126e211964d23250c5e05a8267023a04942ad855509360c5c180800d0cfe138a303c0eb11a6466430384eb2ca50c560758ea71dba0c5473645f78bee170a4d4c6bb0ee525ce23f8fdf05fd25be166830726865412475d6ab05fd148e14e8b7e862f02d4a63896f11d50b3618b8973062e156c2aa82cd12a64b949b5852301d626a2291c0eb0a4641c4290906a8a4703ac197852323cd26a6833832f23bd0b3616680eb23a1135686383bf23ad0c5e16680eb23220c5c2aa93e525ca13544d1d1ed0656447a26ad1d5239e14848e6432989aa2f842018bc6862f0b34486421b81d6469410d8329062e442a10dc0eb0435265e07591bb20c60ca488b490d81d6243488c9065065a4752166c6db05990c6e6e58dc51b4a55bc6a842cd86360b344b9c049060e1b4496a460781d6446a166c2cd0859135620084131b2d03ee98b82b2809b098c02684d502c203ec7ec431b859a03ac8ca91ed063641b2166c607059a03fca26841c859b181c07f944d0da20b3436e80eb26fa47242aa92f525ca46f429091c0859b181c1b18973059a4afa4b9c60701fe51341b1937d059e1a7a4aac69b246d181e1838955298e10eca6c86071352264c1b483e50839255630383072d3e4afa497d41117e5181e49792bf125e099c0758307016a531c21a895505a6181c82f937d2389255636586d105ba53d413394c708761714092899307d6265a497c6d1060e220477c82cf050a) (q (ReplayFast.packedGroup 6 0xda43b88d0081fb0a7c1b14025803a01ac04080d3025a1b742ae802501fa05340af868f030a1b443d4810f0142471491d83690e9a0d5403986e3089e1f3c3e58665244e1a6437d893510be221c215837922760d2c16c93c720222a3c2758881245e48c418b852920fd061605083690e9a26a43888073089e1f2a0afc193145a292c22782f8825b034c0358025003a2e0463587fb025a316c2aa855b18c2317c056877f21e104b600e80251702034c635824702ea0c2cb05894d128e20ec44b81952a8a0e8c62c411baac64222069c025003a1b6c5c080d308123162069c55d0102009400e86db13fe31a498a844f1445024e23080068103024c1b18025003a034c0408d9f053e4da2040c0d301260d8c07f855d27e601ac012801d01020a7c5c08c6d18d631a46c8861d04a2090c4388c5d0ea6046a040c09301a60d8c2ae834b00d6009400e810f07864f1c2ad814d01fa471491d901122760de4040869b10ad046e0c28c6481fb2e7c3d28d0481a7024c2ae87d5004a007406986db0d9a1b1c5c08c6d18d215542008c6118b61d9c12c40d3812615749f987d5004a007436d86cd18da141c22b8c5d05f60d62056c6c50d7a547426f40938aba007403586730126038c2aa80ad0f72034a071c0e3174d034e06982491406104c055896f2a39034e5cc8a0f17421d5c501824f01a5038e2098d1c812715543dc80930d8a007405684990ce6280c0718d1d1a0a343c3bf946281c7007424c82470ce6024c07186d10d7e099498a84cb095d038e012801d18da31a46c894210412115c12880fd00da139c62e40938126155405683c50f7201ac08785a705ba5474365936b09be45ec8e29011245e489c01984eb0235024e00e87b9015a155424c848b0ce608940938123023e024c2d340ad8ce61ee40358025003a043c6cf814d0aaa02b436586d1069a535450180e3025a3474677936b1d3e2592096ca03048e057c0718ccd1a3a341468f8cef1a1e1d5492881d52c16194c380894709d6248c3d5922a81c71e9409693b9163633cc3a6861d0b8a038a0afca0302be333468e8cef1a1e4944a2f944882bf1e94a2c812d02be24549dc88e7289233aa1a6cd9f00ea049c08f8a03048e0f8c1a68d1d03aa33ba1a6c539262907261a681c8829b367c0a68ba68f7319cc012801d0dba2e046368c6b06123162096cccf1a42554409647a59a0e4ee467447579b1620ca055cd07199e347468888151a31024e2578093015519ce012801d0ce6099436d86bf27121b3463687670aaa31842ae8c6904b315ac2e286b918ba096463346f7824e047c11c46738db21b6c2aa85a7804a0074630806b18da1fdc5c0824718ae317c087855d18d22054632951d18b61004056453994224baa0d7c35506d101ae03582d1035d0f1e4fc83c68a131c9c73a82108a0f00740128c69041231b2035c55d035e1b6c20e848b0a0e0b5c1b183f7003a155403581930d1e0da43e587cf0e9a1dac1ef94cd0b7218cc31f8a1916f601cc5048ed32552031a039c36713e501ae1fb81af0a0e1b6c20e848b003a113c4f985390d1e0da43a6806b16f62012035c5550916141c0d786cb0dba0b6c1b1825108f601ac4a98073206e14247ec4539a62a2912284c48b0da21a3c1b4877112b602ec31b952303fd141e2ae81af0db61b44365836307ee00742aa84af093202ac1249315089e064c265d2a90e9a171466a449f8296169a0d7c423035e1064245801d004a27fc146c7850d9a1b1c21741af804a00746368c5907ee1574234931518d104b6a2c891511ce24641b08a03049219345248a4d19e234446908175286603e46c08fc70c3a090c24f88132c8201ec284812d035d05365ce960d175102ae6668d1f1a1e338439382470f7202aca0987db116a5574b3d40e384924f2c48c894901c633cc6908a032a7d038e12493cb0fea090c48c894919f254fc67340d3898e3a1a056cc5713fa28045c08c5b18da31a46308c5f02ea1fd4326824928e603e4380875d0c3a559424f8915122e3194743807b0102239c40988e109d6132c7e38d81033a04b46338503015a141c40587ff100e207406981c50342510c3d28c5c81a7204406994af0a721d5c37b883e812712bc3fd84990126024403a9429029a05c40a5823901c6064c146867303760f1c67d8c5326011ee623487b8895f031c690846913e512665cd8bab174e11a451343e387c605d467795ab19e50f8e0cc83611162280ca9d8a0509310f1e4f88ce084ef1c9c66b415f999a333cb068cc4804f009c25782c505863f9205fc0bf0a2d0096012855b04ee0f1c0af848b056a007442989df024a09f46de93bb0d7e1a8c4fd82af27e63a4c20883e30aa127ee00687d32b264f4c3e843e387c627d651991c490a709dc15a885304fa2302429c02504ee15542ad89f513f6118a24dd49d1e6636f44e343c7856a00942ad855504ee057c245801d0822277c08e827d27ca23049dd86c50d460f1c9f982a70d5a126c2118a32878f009415a855b02be09dc2ae8dbd13be09f49f288c10aaa1b149a48125023a0074208848b284200340c08853282e564c9e984e702ce0f1c2118cfb1d1a46fa4efc2b5004a156c6de855504ee27ec4ef96a708c527ee15a936d0d4a4eec46049df804a156c13b82b50aaa277c23189f5856a36f428c800f26b223024efcdbd2842) (ReplayFast.packedGroup 6 0x37c06186cb021e4fcca7685890566113c0ce8055073a2f2cb258b74873b48ec9139011227648bc34d84eb2be90e5e09183638aaa009c36e807f056a0adc0878363059e4dac9be846320fe48ec8e292e5151e1e448cf436386b2155415b80270dba1b44365802505ba0d241a192e508c6130400682b327f20e1c2414359804a009c16c83430aaa3ccc3f842518bca176a08fd13b1c62489a03fc6db004f047c4a5807f0d8e1b341cb811f27121b3436c80250aaa0adc1ac825101ba3cbc96c83632b72132c01393c319250d8e012807f04a2047c36686c701ba4b6436c83591e5e037c9c48555056e049408e8c93135631fc1b193c3076a0ecc1ce83c3814210ba1cec7ef0f060f3c87f43638db212646e9862704b109461ac807f023e4e2436686c70db200942aa82b72bb608d4346825108c21034649868707861d940d681bf07220a2cb26935b133a31fc35a83b7073a485a1acc123004a15547998ec505171fc41a1411f80fe047c1ac828b004a037c24693f327f20d8c19d855b024a4b2c35f94532776006435187a313350a2e9c4842b06b2047c2aa82b70516009406e801d021e13a436792d92c2645ec91d90112276015c34d95f48857048c08f435980fe1b1c3668359072f12343ea867312410d669c48025023e037436692d9056e047c0919613056e009403f85550db2020436686c7023e037406f8125023a09441ac949908c2027c12c43598d8e1b3436c808104a21a1c3468f2f0fde1e0c9cf8499035a1f2c3008391089e0f3c98089c884a3248400394be8103020450d411f8ab6047c15b82510ab6047c6de802500fe0adc51f936b0d4a13041a48343001e0a8e23c8304823f17dc2ad8235004a01fcaed8555056e1b1c366868d081a24840d686730cae4e243ab936b27de4ca4b0984a90eb901fe03f811f129501fe08f807f056e0a8a15dd17b238a0afc80842a38aaa156c145cdbd2692169a0e5c1430471047e012807f01be1b1c366811f091a0d8c33992cb28a60aec4c2411f8a0e01fc0928359023e155401286d91e5e1b3436380df056e324c4e882a30326072c14587830b8a06ac050840d0d72191c0b3428b83261b6479786cd0f12283414587610e1a4d4c17a81ab02ce2df41cb912918fd072e5bd86cd0d8e030c97293511226072c0d5898314421fd428194bf093227049f4891711c221cc29a42a38a0e047c265810f003a0adc03f802501be155408f8359024a141c19e82a306761b34363828b0f061892145c789141a0a2a151c44f0db23cbc36686c70186140c489898308560a8c206442b93a21fd45bd86d9192652fc24c964d278627049f48915122e239c47085350856216444283791b02100664a84011715141e012807f01be1554092811f06b2141c24c93890db23cbc649899d2c99141e04782c1057a377224cc6c70db206fc6e9822d0eca006c13a411f80fe009436680dd25b20d649c4807f004a037c15b96130a0e0d0408f82f50931141e2aa86cd0d8e1b64012807f01ba035c06f82b7089e169c281934912261a2c4c189c10a0e1dfc98a89ca8eff1d943068f2b1e260da2283cc75194e328c4278bfc86b3048c03f411f8d9a064c1ac818703563c0203fc025023e08d42ad807f0a0e4dac35284c106920d0c9dd86e1001e0d8c75c85628a0f01fc4a5875684a328c41b1407f8d9a1b1c012811f2bb6156c2aa8235056e061c339807f078609443f8834487874e2434395db26d64fbc2609329068604cc00882f5072e230443f8c7e84a315543f8811f0ab60adc03f8c93004a576c11a81870ce61b343638555261640dc1a192d926b6141c006800f0f9a374c241968b2c9a09440ff83c313aa0da21e1d3890fce1e0c37885170c6a17bc8b4899d078501fe15b80250ab61dfc1a4834526d601fa3bfc2b7004a047caed8235030e19cc9c486870d9a1b1c2ad8555206e1d5c9b593ef09824ca4b0983430266004417a8397090609440ff86350ebb21fc4db4757856e28fa339c02505e64fca17cc9cd1719047e17c85f7023e252a312c5c50905178e050859c823f3b1408f43c3996632b464b875d18ed049e20783ff1791047e7998555004a0d0c97289610d9a1b1caed82b7023e192c2f182d4823f3ccc2aa802506864b9408f812712c20f0c1b18477130e07e431286730dda3af41b446738db23b52312c6d90fde1d944f345f79e663b1415b8025068601fe03f907c8b4f1a5491d923125ea57ba29cc5292461141e48492d889cf2ff42378caa8997281c1fc8a0a837b007c0de8dee895f40342979014893306ac90e449193022e5a1f1c75306ad0d561aa8ead08ce358a1aacead18790d3631286291b8d0c8e76990e522820e9c8fe4317abbe413217cc0251d8a0d2215dc01b13250ade40c841884b3030c79780a682e705cc4b842498c1a176a121c0a1126d08960dd80290c8e0c8a0eac65d018e21c44df4195a8564c020c2c1930d1a1e1c3e540bd817a0c120afc2b7200245c415d9120829b16fc0a08e60825b17dc2e340d3985211bc6b940818326113c9c289a680e7148429492711e5e4292035ceb90685009600e80d30236034c040806b003a04b436e8025091615542ae80ad01fa1d5c0a680732b5202ae347836880e71d343b891c5048e01cc24880ab1636343c3bf8d16829b122c36e8a351a0e3674682868f10de)))) (q (q (ReplayFast.packedGroup 6 0x4fe433993932d4e06ec0d5864724b6493c2929258821f156c087416787e256a4307410f804a00d406f833b27e60cf4227835501ae0374061801b002a009c24586851e5e183c2aa8993033a108c18686a316f602b498683f10fce1a54087835928ce0d8a087c167021d0d8e5bd8359285a1874207897e86b3211c9e5891912060d64b2693c3058630046028bff0b9a2dba1acc8ff0e5e2ff21aac12300690d4e24583690ede099caec819286370dd413283ec851717fc2fe85a90c9500d601a8027002a006c985855b061a1a9c352828a861b2714370428b8aaa0a2c0124035802a156c6de85550619006e18d8035004e122c3b3802501be047406b826901ba183c09282390286197c00d83688637009c01a876704d20054245802506d213bc44f86750dda0d0c47e93b285d70d0c1528304806b155401a419585863ffa01ac55b004e0c6c01a8123004a035c13480dd0c1e122c05682eb07d206544c9431b802a009c01280350ab60c6c985826906aa0d4c9dd43559b7a0fcc3b783538d4a1a9c145431b8ab6005424d430d9e6652744e342a5868610d41a44225996a104c5c641d59d8a361a0cad03b06d1059e2079662821f32f42098b9281fb2334026c57b190500d621180158aaa1b740138025021e037406b80350326183c06f8015082e0fdc07e819502ce1b4416882d70d1e0fd41a087cb0f9e1d343b5876f0e8e18042dc82f50c66013476981d506a9013606f804c82cf009c00a8417032a043c16d802501ba035c01a81930c1e037c2458f2f0d960b4416b886d07ea0d0426f876b25ca578c3a18125023a264c35581bb044a0c7c0b34195804e009408780dd01ae00d40c9860f002a122c16b8341132610fc76140358aaa0054087802505b61b7419e844f004e037c5bd80dd082e0fdc2458125023a0f3c0ca82a5135a3cbc36882d1037e578c01a887f0b3a1f0c3a387c706d216fc3a681410cbe4c544028af6806b037c5bd80c7006a276454095c7136100d608e812501ae03744e9874d00690a96012819508f20054087802709160f747618992832b009c2458025021e037400a812501be04741e786dd067a0cec227841707ee120c15289ad1366191c79786d1029a02a40ca42a589160f7421b4195832a21fc0638c311afe36341478bc283931fcc37e410f804a576c2ad8027002a105c1fb80fd09161b2c36882d105b60b5c1a18555021e0f7c277874b06d1043e1a4844f06864b9498590372bb6122c1fa874d0fce1dbc17a846327de03e4994804d08fa1d0c43f80c7262a0d9c5e1404d96f64c544028dcb18aa184c18d4035900a031a00ac0350246005200ed5a90d05005636d8555004e00d401280dd01ae5354307804d06a61b4436586030dba3cbc06f80fd056a122c00e810f015a362c17582a5059e197c186833b25ca0bd40b68125023a264c0a08d2d028600520b6d22f202201641ce401596f6059c2df86010392031caee87fb08262eec5d68bc3002a2efa0b3d4cd0c8645a43e8887f02da059a186c02501ba035c30783410916049408e89931a5a52ec9a8895b07e10bae01280dd01ae183c24595e307da197c0a18992809b122c3db8992806b013401a41c9881610245e98bef17e62ed48978be6809b1b740128ec50da20d0ca7085550fe100d636d85552616009436e802701fa122c05686d11b1601340e482cf06860d24972844f08c613040078eb906d21d341f48035056f41fc124c539247503e62ff85a9114d00d601a80c72bba1fec2098bbb175a2f0c07c8bbe806b00d4205892f17e62f9c5f08beb176a124c07cc70101f21bfa01ac67d12a225ac1cd8034839302b46c595db09160fb41f982dd0e361dbc9b581c908c61bbc1a282490e86171c2e185ef05d9092623c931d07f507262c5874722d228fc23186ef068a113c03f80ff9af2031c6ad8bbc80ff102c2048be8809b4ca402682cf0515013698583ed05ba04ec13c804d02d501562048be0804f01fc9be8025056e03fc124802703921b747978055061a535434787cb0f9e0b7419c86cb1e4e155403f801d05d6137c2568603299a1bc4319935085d7043c8e29011245e45ec175919e80ab009c1678027056e092436894d503921a3c35f8287011e009407f80dd01be1b742aa807f003a049408e83cf06d201543b9871109de17944dc84f5046b21fc44e8bbc80ab047435f8287011e1b1406b80dd056a043c30685df0cc60acc02a839c81ff092415b802700fe072401286dd26fa08d4a6a868f0da21ea415a8363059e0d2423c865706b24fbc26093290b22003401588f901fe198c2ce85e5247a21fc91a8e2922750d6615b835886c7009c36e8249056e0b749b5835980fe4df451f424982460d620e4c027004a0d8c03f82b5056e007408781c9067a0ce4167937d014248ec8e2919f243a268454786e7247a0de4441869683930adc013839729aa00941b181c90dba3cbc36886cb00fe0ad400e810f05ba09243b48555023a198c36282b300aa4df41ce424981ba035c124948b00e253dc32f80ff0b0a198a0e4c0270dba00941b18f2f00fe0ad415b801d021e10ac19c82cf26fa48ec8e2922722f6467c0e48521245e24cc918442b804e1b7403f82b7072e0d8c16e805f0aaa10ac972937d0b4d10ae1b1801d056e009c15a807f0dba0094797839705ba049405080dd01ae) (ReplayFast.packedGroup 6 0xb241a643ff821250821f9c5630c050c5618a961281a31dbc1f940cd81a2033458943efa8d6180a1dbc5c30b8e173c79542918d7e130a13fc76f07dd09b6ad8938884d71bb420640df9b1609b206ac3b707fe037c13f826b13ea0edc1ff80df002a03546358c5918d22e0459484f7052221bc8788c5a84ff1a5413f913a87ff0e5c1dbc6d901a90e7e20484d48737101c20783ff176d0d367ff82c7223d0c564f48564852b508400c8cc284db4b24a29968a83bb1e0c217859d111903562b4839701d60c540ee829503ba035430083b7081226d20eec31501d6077400a834c83bb0e7c0b48315136a0354136857b11b6077485c82c1269616b42db910707364f0a14acb85002a0a5459043b7876e2e4a21ac6a90b6a12f21cfc8e901aa028400a8021073e103438987c111190ede0758465277d0e6e1a7805e862b01344da40d581aa0e6c06f8314873703541cbc49313690d3e97f92c90bae1764361945281ab0d3c06a8314869f26d406ac0d5069e23a400a8397115206560ca8fda872f00844f686c707361c4c346839711190e6e4f6840c869f013400a834f18b22e1459080eb05290d3e00a80a101aa23a41db88a91fb60eb41d9839b069d0ede06a8783002a008405088e901d610245c9839f0d8e024c5c68b970c3247aa1cfc0a10d8e0e5e099842c869f10342ce90171f8a402421c88bc81ab157406a8492869b5a947ff4295810a3ffa0eed035076a0edc7ed8ff11f8903562ae8015141a043c0b487c9069a0a5406a81dd058e5a948ae91590f5e35ca14ac0eb191a2c846488c83170a1fd4042834f052a3f6a1a6ca0d0f9200541cb810f02d21204075849b25f210d41a683b5073e44522b2c5651fb515ee6e69141076245722b7c92722690e5e1cb855d802a26d42ae4397872e124a0e5c1cb07290e5e1cb8569821e0c5600a855c821f0c54203810e872f0e5c13e8569065703ac195456981d652fc506839704fa0054174856b0f76324c894897918fe021c7ff439782d200542b48397092515a64cb855d915240421cbca0d121a22a4808856b072d156e234846718951556a568da11ae514e649f8d1286ab089c1aa41e983e607a411c453583de079411c4499893242ba0e5c13f0395141e35c83688a074c5464644d587f22e1a268c4930d29132e0b5836d81420db21c8cf5f0d0e0dfa18acb9b081e31620a1c143027e0c541c8449b8936445c86283bf239512b6433851a89530d0c66d43bb87720eea24fc52f20dd054e3778152886b444421a890c87770e9c8d841538776054a24dc8df215e0ed48664499877a4492087c40917010136026857b021d124e466945b0f7911362b5897c887f0bbc241443789aa4462218c13b2c7d10ae2c085c2884b0a941ca40a5893e029220bc2210a95104614d81ae87c3103c1ff8bce87770eeca409070879f244c1b443bb8a420eea0e7d0a5039e43ea1ddc52920cd0e768ed906d0a5e47b2154c2f305510e5e51589ea81db3094224950e81471c2409780a30dce03b21c3c593253d0be60968432824f049c17c4379a72619ba154c2a90c050dd62e385c30c5a163a1b3c59113b50d8e00a924486b34524297915a86ab087c0fe434d8b962372131cc0f08ca275a0ead4a90e490706a54868e837752a433141b981d60de20dac33912cd06762f785a90cee146c00f86790b19061e143844c830312342f6417da18a46f488b870b239505ce1bb80ae82cf318c1bb8b36829b50ac1a68c4c828b2334112412987720eec871411d81d6268c8e840df88224da206ed27124ea168c87540d7802a00842124095807e53bc04a4035979a00d205ec5c30b8e18d42c74081802a027201acb2506de31da013c377116d009601f80e5001e10c200ac55d006a1b6400a401b83424c4a00ac035004a02f401387670916006c00a86cd023a04a406f80dd01ae3cbc96c816707ee1e1c0c28145043e08bc1f0860f079e02042b5899502be1e642e384d0828b1b343638767091611842b78920825300d436686c7004a02f401387670916576c217411d806a1b3436380270ece122c05e8461002a06d205ec035004e1d9c00d8015004a02f40c0817d023a037406b81230cbe059c132826307ee2304040411d804e02f401a86d9030208bc10f82270ad6005424580252bb64c2ca4e962f06860d2475c86ed0bda061a087c40f177102f601a80270ad6155436686c70db21d9c00d801509160094171856f07ea0fdc3c386b90d8a5a2c05e80df01ba047409293e502524ecc45083cf029a45a443f8172817b00d42aa86d9004e1d9c00d83f505c61b34363856b0ade1ae42e28913002a122c01280bd206e043c241812906924dac4b0410f870e15a4a1040bd89163ccca438e3f0dee07544c38348806b156c0138025006a037406b810f0326183c00d80150916264c0ce8145061a02f435181ac828b00d4013848b004a037406b81930c1e264c08e80df003600549f993930cde1ab40dd81451e5e0c3435195e50fa1067601a80270916009406e80d7021e064c3078993024a047406f801b002a06741aa81b90382197c3238423012e122c18f8f2f061a1a8c34a85bd119a189c41a822486ab006c0138015033a009401a810f0916037406b81930c1e264c05ecdbd061a02f43538340833b00d4013848b004a037406b810f0326183c4c9855501be)) (q (ReplayFast.packedGroup 6 0xa461548291050a4eac15ec0eb07390a160048f27050a0b7215dc1f7285d0ae616e8008855328fc15481a8855b48641cb855485530a4400a8569202245ec913923b0576471416e8339151e1484918855f0a76151491784eb0e6a1362069c55b01a506a651f800903520b7206dd4d901b63a4a0d4c049002a489c91d80e7016e06a2148c6dd0011088e0578b3c82db088c204816c809f013c148852d0a5e48fa148d0830a564202135c7cb0f4659e2111c0c708262f0a0b6c40b17e505660ac8f150a423c2209fc015004217143f393fc82671cdc39f8602824f170c2e883b6803b038406c801c80a317ac072404fa45648a4298907a8013013c004403186ba0e6a004c0310d8e1b3400a8021021e0024143808f055a07740188015004204fc0048287011e043c36382ad0b3a19d433082910f06227c36681330cd20a5411082a8801305b4004813f00a200c436c80150042043c11187890ece1c3464981270aa61ecc0df84b3057a1004b269261099222fc59342238012014401886c70d9a0054010839b091607720b6c0512a3a0e6a004c13f00a200c40b68669043e00241cd416d827e00c436686c700a20054010810f05aa1ecc24386870c5a04cca5f86670aa616143c487670db206fc997804d065a402c26a82f7285e4d6c15c839e826704fc31c8015004200c436686c7265e043c3c1889f090602842b281330a460d12028c16d009f04fc01886d9021e4fbc36c8f2f0d9a130402883490686013c00886c7002a008499782d50d0e154c17a86ef0dda10bc2238669043a088c07c826b0a19111e31c8482885f1d9438285af0f1105b601886c70d9a04fc00a8021021e05b4143808f055a1e0c330859d113e10bc148844705520884117866905c61cf41a18dd10681111e018816d002a008408786c7055a1e0c44f8287011e1984148859d052a19d20b6c4df027e154c01886d9088e06fc27a4027804e05b2223c5530d8e1b3436c801500421d9438287890e2a19d428384470b6e1ae433482230819141e3b2968b2a9208c428345b789c6111c00680170bde18c4072907c89bf04fc997855300621b1c36c801509ea137c27187650ef6005ca77851720f913d609f855300621b6427a45698d2a04fc2ab85530dc24eec35e84f5802a043c18382bb238a4044913922f09d613d40b6856906bd09463cf86030d2609422d6c5e50b0d130e2ce96d2891b1bbc1a142a9802a008415492ba826704cc39d95ea869b0054a7784e485931dbc160c5a301c90afe17a860285770d3415d413f821e00c4363848d057e0d34018813f141a15ac1cf413f80621e0c05086cd002a0084363813303ba227c1af82d505820d74004813f19850b0615f834d073d0af616082bd05923f9a160cff9058245b215fc0310d8e043c15f848d89860ab600a8021141a1e242b5870d091a0ab2261c287011e005401086d90f0619842ce889f052219d414a8b550abd0afe01886cd0db20054010810f0142404491d82bf05064bd483f83430a52130c3779230857f471491d801500421b1c91385ad0f121c343d982be8b5b028400a80210b3a16b433a42bf802a1b648bd82bf02da13ac91785ad0f121d9426f8545035116b6050878310ce06a6290923082db3c645914031892616dc5188031050616b2018c5b7021e0c1c18a80a1238a1a54808923b22f644ec370803100ae1a6c35786bd03520d2c547816d25ea158c83f83490b7e3ae20b6c16d238916fe29480c1246105b6087830706de05b22dbc49309d2005408783070a9e13f42d684f5a44e48ec0ca913b1c6213d451f45ad8a4628fa2d3d1b923d9168e05b82f70de10d364ce834c89eb1484295923124724d4418c85ef09e915a69aa8a3e8a4701249d944a59366191a248c1610cdd12361798290890f12941cd444789be5a24382439b87360e7a1f0c92d04e50e5e00a8021091217143f380d709de111a14ec29d0a4611545ea4153a65e03a2087c0d5002a0f84352839702a622a49f293ef0982003c0878ff5202a3ea458f85310a52404c807862d0e410f8606a8553002a0e5c0a988a9021e403480a852f0a4214ac7d4900f202603a43189350872f155c06a432d817602fc28b80170c79099e7d380451ff9054e2d180d5072e03ac0a9936d0d4a3cbc486869f22220cb41338789141a1d8c3b287671926154c00a84df27de4ca4260932f020200342268315080203345c784c920d1099e133826b0cca4ffc24387c30ad10cae0808b8482a703542d1839701d600542a986cd0d8e0084195858b07c21e243b087650ece1a2426f81531fe24d64080965700220dd409391bf17b1054e075815322210f860b49111065a1592195c3970d8e03542a985a301d60cac2468789141a1d943b387cb09be324c8cc86f907c21242246c01500421b1c36687830b8a169c13e935911da003c2b2848d05f9169e48683c929b215921cfc39f18fd168e36c83968b170054a6d45858b860dd4a97831e8b031bb43d3457b8ba62572197c1f701d10cae075832b2376472413e832f20c50f2e07983ca8ae321e42a545698ac6001a2b2c2670265157600a855e89ab1f9c3b080d689871b34363870d02661e2221cc6bd133d0ae67a582b9058e15c47d2413382660772203c8a91ffd097e12f8854869b47147ff82c122dd04068e28101219106564fa819513ea) (q (ReplayFast.packedGroup 6 0xbde19682f685773cec5fb423fa85e0aec9ff41d9847e032c0ec468b8c721f4232dc6290c2231120e7c65b28ee073a32dd0e52116074492c4615acae447c86491ef077e1852312c6a50981187e29292648c1b4c04682456f8c3e15ba05ec5c71276183405e444189de11041b4417b9b2a2f6c0bd8bc6853b0a744ad41ed83da4522235c65b09c90b167a582c508d5104620883ef88ce0fba235cfb10c49116634e927a8897112c22c846b17ed1a26354841486af347467083571831138627084908d0b14ac49e40bf8bea02fa17cc78705f115be2b78d1a8d07149c9494673854a386c175466f9a0618446844149845e05241fc466385ea0d0232fc5c501a9179e0fb9616893f47c424f91dc86d7179c1b5431f863e54bc2c7465596622cfc3aa863d960a2cf44388b3e8adb408c2b6901c8c4b408c80e85291f59186607595848c2f03a40f888ee87430e84861416b85d205aa1ddd0c7077644622c2c5850f7518568ed895f223d182e07595328c0b03acada45f98d6217e22ffc93f19c111c695d898b06bd1166238845917f512962528482808b011481745fd8c9a19443298dc082d7011c0b545f7889206aa2f6c50105b910ae215864a85ef0bdc8ed45eb814226e22f3c3771cb50dae590836b168508de11b8d790c46363211bc6170c3a35f205cc35b017108ae11582368b0353bc2c045df88ca33ea2e9c5b92b0d09a613488e48b9b005401041b184ca06c2039c52500e510f621e8eca81f31ae407c45cb8c2a20aa11bc21d046d16fe05b88508a13102c284446b88b631721e3c3c708d627722dbc16302c200a2235c46b078d15be3098c1888bf175411c444b97f2316422f8c80870f357444042c985920e1c6bc43bd8846043a1dac287011e112a1d8c5b7018d0eb63028bf0825304a41d683b1120e42ca1d8c3b1075e42ea094c56f025244fc1de90b0875b0ecc1d683b521cd16de2098bac8b47168c2f3958d2171168e87288ab22810a86150866e8b330b6c1b14595802254322c2c489071d16060108f810de915a603396088ab7402490084eb24091556a8f83308a1b16f4286858e89c35a0c083810b09c110864c884208a770284219450dac02171a283c991083913d6a10800d27650e8e6ae950e859b0b3492e90ff0746485a26fc3dd29f50b3616683bd075647f2166d0d7074a439205ec2cd0179136600792d889ab30140658b2a89934d5c85544aba1f61c2c95140cfa282033c921449196aa30947aa448782c61242228c0d901c200a2221d1db1c62447a09cc3a30776445209bd617026e04e44c944119abe1154614440380be4bfca7b44019a52114469b43dd96aa1b141af42759b1e0c9c20e41fd845208840fe41cb87ba0f7c0e5827504710fe6082884287df114461d43978d26176a0f6d1570b3245720f1c1ed03c608e21c9c4570479072e11c844303950afe15f8f92870f18146bb437588d211446d142bf86ea167c15f4375870e49d219ecbd9194a020c5b043398fce06ba164c6170c16361208ac0cb0229050e0a18392857f165493642bd850e023c0f881e70fa60ae60f881e70ca90ab60638ce119a64ee45cd42a98d7217fa135c26b08160fe46cc429d8a221dba142c7f9228e1fe43bb426b818e100c6aa413b89560afc09d41bf8a9208b20dec2810f9506a60178239045a0414014415981d6560a09dc4ab07dd035609d8608815b2fa42058bbc803b25b43d840098552035400a801d02b2154c2ab800906ba4df4b0780ad076d056600e8a3e82a70284512413f8496582a00ec1a901aa005401082b90d4e0cf4024833902a60024365937d0aa604fc1cb801d27fe18c49a8895a82a706a415c833900920cf4353815301aa00242a986dd02b206fc8089227247602849178521144a13ac918923d04d636ba0acc5530d961b7400a8021037a094c06c93ff03ce18c49a88159070a08b4a4541bd8aa61b2c36e801500420a74a7781bd01c909e600a802112e906f66e9868f0b4610420d4c0d5002a06a414280090dba154c0de80ad073a03ac9d582c925f506f615e8d9e836b1a3c3e4415381aa155c2a9815300124df4056835d036a10020a9c1b502a603542a9804f20fa18b431d863925ca1454b3c8517068a0d0c343801f27c64dec24181bd2a3a0dd20dac15301aa154c00a8021055a002436886cb05ba0cf413c81b526fa04fc1cb863b01b20074307895b07da4d3c98e86b0872f122c0108f8101ca18244b442ad82a6035400a80090da21b2c16e833d04f206d4243932f053b155c00a80e5016e48641cb82ad162e0a740429010890f0054010863912e9054e06a855300121b4416e8153090e0e74075811a891f03acab04487809e41f43168e430a2d054e06a801502a511062208580888f1d8c26a442f802a008444f8608873f219c9a040d581aa0aa636d800881ab0e7c27482a901aa10049be80ad0a8a118a200c0152c1e0edeb2682c9a016266429782f681ab0e7c27482a901aa002416e937d2a3a3c9c00a8021067a0ce41db801d0abe256c2a282c8876f1b2c274834d05935934247831c827f0054010813f0b8a1f9c164439f855200241aec6dd00ab577402a80c6852302c44de40d58552046c06a86cb1e4e0b7414884e9055203acb2692d526fa0034a8e84e4865b0cb40888fc50b4a40d2196c977207d0bde80f81112121) (ReplayFast.packedGroup 6 0x93c5b2862d2cea1cca127c5410e4e11a4205805b2ae61e3430881c904824cbc58c42118f524cbc3618b1916ca196c120878d0391016e2a0824f03b24dfc20585f10c3a2dac234872704220f4c2e488b50d3a2d9448e955716c2016cabb832c80b715f49bf865d0a821804a4d8b5d07fa016c5ac461d8be2102c0ac80072a862c622f8c40b02b20dbc2f88d45000e550c61045f1842222d448e955a8a8358b45a7405ba6fe55cc127805b169e102c39394b107a6172445a869d16ca2474aab8bc516c1016e1b7962d08161c9c23483d30b92016c34e8d3f178a34ea0ecc6db004d068e07981a30a0a076442088e7120a15043ee893880a3011c0fa80508bd302642c240cd819a008c0658b1c8bb7176c2ec86c109c5059e0758166822f523c08b42a386920a8c1a145df8b2245a42c6d4e90bde1a1c05d858d1dfa05022dfd33f0dc910ce219810e8b775824a78806100c624ea047c287011e53bc034806d12750e3636e838d05b10816102802287e308bc1f8898a8b4b508400442aba5760aac36582b281f753dc07d43ad8c3a0eb22b8d4ef284111b635384d12d91117e2dd868886d700541b54453802a2d4a1cbc5df072e33942298d66872f1ea42368cd48463117c1b441af872e08c40d7414389de050a185c0c719c20c2c66e455f85061a9c76284988ab30f7c2c245558b7a4ca42e044d18dba4dac16c43398672175a253c5a50f250b1e16383b312c512669dd8008886f0b4c1b1442185ae4eca1f9c5ef184908ae3138061001a08ac0f584a6837f07bc0df85348763005458f4345886e222c24c431b895a007c32242b1a6fa1b6c1cd42658f2e515a056c3b1081610245da407f815a01fc20980c684b3489c91d852b247108061ad8340814f569ca3d40938d36394a045c7c10b3a0fca003c47d0326022c33d87cf0f9618fc00394e712860d22003c47d0326022c33d87cf0c7e1f2c36786dd0db2024c478847d032610840034093812611f40c9808b0cf61f2c36786c90dba1b6405386030e2e4ecc2919403001a0d5421181fd86360ac400440a788fa064c045867b0f961f3c31f86d911e1024e23e8193011619ec3e787cb0dba07dc9f3834881170054a04855f04b211f4100863f27de024c35382d901165b240fe408b88fa0964100863f27de024c04586a7268a1b846de86bd0a963aa49a0834481171a9c0c986db0d1a06143e586f52806022c004409388fa0d2412c82010c7e4fbc23e80c3014e09940494439a272148489e426584b2080431f93ef0186029c0f881e701b211f40c9879b0f2e17cc13282390a9620a421c426582163d8a100d34508fa064c3e887cf0ea21a8c14085bf0d7a08042a5425984ca21ac24b84d104b1099623e81930fa21f2c0fb868f04c913460fb863f27de11f41a48497a76a0b6616b82d884b311f40c987cf0d1a09e43e886a30cf64eec12c84970732002224bd32929421d4212ccf3308fa001c0c282db0845001e23e8193000e0d2436e82790d1e07dc12c863f01271bd43e54007802a11f40c984970c7e134400386d90d1a1b1c04e87cb00121e0c049400783260f8433d86c90f962894478848b000d0f8600a83e089a31b342684007832606f40038a250dc2252ca9b85010011125e00a847d03261f443e786a30d1a19ec1f0d3bb07ab027400443c78d360f82198c79b29b90c2e3ba811b111e2e6a15dcb2f19ae021c62c4265a76a0d22131c22f0ae1081e094860a83970dccb0441438396050a0e7c205039e008a0ccc2072936470a0bcc015004205e20c5c2132d41024e143808f04ca024a0bbc2d112ad05ce997855c80472dc40118c1902e6307400a8b150332306c37e817717ee020c36c8c1105761fd41728217031505de0bb81998826008c60c8173078e356a0b9c023183206645fb801502e62c520ccc6db18361bf40118c1928b24c5448c8949111e30540cc830b181906663b8855104c505ce207817282ef1b6c60d402382ee1b7437e8c11002a2c540118c15010a091c2a98c1301e60f520bbc015162a008c60a817717ee103c0cc8c11267a20e441284970aa6304a0ccc015162a2fdc041840f0576091c0118c1502ee06641b088b1093a1fec37f40238662306c3b28015162a091436c8c11010a154c60980230aaa19a410f82212d16131c36285e9103e239ca2485588bd322e42acd0ab1811008e00a8b1506d20c3c14d8c09098e008a2aac5530db21d942aa86c72b3915563c58601002a2c542a98c130ac217c460b85050bd2242c41293470db60aea198c3311822156458a854d18261fec07982550dba2fda198c4e90e0a005458a82bb06de30242aa810702160cc460683a59ba6362a198c4130ff6005458a8245010a05d43aa833122a24bb41d28c0a8aab005458a944d2156303414385548e0b005458a8701848a02143fd84132d22515237fc6d918351bf62048c0a8def0d8c08744c38ff21fd4690409181220d8a206c40d098500c60188492897712ec7dd452da55614b4ab892728deb103451246e7813a043a296c52d0a56429a29fc6bd09ee14fa361c62d0afa1dec33487e72aa51abe1b483df0cad0b6616782d9001109ce01b82728d5b17940d7858e87570eac81340998022006404c46ab80c20432198c3311136551232dc65b1a8a0dbc5b5469d918634f2196cbaf06de2c2a15dc0eb0575))))) (q (q (q (ReplayFast.packedGroup 6 0x86438a8be50596154c10c47159ef24dac38396c711f6217c2ec85d7043e1db433484750dd238cc728803711ee37e426d8e45056a501471a46e9ad8e23ec42f80f71d110f369b588cf1196217c96d96c70a621ba47bf80f708ea396210cc3cd26d6193c3268db91b3624046e58bed04323d6c38a88cf1196217c96d8df92d8e3a1238ac7d909b62592385cc51019600545b647058a523e3a37acf8f0dfa1bd237fcf47033a14a47b446f58dea16449f744db8ca6194426d45b18a5214bc79e44158b62105237ecf8f09fa1bd62978f468dd33a04747819d1d091ade75a86e91e790b0e329864f0c9a34342a98d1a84e70b0c13946618d6e1982342d2db2d81135e329865100b213ac26b45398c0a14e230fc2e901d258ac30845878b0e4e343188f8088cb1a1430f9272814314b4050846288b70e6c171849288af103c5f1440b89fa28fa1bac3751ac2115c6be44099eaa1412200d51306850c2630286db048b1d148b4405d848a017400a86db006909165d88245081234a2122c01516922ec41228309092a22d44138401081634ec04293470aa6351a205c6d900b910060578d4a861300545a48bb1048a0c2445a891d1a52100423384691846353ca0483311a9618049e54309802a2d245d88245093a4cdc3fb8d4b1a9e5024232405d802a2d241258d4d0ff60c2402e8035093a22c41b08bb118ee020c41b945480bb1b7402e43098816353202ecbb11a7600545a4845b1a8e353402e87fb08261c0498f80351a920c24055877125de34ca184cd4d1762353c1848d2888b7154c6a58d4d0dfa1bd422d8cca8dfb3c1469446f58dea11962328c228deb001c37a440b881634a2188cbbd018e0c446aa46f59a5211a46a7446588ce34a222dc4651a51006e22d801a839f24340e743a7874e4dba341d0a70d064a82170c98905c221f487f42e187520b82131cd6b067a3802050c0a104c5022e050808a86670284199458d814216320b7c0a102dd02ee05080ba826f028409b405181420142118c0a104610aae05082aa8bbf02842ef45bb814216ea0dfc0a1037d0ce6050833882f302840bc440d81421032356c0a10d591abe05086ae88d7028423541438142050a220c0a108811b0605089ba8c2f028430b465f8142197a17cc0a105f10c7e050831e83c702840f1442f814210ba06ac0a101a9094605082508b5b02842d6439f81420e7a15cc0a105711ace050893a835302840d441c9814207220eec0a103b91a7605089a4831302840c444ad814212b20f4c0a103d114d60508534879f02841e746918142219a226c0a108990a36050828c8cd70284335444581421112344c0a11329198e05087428cc302844a0465b81421f8232cc0a11241195e05087d2836302840d8464581421c62116c0a1045900be050802e8c3b0284330461b81421962308c0a10c89182605086088bcb02842f24589814216222d2c0a11bbd13be05084ee828302840a044618142118211cc0a10471158e05087990ac516869d98283001a1692021c043013512e62d084b88be34c04634409981420b4c04c86088b9734ac2294433814210ca192c7e706491726263968a8b3b12442ae457d814252a434787c90dba1b442ce857d0ab9167e14f87b3295202ac368876e8afb042c0dd457b8156120a150c2a103a9159635284fd27751506270855c81570284055420581421b2c00a802108c2022a0d9c90d03660812289c0a10ac51416a87854a898b1b344fb44b98b3e43fa245c4eb2bed12264e79625069111e6183810e88ab1b749f74429802a002436c809c84db1afc13643d98b5e1e0203bc7c700ed02f63ad88451082226449186b307b102ee0f880b70bde53a42c680bb0d0e02f21fecc492c1630da1e9c591085245a21c8cca506ee2d821b4c0dd129e1684951431bad5e2c62131c5ef063505be440861b02de098c1b4419389161dc4230408b84f21b44045819286a303ac7a08c5e81371a4404d419d833a16a4262800f00220e42199c1f7026e1d3a196c22b21950b0600392de85373d84492422b814208aa0e4c21f03910a5605084b8820b041428940b980d202e2090c7eb024109d600a8ee4849f395c13a4211858203a20eec6a303b9076e14a938883b30a6c4b941bdaa36195a09cc44f0271064e0c981bc839308bc2bd41898d46159202dc7992c21009e00a80270db6056402d957282b305640c48b19281207245b5418982b20dbc61094090392351209dc6d10d9604ea0acc0270aa6056401081c903b20dbc0c480cb1a7234fc6a286130a0a13440eb8d351d22503443a41d98482009c2a981c916d600840ac84d103ae2d740d0845516be2d1c9bf87fb0a82102cadb832d116a053c0ed41d78da2122423c81ad04f2198c04541c98a82016cab981c903ae07641b781891a7634fc311878d2cf60cb20ecc54103922d840ec937f06a20cb20e4c05b2ae6150423487f7265e075c0e4836f049606246108d3f0196172a0ebc0270e4e1b6c9bf41c9804e084436d8b6883130dbc693836f031207646a1418984960dbc0ac87fb081607246a294092872093c2a98c21089e34d469c80cb2b6e068432980f3066622b440981d703120cb20e4c24b06de1c9cb158c210c520722127c4792871072623787fb081652c40e488b10fb625243bc42118a821c9c234840b00b655cc108869d0ea6) (ReplayFast.packedGroup 6 0x69e3e28637281215745aa8213092213842ea81a683e718fc1c681e882df089c23d847d089e086c10c821507ee07a400a940904561f9c9cf86af0c0218fc0f982d10dba109c2ae821302de444429c860d096613ec30585fe8457089c0f4801500421a240da4227840a07a210dc1e9002a00840da868f10c5086616b81e8842b07a410a8205a29a081210ac1e9002a00840fc81b4841f018c86541e9800e1bdc0f2c42303a31e1400a80210d1a270a0dfc53b084506c61ad81b0834f0d6c0f487c882cb1a342b5414b8d1a11320a0d3ef08c504f619e8ffe81bb03741b484b921f504d6232877c824b1acc32341238d46178c301406583ca06fa019cd09168202145d5402d99e6342468f8b411a422eac26192ee8007019400186bd00661a8c01684b109ee0f347c48f8f002a048c37082d90a423da429f94eb29de10041b941238066000c27b80150db6008404685e30cea1bac0b240bb8766063c09885972989000e0018f5a80cb00cc7a386a9000600b47ad80651e8d00ee091803a80df1b8c1e387a90cc5019627992f4807713e42b4400b80de006402381e103d606a2001cf8f00063de401d8015005a140400594f1002a00cc28080650b2a3752032c501002a4c2400a8021005a00fc01986a3098e40a4a4587ed000e1d94396400b807600b42808065002a00cc2d58219006616ac2c88021005a00fc005864f0c9a3a747a684db1196232448888d9024a589481481c502e618ac29287b51e7a3c7c2a3853503de07940a088290c1e090a01dc00b026a3d1c34c852b0b2202ec0018033027a00ec25b88bb1002135c6f885ab1bf504f601985b90b663dfa09ac1350a4214ac0018f79005a3e242c68f68826b002c7a340f7808e04f4a1783b501cd02ee0058f4709d637d2005c0330d52000c01692b10b5e3de2001c02d0066158400194e70d523e2443592f51cba13fc2748597026a37d2001cf47005a00cc001859b0b2639741998f888007000c45d88010175000e327865101ee5b0400585750ae6000c33684b709d213ac0168e5d1bea3bcc0239305045609a207bc8f5100602ee26b84db005a37d4750850100c900b6712802d0a5e3e3a016c033005a13a47a380bb0d52194c32884bd26d6219431285b5001a003c07b86ef22220d0c16185110bf2342c11385da81ef00cc7a386a9017600b427484bd26d62194a7085b50c4a003c00980150a361464a4d855301ee146c1d183030d7e0d249d381332b42120a07bc64d22220d0c59e8ba7010a37d205dcf47005a13a471280bb1ee200cc21a80f6817713a401984350a4e14a47cc408d8d46288428986e080b715140338660805b3d1c01680330ca6193c328864d0d52016c04686010296069c05d8db91b5636d45608ef7036e1b940ff84dd082d02ee3008eed006613cc05d41a7a7fe016a0a5c05b0c023bb4019864f0ca20b2c0a5825303fe4d3c0db854d1b6621942ec414b8596016c3008eed00661aa432786510c9a052c25e8db9034e36d20a5c2cb0c023bb401980bb8d5207442ec968b07b10236016805b00661aa47c485b5086a250c70584f3001e004c0a5808d0176083c0e8854d0c62145a107c33912021cb20e8c54f0bf902ee01987a90f8e3aa4a048007043602ea046c0330c9e1944326808d0f8e507ca0483550bb23722046c0330ca6193c32881d10e821cb43898339114621dc04641d18ca6193c328890103a2023432041d1806606dc22e82a8829700cc70580110b6a1ce431b88e280b7389427e805a826b11d446586851ef102362a68dbe80b700cc3548435097a016c72e81d11f11016e32786510c9a311c62186c3188900b6712814b0066023409a85b9005a00cc39187df0ca6193c10a820f0fb219346d48dab1b4e18c43178c411b5a11bc425402d806600b402d85450b623d4209ace25006600b402d8e251e9a14c47a8408d9c4a13dc016405b89e6117a016c033005a21ac79c402d80b60234467885f005a3d42046c4db08ea3a7421b8dea805b00cc02d802d1bd6140413a8f071f0e39ec34d8ecd00b303ac139402d80b600cc016805908ea233c40d8ecd022259a40468e7b056a4f9a02dc86b0065002e3878135001500ce02d8e2527ca00ca23ac6530ca25afa019cf47079a00cc7c443cd8a563e3a10cc52b1f1100ce0198f46824b02dc05a86b68177193c3268d1b0c6e347a019c2191f2a02ec6fa8033024a39741e684750fc6129c7bc88bb0bde20049a884d70a8a3d6a23ac4e909d611d47ad41259bea00cc7c7863509d213ac7ad86bd0a423da418c8545024a175a31acf950fc64f747bc403b806600ec6eb45d7817e08b223ac5450a7e02fc2ae8667005d02ee10c8123017613a42dd43cd9f1e05962908f68826f048c2dd40bb9f1e08640918021007e3e5409b8e5d00761f8c2908f7901763da209bc03f03ee04dc0b240bb8176160210cce2500b73e3c2978f8f00b61bfc7c485311f1d03de2988f6c80b73d1c38286f51f1e1bf47ca805b1eca5b1c47d885f0a623db423a936b1caa03dc740405b9e8e1c1437a8f8f0dfa3e5416583cd04324fbc02d85d70a623e24328864d0c6a1c2a2ebd36b1ef217642eb86e9044e1f9c2fd84751cb9016e361805b0dfa4dac7c780c30ca619442a992e51b861be41a18d0a8433194c32786510c9a08646e485531b7d086616586530c9e)) (q (ReplayFast.packedGroup 6 0x17403f82d3029a0b668189159250612aa169c6db002a008430280e106820a2429a407f8db60b4c03f8a8e846b134436e80150aa64ffc33480ff0442002485594f10c0a12344b0404f8db61b4436e801500421a1c11a855327fe13bc07f827f001253c40274235846a1a1c36886dd0d9600540108159026a53c49a092330d7217942fd4235802a171c06e868709a21b4436d86cb0042002414381350a5a4d0435c84ef132208d2086c6db09a21b4416c832906620d0412c810d0e2205b405442598aa603fa086c3290dba04345aa855c821b005429686db0da20b6416b94ef0d960acc36e8027026a005401086cb0da2180c29686db09a20b6416b8f8105a61b742ae875f0a22362c9e1900b21de163c2958259021a40c2198c52d0da21b6c00a8330865314b436886db002a0ca4198c2d701d10ca629686d10db60cec13c80a885b314b400486d10db61b7400a94f105af024c05442cf802a00843d481230dc61bea14dc01500420a6c0c3865e8597001c07442c7802a00843d481330dc60f1a161c3c70ce21b8c3989597242d0b061df87070af238a498185e1101d014e0708052850b1b44365801500421ae4347864084eb113cb07931484d313bc2124253965e2cfc59e850916810186030853484570a941c742278a8e1aaa0acc6db1e660b4c16d84d10da21b2c00a802108c61ad451f852d02b217ac30193a706be0d0c11385ab1b1e072c1fd83b3075e4502113c8db0397005430541599e660b6c51f86b509a2118c36d81cb02b20b4c36886cb002a008410c88db09524e9c37784ef04fe09aa0e5c6db0b22054c2c88f330dba005423191690a5a17bc2ca861082b33ccc16984d1060e056488881b9870e118a0acc3070dba00540e5410d89d60b1c94040ff80f206f436e86db003e0b3c368969b05a61b2c15a81350d8a03ac00a80b725ca0f3c28c85170aba1b8cb1586691f0253bc072821d044200ac35892bb055605646c583e920164f0c877869d10f60f1c34d85910ab60e9c09781b91ca618a48184079837a1b7436286db0da21b2c00a855d011e199c03c829f1b160564113806f016e02fc1e7810d07d608e2037c2cf05a64f0c15a80eb20161a6c00f90ef2bfa1b6c36886dd2d3603fc10081b900dd089e2f2831f0c5a161a037d00b0db603ac36582b5002a00844a2806f250d06e60c78085244e122c9174079837a1b7436d81b90da25a6c03c83292be106e600a808f0dba1b1436d86d10d964d249a892e5079e1a1c2f782ab1dd226a203cc1bd002a023c36582b306960ad436e86c5059e0b4c9e1900b0d36007cafe80eb21de066c42c88850372092c36d86d1004203fc0428079044e01be0378122844f4f0c877869b03362164498801500424a1c4a283bf0402179430186e30d2e582c5db41bd8dba1b6c16786d12d360b4c0de80eb044e0ca451f41bd8dba03ac16786db0da25a6c1698015053e06f40ac8227802a118c51f92e504e60d0c97d404fa6fa013a00fc227003e1b6c36886dd2d364ca451f4227844e1b6c1ae4227803e0b3c95f82270dba12fc00f86db0da25a6c169846304e61d7c00a960f04a5089e00f86db0da21b74b4d82d3044e08ac231826904e71d7c1db4269802a2c1459f8413147d08ae36e86d12651089e36e86d105a61b6cb4d82cf003e08ac02f8253002a089cb0742439f5e40ac294903284570d0c1a4822b04864df4129d011245e13ac994922684870054010805f00e208aca7b848705e60bbc349857a84574bfc3f2930c844f4ca41db40f796722cbc1f18b3e803f03dc00a801f285d08069368521251103feaf9902a803f007c40680f783d6078432b81f5008e0b3c36d86d10dba5a6c36580150042089c2db80f7097e03fc265816b0402162207fc04704d2005401085b703c207dc9ff809303ea0cd4301874102d62a2415f912906ea03fa113c1f7016e4ca409a42238aba1fa432141af80be1d7c2018265035d086e30c955f014e56b2107c3771cfd061e1ef83e905b905be0c382ae800f05bc003809306c60e64087413982720f2466d40bd8eca0f0a001c003017907ce0018812834f000c41e416d8f86270a049c16f04361cec39b873f034e0054a048405000e008413c86cb089e186c3a6809301d6046c40289f2812700540b7821b0e761b740d38279089e001ca0480930236284c11189e10e02287a049c09305820b62049c01500421a3c0d383310436164415a81c502da1abc0f990c923da224c88f91b7025e024a0b6c20f002a00840b7821b0e761cdc39f86cb0c360b748e2874d002a5024202816f0e464df40b683e9050a031c0f98892841f0054010816f04361cec39b873f0d961b7430d874d034e0cc4a0484050e463b1413a8f3305a6165441691c726fa05b41f68285041e224c063421b82de086636d8152842b44440fa83c883e704740fa92be83d30a1430c41a782de1f0431f81a6837b1b742ae41a79442054a09cc3bb02720e84857416f800e06f40b781f9044d05be0f481bd0c7e0e340b781e90db606f431f81a7002a502422a81f30c16186430286dd0e52009c2598f3683e7126c063965700ba336c5a883471af106f60f48015004206d20d3c1a703d207043e441a783d2069c0e087ca834f05bc0f4940908fa11ec0fc81fb03e606f40d38688837b17b436f829f26fa06f434f82e10559) (q (ReplayFast.packedGroup 6 0x13c01c86db0d9600540108665024601bc3a2800701d2118c00386dd00e615742a2822280e71b7400a85530c5e03fc28b9309001101be36d803900de18e4331406f802a1b6c027806f01d2024c331406f8dba1574365801500421b6c09185e300721994391804f01d61b4451f84630d224e9c3a68b55080a07a4071404f809e1b7436892f500721b6c26886cb002a008403980790176178c09180ad0152099434787c7004e122416e81af00dd02ee01c804f00f201cc06086dd0da24bd436d84d1056a005401085c322d202ec3d480070156075c1028f810c120cec4ad826b05c202dcafe92351c5248f205dc039009e01e403980bb01831b7436892f5002a007c196800881771b7436892f5007200542e180bb0aa603fc2dd800881770a1445140ad8072013c03c80730dba1b4497a86db09a21b2c00a80210c0602a405683410de20c9424140b7887244da054c02103ce07c40fb840101c2036437682f3138616ec14482dd0d821acc15e8187029101e603986dd0da24bd436d84d10d960ad400a80210bca180c054807903ce07c40fb840101c2036437682f31386009c2dd828905ba1b0435982bd078a061c2a483f92786156c09586632bfa0a64943407980e602a400a80210d961b442f286030dba4bd426880ad0de21ae432385530b7601e416e40ad802a53bcb5486ed05ea0bcc71689c305ba009c1598771069a06ac18e40a98bca1b4436d86cb002a0084347800701ae5aa43e585ab02a501ce36e86d125ea134400a8137016e0b7404780ff0aa6151c03985ef1ebe0fcc2f2840105563e045fa81930b1d01ce26882dd050e02dc2f989c3002a0c6436e86d125ea1b6c365802100e60d049d386ef184a178c2f584ef0ed6022c22482cd22d20dd418840738aa60054047802103f60cec155829d0c8e0fec321404f8072134436886dd0d9600540108343009e01cc3128455001a003c00880a9274e1bbc9728c250bea17ccad085471322095c22240a980e63ccc26882dd0db6005415b937d2c1e0a7c1b780ac80e7118c00a80210d961b442688343184a1ae401c83f30dde4e9c03986db0bd6178c4c8916904d628fa039c04f09a20d241a18039002a007c0fc800908c603046c4822704ae1912027c55309a20d0c97286dd028200e436d86670aa613441a192e506921b443658015004218ec31c8483064a0bbc17a88d713224df43608f3320f900e626886d10dba1b2c15a8015004200e479986251e5e4ca422a801100e602a41a183490176154c9ff866925ca087407c804e81771b7401c8f2f08aa1894006801100e63ccc26882dd01520d241a1800f002a0084134855d01ba08a421d80bb036e120c0da857d0b5e100c28240bb84521b4436d86dd0d96070c61280930812198c05d40dd8072115436e8625001a01cc79984d105ba1b4499480a91e5e0d0c008826901ba15741a486cb056a005401085bf03fe3094027c0ed036a16bc02740ed8da21b6c36e86cb002a008433184830aaa0c9417a86ac81bb1b7436d855d0da21b2c00a8021043a088412b85bf01263094331854b0177155402f85e5261a06ec15940a980721b740398f2f01d61b6c08d923b247214c483f40738dba00e4312800d0da24ca479780eb09a21b6c00a82d100e602a42a993ff0cd2374c0118221083a362c07b80cb2156123c81f814f0c1502a600a855d0426073c22780eb0c32182c782955e80e71b7401c8f2f09a20d243128343089e11542c8802b0da24ca436d8073015221943f280eb056a21fc90990fb22b24a8c063812f06fa0e9a054c6dd00721344312802b08aa1b4499480eb0d960ad42e092a101760b1c8ac40738dba00e479784d10c4a0d0c01584550da24ca407580a90b82134436582b5002a008403980bb02660b1c377868281771b6c33140a98dba00e479784d106920d0c22a85910c4a00ac36893290db603ac36582b510ca1f9420e83c510fe02a4039921521fa590c95240a980e614c4137869b2152216c3d7892908e60b0a039d15b0a624132027c2b704861a0c03983170d364a2494880bb21e900e6027852d00720b4416d86db0da200540a980dd01524f8c6c796171dee4d0409a40dd81d6134436886dd0d960ad400a80210d1e001c13c81330e6e03a4a77821106761ecc01580d7004e14fc03fd00b058e4f0a027c04f0a5901762a992e4809f00e416884d10da21b2c00a8135016e362402780472c2e039c0fa8341184a0e8c07693a707160662027c039026a02dc00a85c700ba154c9ff8669009e4d447c0821d0d3a17e202ec5c701ba00e409a8015004206d416d80eb09a21b742ae85450a8e01740a6823710fe168c0f7814280bb0b64938404f8db61b7400a855327fe53bc1d2841c807303ac26886d10dba1b2c15a801500420174296804f065a00e400a86dd0a5a013c19686d10db604d416b8580809f04d4004801f009e0ca4296805d0012007c12c86dd0d960054010875f01fe048c5aa8511043201fc049802721de49c4913901f031e0eb45d9407fa9de3e041598d8b1cc1013e004801f00ba03ac26886d10d960ad400a80210073013c30190eb24e2452493992750dc600e43d783c680bb1b7400a805d003e0024196852c80bb005436e810d0b8e037401086cb0da2013c3018235036a03ac26881350a5a1bbc37580b70aba151c5aa89c30a8a) (ReplayFast.packedGroup 6 0x9a41098eb910fe270c3a6805c8053005401480eb005e000c00282d105b60fdc01c86010db61b4436e86cb004200b431284550b52003c2da855d042600cc17e85c52abe10144188618806703ac01980591fde333c5cc8ccd010a01149694059967e19543a992ff167100ce075863d01d63fbc6678b57199900b6001800505a20b6c01c84d10dba1b2c15a8015004200b2017c0290006001416882db0072134436e86cb056a0054010863b27de00b62318387009e0162014c0930006007c00282db00721b6c07586dd002a2ccc68480290c764fbc67f874505ed00a668383f71a0a2e7c13b80a68007007c00282d1007203ac36e8015000603a40498029004e084c2ae801501d21b7436892f50db618ec67f861f048900a601c800507ee0b6c168801f000600a4015801501d2024c0e292f30dba1b4497a86db01d6134415a802d278643bc18e900b0772529442e882f005e084c6c4855d02e6187c3a2820126064a1a017c2db27860c7487783b9039500b600283f705a2000c00a80e901260dcc36e80eb0db6131c6e9818b0aa6186420287fb2abe13c410d80330e4e182a014c01501d2024c1b982e90c0203ac36d86dd01ce185c0ea8171004e00a46e994c30ba2154c97f955f0caa00b4172848e80531b7400a80e901261b4497a82910aba05cc30f830880071b7436892f5003e001416882db00721b6c07584d1002a0084001809303ce07ec0f880e101b201dc0178029083a183c0a3824f298601bc9e183270f66009a017c019005e0a849e1802680ef036407084d1080207c40fd81e701261b7436892f505b61b6c07582b5002a008403b8019005e0a8401390ef063a402c1dc94a510b204ec498946d2a2a270c37186870d2e0a24359810902e61d14943407785b603840fd80d901261b7436892f505a20fdc07584d10db600540108029083a183c0a3824f298601bc1fa832705261d343d982b90aa6101402e406f87120d9c2188375063a168c0674003802a134400189cf01ca00ac7c094ef0dba1b4497a801f000a0b4401c86db0da21b743658015004201bc03b8027033e1ecc301841d049e0c9c3b5842b0e3e0c3a03bc2db0da21b743658015004201dc324864b0d72154c4e184e30ab217dc18e407789a20d0416d86db0da21b7436580150042198c2f585c30c060bd437681ab13860c742e794c280df13444e7801f000a0b4416d83f700721b6c07586dd0d960ad400a80210d1e02ac0eb820501161abc3a681530f6618e431980270aba070c03f94c30a9208c411d832300bb031c95485ca80070054a7786dd0da24bd400f800505a20b6c01c86db01d6134436582b50042113c19d835f00de009c9e1900b21de1a6c0cd885510b2222449880030f521a3c0eb87c70df61abc33886e310fe156c30180c7025e17942f5838322d204fc5a840038dba1b4497a84d1000a0b6c168835f004e4f0c00f90ef002a3e0401c86db01d61b2c15a80210906198c2e2805d0ab221fc2ad8003048e0e9a039cd271ae635a42678d6c80df1b746e994c30aa601bc325812700ee1292037c6dd29861b4400a8021015614fc1c240038dba1b4497a84d108b2030c00f800505b60fdc01c860101d61b2c15a93c3201609c442d892921de01742ad928708e61bcc001405d802a00842c891690bbe19242f286b901ad000e13888551112217c12d83a7025e394c06292870f5a1c241d5875904ba05d402e80031099017625084a324c1007e01c80150bce1b743689329000a0b4416d80390db6134436580150042007c1a183490ba607e414d84630dde30941d185f50d7206b402dc3530839007e36e86d12652001416882db0072134436582b5002a008400f838706be013c075805916663fbc6644059a786402c0568998809f24cc29f8545001a00640c1855d017e199c0d4401f8dba1b449948462800b00e436886dd002a013c00285e5003e105419780f508c5007e00285e5009e00e426886dd003e4fbc02c815908c6028416e83f306fe52d40e48771037a2d5400c80fa80b3134436e801525e603a4174858d0c3e024c308869d0aba0a14206865b1eaa081a00fc01500421b2c36886db000a1794301804f007203ac26886dd0b52007c2d485ab00b628fc35a88db00b20c2a02dc01501864bcc102812904a6046c5cd8cd7018e4b4c6704059947e1ad423188db0d221dc4156401f802a154c99780ff01d20564004400580de013c07584d10da21b6c36e801500e6016400284631e661894994801f008a04445828b3f00b6063c12440598da21b7497a80c10b850016039859100de013c01c86db01d6134436e82b5002a00140ac85c31f42189400785f313861d3400f8045022225ec5828b3f166619f403d805b031e063491a92a900b2017459e405b8826438202cc18f026248ec8cf825f1bf1007e854904d214625ac4a2903e800b013c01c80eb09a21b4436e82b5003e4ca4004838708b228fc02d80052122413482a905d212e38c425a815c800b001442a805906b10016002886100f2462c462928480f314bc8d5815b230d01ce037804f007203ac26886dd056a4fbc039846300f2007c1c380a907024e840f680ad9bf214bc42a91ab0a6e461a054c35f002a181203cc4d10dba4fbc23180eb002a05648b482dd166e09cc67f40738dba4fbc268801501824bcc2d189ee80df)))) (q (q (ReplayFast.packedGroup 6 0xb6005801500420dcc174827d008a1b1c36693e50db2202421986b90502157408787e700760e7c148803d0f0e152c073822f008e5a2c17c86410059011600a80e9265e05ac2ab86e7278a4ffc2c5827d05d2002c30f89010d8e1b3429d87850f0e00ec1e9842f02ce04e201fc03d0d221bac2a393a70ece4aec4f2403d8a963d541ff403b802a00843f3832501b500e62de85e50a1900b600185ad057e2304652860718c5007e3fc8116801713dc00a802d2c2e0054016832d27ca000c00f878700721b1c01086cd078611b40fb81eb03c24ffc005822d0a920db411c829503021144b46821511520ec42de82bf0f3a400201cc0210ec600e400594ee805b13dc363802d002a00ec99785532c0d00ee363802d002a00842ae86db0a921b349f2803d003e1e1c146853b0b8e170c35c968d0249007e004801f00e21f9c226402d805a000c01f84f70d8e00547c0801900760ba401c84e5003e05fc291841900ca00a41a0402d807e0054010802d00061b1c36684f71ba607742918809298600e44e18553085e0f0c35c86110c820d3c15f887f190e0b240af402d805a00fe27993c4805b0054033807106e6003400486d90db610641bc802c807b00fcb3e40398fce1d94235403391d60c0a017c00d0c4900b63b380150042227c36380032d1e278c2728019085d00a600a80210d8e1b342b586b90ece0f0c00186ed088219d42f292ff13c6017c264401f800600243c4861d09bd00761a481ce800b270c35c84ac8007000c36e800523da47ac295853123b63cbc8364005800a0074316801f000a000c36e91ed073a154c83685290c4a09848f2401f800a000c36886dd25ea169c2a99350803b001400184d10db61b7436582b5002a00849f785a7073a154c0279351026e0c64317964d0e8a1852002c00309a21b4436d86dd0d960ad400a8021000a4bd42d391db23da447c2ae803d0a5615148f585bb0632593430a85e302464e9c371842d078e110c3d485910e89001600184d10da21b7415a91ed20da447c1ce85290a6200dc6fc932908aa47948f5885510ba43242c8819d0b6a23cc41791e9058247ba001c02f00061344016834329d600bc263800309a200b41a4844f06860074014801f0072180436d86dd0d96001401984b10c4a11542da800d09c6530c2a9887f018e13b446888d50f2a246c0ab84531862528c0d0843d1ac500ce0018462800b001416886dd005e062c001802d08c6134436e862508aa00340078011298619cc2bf8424805f000c268802d0686001416886dd005e0d2c01982a50746118c312800f00220c1434384248067000c268802d069200e436d80330f8e198a019c02f0696000c268802d068600a400f800505a20fdc01c86db002a008402280ab03ae1d341d1846308aa18e45808032808b00bc1a5800309a200b41a48343003e001416883f70db61b4436580150042011497283a30aa617143a6887f0b9601741268274808b00bc1a5800309a200b41a483430dba00142318625001e3ae436d86d1002a008402282f50a0d011600184d1005a0d240148482805f000c268802d06920d0c014801f000a0b441fb80390db600540108b01005e1a3c05581d70f8e1074357874d0746167c23184550c7200ce43f805c805f000c268802d068600a400282d100721b6c36886cb002a008401785530426191c35c810500661bbc2fa82eb00b500ce231854b04520a2a017c00309a200b41a192e508c6115436e82b509a2001416d8003005a0d0c97284630c4a003c014801516020d24227801f1f420b4401c86db01d616a42da802f033e3ae44e183e500ae01140888b452c162d2a017c6dd09a2000c016834325ca118c3128011001e00e40148033002a00bc2ae95d30c5a08e446b81c2806700543338256805f000c268802d06860d24014843e805b00a4268800505b6007c0018fa105a200e436d80eb0dba0ad400a802d005e154c02c863900660d2c0cf818b2156041c01184630b52176c02b80cb160a2cfc5a0828f1671015e8269055214e3ebc84b869b00ae0832019c02f0072007c0018029005a016431c862d0db6154c075802309a2005401980cb0cc6413481f909b21520efc66c403396822cb459d84cf166900be36e855d002a0074075802d0052008c001800505a20b6c1fb80390c021b6c36886dd0d96008410984630c4a11542d485b50066234c2e2874d06ae4c9c30c402d803a000c00282d105b60fdc01c86010db61b7400a838706be00bc2a9802d0c4a11542d485b5006500be01780390dba0164316855c80b3007436e93ef005900be00e86d10dba145c00784c1005900760148003000a0b4426886dd00b200bc2a986dd0052000c01c80eb002a01bc0118b33003a33f423180f3096211541b2862d1a0501be36d802f0aa61b7400282d10052000c01c860109a21b44365801500420d0c1a4844f00de0bbc0cf87b3031642ac580860303b203bc11485e509de0aa4193817b07fa30e40d381f3121e2104a518b6516be3f0c5ae406f8dba009a017c6dd000a0b44017855c80b303ac00a8059003a0e1c82e835f199101661a192e5005f084c0134029800613440148343000a0b441a48477074600e436e802f0c760502017c00309a200a41a1800505a20d2423b83a3003e0fdc01c86db0dba005420284630c4a074c2ae800f0022) (q (ReplayFast.packedGroup 6 0x140a022c0030926011201cc003003200dc000803f021e00a495d82f105e6124c1708039008b1a5424c403980121afc001810f060e005401084e90d9e153c0be86030a3217942f58039016e331c119403f80060d8a000c00306c600dc0ca801500521a8c001810f0bc6008400486bf0c060bcc95d8019045e116c001810f0bc61a8c00a802100121afc30182f3093213a4183834b244e467c08f923b22761a840008591059e19aa01bc019000600a400a80211e6613f414b86a527ca1594018810f1b7a069437083432156084c18a827f0d76144c1778229045e4b942ee894b006e05b43a284350b5e26ba01bc2e1018e320c6448b85190a4c7c5904019800600dc01f85850022006496588c7001100fe00180150a0217a201bc00306c613bc0018029002a0084087803709ee1b3c36484fd0aae362c301800905e60fa41a1834113861a4423093251cae1ae41b382ed0b8612140a284d2806f000c0148015004236f401b90ab001208bc35280d0806f000c0878029277615941f383e90d46270c01b82ef131e0d0201bc0d50c124c748b48431032a089434a4029802a008400186c70db21b340058029006e0b5401f87670ad6227c3c486ed25760d7c1f8873d01320d0c08740378d8e1b3400a80210a761ae43c2889f0f0e0a3401485910016000c3ba8045004605a40bc8397121a41948eb9119008e00dc0e682df23620d7c2778dfc808f243483291d72232463c01b81cd088246c2022c015004214ec3c2889f051a00a40058003008a34bc376867509060d2414193b50bd5011629d80290db24cbc02286ed16aa05ca022c6c70d9a0054010853b0d72067c36c82510a8100a602280030832005401080450f0a227c146800b0db2000c1b18029004605a40bc8397121a22a47fb4029808a0f1436386cd002a008429d86b90f0a227c3c3828d033e002c36c800300a60bc401486ed0882011c06f867506b616b4381804f013e078c9ff859c809f000c00a93ef06c645a41ba804f063a156c8778483066e3e8c0e28ec926c5014e00180450d8e1b3400a80210a76002c95d8b550686040c28e828308c5013e1b18391027901163668015004200fc3b381650ad61e243898748807f1b3436c86c7000600542388189141a261417986e6807b03c408c88691b0100ee237850e8067000c0464023802a00ec01e836300662c7c9c9803f021e05dc4e18799007617340228dbd0aca001c07480230aa6145423140238066001c0748b1f272600fc0bb89c30f3215441fb803b0b9a01149dd86a70aca03ac011855d0ade12442a282c5089617c2022c5010cf6043c0bb89c2807f2c7c01d8033000e0d7c01f8dbd0dde03a427e8462807f2c7c1af8033000e1734ab6879b13221a9407481b8807b106c37b403b80662c7c2e680070d9a1b1c34681650cb228844c687cb05f611fa019cb1f0b9a00ec01e86d906a200fc1b18032807f1b642b5836304060e5c240831d00520f7201ec363021e4db401d85cd01d61b3436386d90a761e143c38203072e12044548e2120363f541d483bf200e197c7df40338d9a1b1c2198471064a1bb4019403b86c60ef2018c00327ca0d24087402f8006124c00183f7002a1b64373803b0d9a00c4001836307ee00bc00486bf002a008400382b10ece15ac35c803d054e00fc17881b10882014c07082e3066e0d5201fc7670d9a1afc00192bb07e2002c1a194b7085d00f63b386bf00060abc1368069007900ee001836307ee00bc0048007043e088401d82b105c600f63b386cd0d7e000c00a80210ad61ae4220800b06864aec27a403b8db2000c1fb80150dcd00c601d803107ee000c1b1802f00121afc00a802107361d9c0ee878880630fdc0018363005e00240b1816107361d9c36686bf00060054010810f05aa0de41e881da805f0fdc01d802f0d8e1b64352800306c60054010810f1e5e4dac25e84c106920b54008803108ee360a017c03b0d8e000c1b183f7005e1d9c9f2810f0f1206241418342805f00ec36c8003005e4b2a01dc003092500e68069015095e40b2005c003001500b6a77806300c1002e016800b002a008436386cd27ca1b64291803b007a14ec3c2878704061ae41cf803f0aba0a44248854b28da088411783412d16014417c803908023e0201fd3e50a4600f43c3801500421b1c366853b0d72080c14687850076164436c802d060e002c3ba932f0aa63e0404a961705f210bc2e3968b0c02067c022887f00e600fa022d3c321de156c2bb9286807f30ac60f8c2f2ade309a01ec03b0a461b649f286cd0d8e00b400a802105aa00f40b9809d29de0024a10844d02960bcc10195ea807b0054010803b0d9a1b1c16a868727ca002c01f84288077148c36c93e50d9a1b1c0168015004200ec04e8045001214ec3c2828d04061ae420c803d016a011a01ec03d0681011ea3684410415011600a86d90076154c04e86c70042148c9f2802d0016013ca1092cb02963c2c262823f008a0cec023404f811e4ffca7740478d8e005401081dd0db21b343b3856b1b16227c3c486b90b5a0f6c8b48375063a098a022c6cd0d8e00540108341088e227c1e1803d890610049ff403b8db21b34363800b002a00842ae8291007600f40028761007e1c3201dc00b0db215749f2836305221b3436380150042002429d8785051a1ae400286410269) (ReplayFast.packedGroup 6 0x14c11e837b0f16587c1878c9f00e60952031d40900660fdc00c801516162dac12387f7093a22c4457889512564cbc5a78b6108d21cac31181550f7e014c11e83c101022d743c5837b2c3d015600c8115188d00f600c807717ae020c65140338066000c3ba80628067000c00a803300ea00aa019c0270006006400a809d006600f402a8be0806701fc00a803280ab103c9eb40338016000c04e8019004201c437387890d8e000444f80332b6204041bd8054810f2f5c0cb8b9e80ff000c3b3806280770064057803b000601c407e403b807600bc00c80ae8077006400a87fd010a00ec32e800300fe2de42078312810b2dac0018cab049600645f184570106095424e821728a1020659986f916d50146120853300a211bc29481c680ab01545bc407f994e188427393be80b3016403dcec50006168202cc059000101e602b8001000652cc2d04077819609ea039c0f101e634e2013c02f0055006603980030032009a03acb23081e2c2a039c0270052000c031406b8a2a145c33b84d880b70d2402d4037806e0d22019c45f002a01cc019849700421c4c1a186ed0cea198a02ac06b17c500c65f1803117b900e633d87ce804b1afc01c802505a21b342114025804a00aa026c01529de0072012c013004a0154369804c80ab124c012c6d70daa015200bc01529dd004e038804500264f942748007002a000c00b80250011005e0098001000e000c00a8570802713a40388013000601d4000807700f21afca119421021e005c151407989d2003403a8003002a0f5203bc0030abd01d600181e480e701c4022807100061a8c00683e080e30054010800302ca00a4146836300df4e24036c00d001101ae25d8bd080d3317c5918cab0796328a033c21704a9019619e80650112021c5864065964a02145c6406381fa00aa030c38512b626a2028c0511f75017e0c2804480bb00540108785113d016e00180232d3e005408e8599008a1b6420340598052011202bc7870089014e3c7839280a3542ca0c404f892600aa023c0150595010636c8046805b0244016403d808232f401e8c05172a005401783630aae32a4190932f196a4fbc2598423201900f60e2803d009e2e5201ec0151656010465e8053196200f430086390c5e32d465d81a302a22e5201ec041197a155c0098ca9002a2cac0288c6b00a632c4079824b038a13540208cbd172a0274190833f022632e44108795001a00f4b5385670ada32842598e91196a184c3618cba807b092c63e820f007a400428f8ff880a701042a98cbc80a30c1c00a81c501d603a459580c9008232f45ca8557013a0c847d340418082301406384932a8501060038cc1008200bc104404180823302027ccc1180a005459581df018d010e02196b119050126240800708fd007600e8008808f000c04040458006108a020c469018d00c63fb96d7099900ae91d802b20221a5427f92270056404451f852b2472140409b402b801a489c0158075002a000c004800124765084295808f247100ae0068a3e803f000c00ec0012841004e33f86770071003600e8003002613f435284c10022003c006936b29c24ca49f280010062043ca108343062a3ae4452856b04560e6c170836b06550076001801309fa1a94260800f26d653849f28033000200c4035810e8027004c00e86630006005427e86a5097a4dac26094e126524f9400f8349121a011200fc6a509fa004c01c851300061aecb4d84c10022003c9b593e50242007c1a18eb90416106a00fc6a509fa004c01c8513098200440908003002a1af4b4d802b001e4daca70932927ca008c895911111523f3c8018fb91f4e40147f18ffb1fe63fb44aa80a2802713f435284bd0b221304015801300224daca70932927ca1dd43c3878500820054363800300521714011843311a644440228121003e029415d4045804606cc1a285a90576099a021d6a52d65010627e86a50982003c9b593e506920d0c29d80291d71007e7e79005039a3fca00ec4fd0d4a1304009800d003a1af4a6180bd0071007627e86a526d64ca49f2801f086a1e1c01c86bb02da007200fc4fd0d4a1304009800f26d64f9414680390cfe1aec4e180410d02007a020c2a30382108a00fc00309fa1a9425e84c1001e004c14693e526d600e435d80152d36158c00f89c30d1644ac888867f0f3655b4008812129c2107c01188a90aa60c344368267043e0c7a00fc4fd0d4a130400780390cfe146c003936b29c24f942ae80031eaa152c151830101de008c88888c118d6033458e801f18d100e600186e0806f012c07489cf01c9006601484228003000c00080370092006427e8029092628fa01bc0032766000200cc0030002006435380290b06126200cc50100850006001800100321404020809a8033000400180150042043c01c86c9006e0bcc09180188073000c000802900321a8c22f84988033000c0878001006e000400a8019021602e4a79800880330064855802900064eec34a802909250066001810f0002006400a80210d9e1b2427e854f001200dc17882f306b64b9430185e5007200bca178462807313f400486c90d9e000c01c806d0816087c14a403983fa189ca9081e30b7900de00a92bb06860d04110822f00a1000600c80030052005401b8001007e043c0048039021602e41a08493089e0b840228557032a))) (q (ReplayFast.packedGroup 5 0xc31286c90d4a50840108ced00f6040418a82fe8013537c0138009002e007a00ec01d0022013a00ec423002300a4011800b006200b429d803306860a0c03e8421002200d4096869d22d2007201ac023005a002c019878506861084008842f012e1062019c0230db200b402e853b28da003ca8786cd00162242016c00b00620104506802c80631b1c0c48079068500b62b5806e802b005440b40058b9a0012012c5cd0ce900862e680f8803b005401a4019802a5b2a009c5cd0d71001e0098003008e001c01080150f8e0064a5984888033008402b94e70006001c02640138032155c01080190c72537c003801529de004c001958f0016006c20f801c8033000c2918047000e005400c803712b2017c244800b004a002200cc007002a53bc00180210f8a5aa400c835f13864f944048177003900660238007002a00847c081ad002618040169617003100b6003801529de000ca10802d002a53bc001880900d900b601087c50006144c1b880030059006600186790d9e1b341ca801901fa0294173402d8b4a1572010c007002a53bc0188003005a1f443e78015004200e4351868d2942563c24c4031805a015c3e8402d80060054010802d00621f2434684228063015c016c031005a2022018c0150042001ca7796a90062002402596cb00661f2433d8f2e806700540108d570d521cec39b806102d900c601987c3006205ba019c01500421f2433d868d004900c602b80008037000c00c8015007600cc1fb80311602006c6538b6717be311c0418055104a22cc24a84671add006e00a8031160200cc1fb80030032154c00d8043007a209445980d3092900f600c8015007a0c6c9a38c408087006c2a9801500622c0401983f700060064021876700a2014c24a88b5104e00f601e80190229014e2a8841080a30054580800300320c6c6208c29268e209445984950aa20fba021c003084600ca00dc015006200cc00181e516162c64001801916d63eec31488b500a221245b284230ece2d3c00d932d16b900c6001803b0062329c00a8b6717be020c01983f70032108c0038dbb0a1603c40148d40806300cc001842300660fdc0318767265e002c12594090aa600640218be317722f643fb84690e56188c043805300622f4423b891e80874cbc12594090aa6000c00c80430fae1fdc6558dad1ae636c404180f302aa4d1c411881f06c2239c0c893ad0a8605c42e48db68087092ca0485530006006400a849d11620d84032804300e20554034806707ad010e00c8015008614f46b4406580320054032853d1b4d01c600a9409010a11a41258019093a22c444a85530006188c0aa872b0782) (q (ReplayFast.packedGroup 3 0x153c01f800300020074004938929f60034b26801a8013001401f806c800b0114006800b0a8a154c02b854f007e00240038003002201740e8853b0d8e1e1436680292c9a543c3758025000a004c38e800f0842016c1a184850cde127a005c003002a00fc08792e50016001c1a14015a5ca002c0038343002e012402d400b80060164035800b001e14643d081be8017000c9d94009860e002cb4f80088017001c8888009060e000c00a9380801300fc0044007807e002c00340178006005602e8422800f01140018007005600bc0264009800611e2003c003003a009c0048015016a02c495d80b3002e006402580070186) (ReplayFast.packedGroup 0 0x8007001a118a000c0050016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36169 : (runProg 6 (evenMask 217) (s36169,get4 s36169 0) p36169).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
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
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h44 h76 h88 h90 h96 h102 h104 h108 h116 h120
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u119 := (R u120 (R u116 (R u104 Z2891 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2897 104) 116) 120)
  have u128 := (R u120 (R u116 (R u104 Z2902 104) 116) 120)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s36169 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3318,(R Z6802 u88 88),(R u1 Z4 1)⟩,⟨Z720,Z4191,(R (R Z7592 u44 44) u108 108),Z720⟩,⟨(R u32 Z1400 32),Z5067,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2348,Z6030,Z2348,Z2348⟩⟩,⟨⟨Z156,Z3543,Z6978,Z156⟩,⟨Z913,(R Z4406 u90 90),Z7783,Z913⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5223 u90 90),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2531 113),Z6203,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3718,(R Z7174 u88 88),(R u79 Z335 79)⟩,⟨Z1072,(R Z4733 u76 76),Z1072,Z1072⟩,⟨(R u116 (R u104 Z1863 104) 116),Z5376,(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨(R u63 Z2826 63),Z6450,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z3994 u90 90),(R Z7351 u118 118),(R u79 Z555 79)⟩,⟨Z1248,(R Z4921 u76 76),Z1248,Z1248⟩,⟨Z2115,(R Z5575 u90 90),Z2115,Z2115⟩,⟨(R (R Z3097 u44 44) u52 52),(R Z6666 u118 118),(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3393,Z6844,(R u65 Z29 65)⟩,⟨(R u79 Z744 79),Z4248,Z7642,(R u79 Z744 79)⟩,⟨(R (R Z1445 u76 76) u96 96),Z5092,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2364,Z6078,Z2364,Z2364⟩⟩,⟨⟨Z194,Z3591,Z7015,Z194⟩,⟨Z949,Z4466,(R (R (R Z7844 u44 44) u108 108) u118 118),Z949⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5256,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2551 49),(R (R Z6275 u44 44) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z390,Z3764,(R Z7211 u88 88),Z390⟩,⟨Z1089,(R Z4770 u90 90),Z1089,Z1089⟩,⟨(R u38 Z1930 38),Z5417,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2958 113),Z6496,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z621 15),Z4046,Z7433,(R u15 Z621 15)⟩,⟨Z1293,(R Z4944 u76 76),Z1293,Z1293⟩,⟨Z2154,Z5671,Z2154,Z2154⟩,⟨(R u127 Z3164 127),Z6713,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3451,Z6902,(R u65 Z63 65)⟩,⟨(R u32 (R u15 Z761 15) 32),Z4294,Z7689,(R u32 (R u15 Z761 15) 32)⟩,⟨Z1491,Z5149,Z1491,Z1491⟩,⟨(R Z2395 u102 102),Z6120,(R Z2395 u102 102),(R Z2395 u102 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3639,(R (R Z7077 u44 44) u108 108),(R u65 Z239 65)⟩,⟨Z978,Z4574,Z978,Z978⟩,⟨(R Z1761 u102 102),Z5312,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2634 113),Z6346,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3849,(R (R Z7243 u44 44) u108 108),(R u65 Z447 65)⟩,⟨(R (R Z1124 u88 88) u118 118),Z4798,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R Z2001 u40 40),Z5469,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3012,Z6546,Z3012,Z3012⟩⟩,⟨⟨(R u79 Z660 79),(R Z4098 u76 76),(R Z7504 u88 88),(R u79 Z660 79)⟩,⟨Z1311,(R (R Z4974 u76 76) u90 90),Z1311,Z1311⟩,⟨(R Z2185 u108 108),Z5824,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3209,Z6739,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3498,(R Z6946 u88 88),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4352,(R (R Z7736 u44 44) u108 108),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1509,Z5200,Z1509,Z1509⟩,⟨(R Z2477 u44 44),Z6154,(R Z2477 u44 44),(R Z2477 u44 44)⟩⟩,⟨⟨Z290,Z3672,(R (R Z7113 u44 44) u108 108),Z290⟩,⟨Z1025,Z4660,Z1025,Z1025⟩,⟨Z1813,(R Z5336 u90 90),Z1813,Z1813⟩,⟨(R u116 Z2697 116),(R Z6400 u88 88),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z492,Z3880,(R Z7293 u88 88),Z492⟩,⟨(R (R Z1179 u88 88) u119 119),Z4861,(R (R Z1179 u88 88) u119 119),(R (R Z1179 u88 88) u119 119)⟩,⟨Z2083,(R Z5525 u90 90),Z2083,Z2083⟩,⟨(R u127 Z3045 127),(R Z6594 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z702,Z4142,(R (R (R Z7534 u44 44) u88 88) u108 108),Z702⟩,⟨Z1375,(R Z5019 u76 76),Z1375,Z1375⟩,⟨Z2295,Z5980,Z2295,Z2295⟩,⟨(R u63 Z3241 63),Z6763,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3324,(R (R Z6813 u44 44) u108 108),(R u1 Z12 1)⟩,⟨(R u15 Z726 15),(R Z4200 u90 90),Z7604,(R u15 Z726 15)⟩,⟨(R u32 Z1406 32),Z5073,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2352,(R Z6046 u88 88),Z2352,Z2352⟩⟩,⟨⟨Z161,Z3553,Z6984,Z161⟩,⟨Z922,(R Z4415 u90 90),(R (R Z7803 u44 44) u108 108),Z922⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5229 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2535 113),(R (R Z6215 u44 44) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3737,Z7184,(R u79 Z344 79)⟩,⟨Z1077,(R Z4738 u76 76),Z1077,Z1077⟩,⟨(R u38 Z1875 38),Z5381,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u49 Z2921 49),Z6462,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z567,Z4010,(R (R Z7383 u44 44) u108 108),Z567⟩,⟨Z1273,(R Z4927 u76 76),Z1273,Z1273⟩,⟨Z2131,(R Z5580 u90 90),Z2131,Z2131⟩,⟨(R (R Z3120 u108 108) u128 128),(R (R Z6675 u44 44) u108 108),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3399,(R Z6854 u118 118),(R u65 Z34 65)⟩,⟨(R u79 Z748 79),(R Z4258 u90 90),Z7648,(R u79 Z748 79)⟩,⟨Z1464,(R Z5105 u90 90),Z1464,Z1464⟩,⟨(R u38 Z2368 38),(R Z6094 u118 118),(R u38 Z2368 38),(R u38 Z2368 38)⟩⟩,⟨⟨(R u1 Z207 1),Z3602,(R (R Z7030 u44 44) u108 108),(R u1 Z207 1)⟩,⟨Z961,Z4490,Z961,Z961⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5275,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2575 113),Z6298,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R Z400 u88 88),Z3773,Z7216,(R Z400 u88 88)⟩,⟨Z1093,Z4780,Z1093,Z1093⟩,⟨(R u38 Z1934 38),(R Z5424 u90 90),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2981,Z6512,Z2981,Z2981⟩⟩,⟨⟨(R u15 Z632 15),(R Z4056 u76 76),Z7443,(R u15 Z632 15)⟩,⟨Z1297,(R Z4950 u76 76),Z1297,Z1297⟩,⟨Z2167,Z5763,Z2167,Z2167⟩,⟨Z3177,Z6719,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3456,Z6907,(R u65 Z67 65)⟩,⟨(R u15 Z765 15),Z4305,Z7696,(R u15 Z765 15)⟩,⟨Z1496,Z5155,Z1496,Z1496⟩,⟨(R Z2399 u102 102),Z6128,(R Z2399 u102 102),(R Z2399 u102 102)⟩⟩,⟨⟨Z261,Z3645,(R (R (R Z7090 u44 44) u88 88) u108 108),Z261⟩,⟨Z987,Z4586,Z987,Z987⟩,⟨Z1770,Z5317,Z1770,Z1770⟩,⟨(R u120 (R u116 Z2679 116) 120),(R Z6358 u88 88),(R u120 (R u116 Z2679 116) 120),(R u120 (R u116 Z2679 116) 120)⟩⟩,⟨⟨Z455,Z3860,(R (R Z7252 u44 44) u108 108),Z455⟩,⟨(R (R Z1128 u88 88) u118 118),Z4806,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R u104 Z2010 104),Z5488,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z3016 u90 90),(R (R Z6552 u44 44) u108 108),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z677,(R Z4108 u76 76),(R (R Z7510 u88 88) u118 118),Z677⟩,⟨Z1344,(R Z4984 u76 76),Z1344,Z1344⟩,⟨Z2189,Z5853,Z2189,Z2189⟩,⟨(R (R Z3224 u118 118) u128 128),Z6747,(R (R Z3224 u118 118) u128 128),(R (R Z3224 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3510,(R Z6950 u88 88),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4366,(R Z7746 u118 118),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u32 Z1513 32),Z5204,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R Z2503 u108 108) u128 128),Z6168,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩⟩,⟨⟨(R Z297 u102 102),Z3682,Z7129,(R Z297 u102 102)⟩,⟨Z1038,Z4678,Z1038,Z1038⟩,⟨Z1818,Z5342,Z1818,Z1818⟩,⟨(R u49 Z2719 49),Z6410,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z3886,(R Z7308 u88 88),(R (R Z508 u76 76) u90 90)⟩,⟨Z1185,Z4866,Z1185,Z1185⟩,⟨Z2089,(R Z5543 u90 90),Z2089,Z2089⟩,⟨(R u127 Z3056 127),(R (R Z6611 u44 44) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z707,Z4160,(R (R (R Z7552 u44 44) u88 88) u108 108),Z707⟩,⟨Z1382,(R Z5040 u76 76),Z1382,Z1382⟩,⟨Z2316,Z5990,Z2316,Z2316⟩,⟨(R u127 Z3255 127),(R (R Z6774 u44 44) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3342,(R (R Z6824 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R u15 Z731 15),Z4216,(R (R Z7618 u44 44) u108 108),(R u15 Z731 15)⟩,⟨(R u32 Z1412 32),Z5078,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u38 Z2356 38),Z6056,(R u38 Z2356 38),(R u38 Z2356 38)⟩⟩,⟨⟨Z173,Z3561,(R (R Z6996 u44 44) u108 108),Z173⟩,⟨Z934,(R Z4420 u90 90),(R (R Z7808 u44 44) u108 108),Z934⟩,⟨(R u32 Z1621 32),(R Z5234 u90 90),(R u32 Z1621 32),(R u32 Z1621 32)⟩,⟨(R u113 Z2539 113),(R Z6226 u118 118),(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨Z365,Z3746,(R (R Z7197 u44 44) u108 108),Z365⟩,⟨Z1081,(R Z4749 u76 76),Z1081,Z1081⟩,⟨Z1911,Z5395,Z1911,Z1911⟩,⟨(R u113 Z2940 113),(R (R Z6476 u44 44) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z586,Z4026,(R Z7401 u88 88),Z586⟩,⟨(R Z1283 u90 90),(R Z4932 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2136,Z5591,Z2136,Z2136⟩,⟨(R u63 Z3137 63),(R (R (R Z6684 u44 44) u108 108) u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3420,(R (R Z6874 u44 44) u108 108),(R u1 Z38 1)⟩,⟨(R u79 Z752 79),Z4266,(R (R Z7662 u44 44) u108 108),(R u79 Z752 79)⟩,⟨(R Z1470 u31 31),(R Z5111 u90 90),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2378,Z6102,Z2378,Z2378⟩⟩,⟨⟨(R u65 Z221 65),Z3616,Z7041,(R u65 Z221 65)⟩,⟨Z967,Z4506,Z967,Z967⟩,⟨Z1712,Z5290,Z1712,Z1712⟩,⟨(R u49 Z2606 49),Z6308,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3813,(R (R Z7222 u44 44) u108 108),(R u1 Z415 1)⟩,⟨Z1097,Z4786,Z1097,Z1097⟩,⟨(R u38 Z1944 38),Z5431,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2990,(R Z6528 u118 118),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4066 u76 76) u90 90),(R Z7490 u88 88),(R u79 Z645 79)⟩,⟨Z1301,(R Z4959 u76 76),Z1301,Z1301⟩,⟨Z2171,Z5773,Z2171,Z2171⟩,⟨Z3195,(R Z6729 u118 118),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3465,Z6916,(R u65 Z71 65)⟩,⟨(R u79 Z786 79),Z4310,Z7708,(R u79 Z786 79)⟩,⟨(R u32 Z1501 32),Z5179,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6135,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨(R u38 Z267 38),Z3653,Z7096,(R u38 Z267 38)⟩,⟨(R u116 Z1005 116),Z4634,(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z1774,Z5326,Z1774,Z1774⟩,⟨(R u120 (R u116 Z2686 116) 120),(R Z6366 u88 88),(R u120 (R u116 Z2686 116) 120),(R u120 (R u116 Z2686 116) 120)⟩⟩,⟨⟨Z472,Z3866,Z7264,Z472⟩,⟨Z1141,(R Z4819 u90 90),Z1141,Z1141⟩,⟨(R u104 Z2063 104),Z5504,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u63 Z3023 63),(R Z6563 u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z689,(R Z4116 u76 76),(R (R (R Z7517 u44 44) u88 88) u108 108),Z689⟩,⟨Z1361,(R Z4992 u76 76),Z1361,Z1361⟩,⟨Z2230,(R (R Z5935 u44 44) u108 108),Z2230,Z2230⟩,⟨(R (R Z3229 u118 118) u128 128),Z6751,(R (R Z3229 u118 118) u128 128),(R (R Z3229 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3524,(R (R Z6957 u88 88) u118 118),(R u65 Z130 65)⟩,⟨Z886,(R Z4376 u90 90),(R (R Z7759 u44 44) u108 108),Z886⟩,⟨Z1517,Z5209,Z1517,Z1517⟩,⟨(R u49 Z2518 49),Z6186,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3688,Z7144,(R u15 Z308 15)⟩,⟨Z1052,Z4696,Z1052,Z1052⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),Z5350,(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,⟨(R (R Z2750 u118 118) u119 119),(R (R Z6430 u44 44) u108 108),(R (R Z2750 u118 118) u119 119),(R (R Z2750 u118 118) u119 119)⟩⟩,⟨⟨Z512,(R Z3976 u76 76),(R Z7316 u88 88),Z512⟩,⟨(R u32 Z1193 32),(R Z4905 u76 76),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2096,(R Z5549 u90 90),Z2096,Z2096⟩,⟨(R u127 Z3063 127),(R Z6623 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z712,Z4170,(R (R Z7562 u88 88) u118 118),Z712⟩,⟨Z1390,(R Z5050 u76 76),Z1390,Z1390⟩,⟨Z2327,Z6007,Z2327,Z2327⟩,⟨(R (R u127 (R Z3263 u119 119) 127) u128 128),(R Z6791 u118 118),(R (R u127 (R Z3263 u119 119) 127) u128 128),(R (R u127 (R Z3263 u119 119) 127) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3357,(R Z6837 u118 118),(R u65 Z25 65)⟩,⟨(R u15 Z737 15),Z4232,Z7633,(R u15 Z737 15)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z5084,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2360,Z6062,Z2360,Z2360⟩⟩,⟨⟨Z190,Z3575,Z7010,Z190⟩,⟨Z939,Z4450,Z7814,Z939⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5243,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u49 Z2547 49),Z6248,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R Z378 u40 40),Z3760,(R Z7204 u88 88),(R Z378 u40 40)⟩,⟨Z1085,Z4758,Z1085,Z1085⟩,⟨(R Z1920 u102 102),Z5406,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2952 113),Z6490,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z590 u44 44),Z4034,(R (R Z7409 u88 88) u118 118),(R Z590 u44 44)⟩,⟨Z1289,(R Z4937 u76 76),Z1289,Z1289⟩,⟨Z2144,Z5636,Z2144,Z2144⟩,⟨(R u127 Z3153 127),(R Z6695 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3436,Z6884,(R u1 Z43 1)⟩,⟨(R u79 Z757 79),Z4282,(R (R Z7678 u44 44) u108 108),(R u79 Z757 79)⟩,⟨Z1480,Z5125,Z1480,Z1480⟩,⟨Z2386,Z6110,Z2386,Z2386⟩⟩,⟨⟨(R u65 Z232 65),Z3620,(R (R Z7048 u44 44) u108 108),(R u65 Z232 65)⟩,⟨Z972,Z4564,Z972,Z972⟩,⟨Z1753,Z5301,Z1753,Z1753⟩,⟨(R u49 Z2610 49),(R (R Z6330 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3830,Z7230,(R u65 Z437 65)⟩,⟨Z1108,Z4793,Z1108,Z1108⟩,⟨(R (R u38 Z1950 38) u40 40),Z5465,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨Z3002,Z6535,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z656 79),(R Z4082 u76 76),(R Z7500 u88 88),(R u79 Z656 79)⟩,⟨Z1305,(R (R Z4969 u76 76) u90 90),Z1305,Z1305⟩,⟨Z2181,Z5779,Z2181,Z2181⟩,⟨Z3199,(R Z6734 u88 88),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3491,Z6935,(R u1 Z92 1)⟩,⟨Z811,Z4332,(R (R Z7723 u44 44) u108 108),Z811⟩,⟨Z1505,(R Z5194 u90 90),Z1505,Z1505⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6147,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨Z281,Z3665,Z7106,Z281⟩,⟨(R u116 Z1012 116),Z4652,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z1788,(R Z5332 u90 90),Z1788,Z1788⟩,⟨(R u120 (R u116 Z2690 116) 120),(R Z6386 u88 88),(R u120 (R u116 Z2690 116) 120),(R u120 (R u116 Z2690 116) 120)⟩⟩,⟨⟨Z480,Z3875,(R (R Z7283 u44 44) u108 108),Z480⟩,⟨(R Z1154 u31 31),Z4828,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u104 Z2074 104),(R Z5517 u90 90),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u63 Z3035 63),(R (R Z6582 u44 44) u108 108),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z693,(R Z4134 u90 90),(R Z7523 u88 88),Z693⟩,⟨(R Z1366 u31 31),(R Z5014 u76 76),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R Z2237 u108 108),Z5960,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3235 63),Z6756,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨Z148,Z3531,Z6971,Z148⟩,⟨Z902,(R Z4392 u90 90),Z7765,Z902⟩,⟨Z1535,Z5216,Z1535,Z1535⟩,⟨(R u113 Z2527 113),Z6194,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3704,(R (R Z7158 u44 44) u108 108),(R u15 Z320 15)⟩,⟨Z1063,Z4716,Z1063,Z1063⟩,⟨(R u104 Z1851 104),Z5361,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u38 Z2773 38),(R Z6442 u118 118),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u15 Z530 15),Z3986,(R (R Z7327 u44 44) u108 108),(R u15 Z530 15)⟩,⟨(R Z1205 u56 56),(R Z4911 u76 76),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2108,(R Z5568 u90 90),Z2108,Z2108⟩,⟨(R Z3093 u52 52),(R (R Z6655 u44 44) u108 108),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z716,Z4186,(R (R Z7573 u44 44) u108 108),Z716⟩,⟨(R u32 Z1395 32),(R Z5059 u90 90),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2343,Z6014,Z2343,Z2343⟩,⟨(R u63 Z3270 63),(R Z6796 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3320,(R (R Z6804 u88 88) u118 118),(R u1 Z5 1)⟩,⟨Z721,Z4194,Z7596,Z721⟩,⟨(R u32 Z1401 32),Z5069,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2349,Z6032,Z2349,Z2349⟩⟩,⟨⟨Z158,Z3546,(R Z6980 u118 118),Z158⟩,⟨(R Z914 u90 90),(R Z4408 u90 90),(R (R Z7787 u44 44) u108 108),(R Z914 u90 90)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5225 u90 90),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2532 113),Z6210,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3719,Z7176,(R u79 Z340 79)⟩,⟨Z1074,(R Z4734 u76 76),Z1074,Z1074⟩,⟨Z1871,Z5377,Z1871,Z1871⟩,⟨Z2912,Z6452,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z556 79),(R Z3996 u90 90),Z7352,(R u79 Z556 79)⟩,⟨Z1259,(R Z4922 u76 76),Z1259,Z1259⟩,⟨Z2116,(R Z5576 u90 90),Z2116,Z2116⟩,⟨(R u116 Z3099 116),Z6670,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3394,(R Z6846 u118 118),(R u65 Z30 65)⟩,⟨(R u79 Z745 79),Z4250,Z7644,(R u79 Z745 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z5095,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u38 Z2365 38),(R (R Z6082 u44 44) u108 108),(R u38 Z2365 38),(R u38 Z2365 38)⟩⟩,⟨⟨(R u1 Z200 1),Z3593,(R (R Z7022 u44 44) u108 108),(R u1 Z200 1)⟩,⟨Z950,Z4468,(R (R Z7845 u44 44) u108 108),Z950⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5269,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u116 (R u113 Z2569 113) 116),(R (R Z6276 u44 44) u108 108),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩⟩,⟨⟨(R u104 Z392 104),Z3765,(R (R Z7213 u88 88) u118 118),(R u104 Z392 104)⟩,⟨Z1090,Z4774,Z1090,Z1090⟩,⟨(R u38 Z1931 38),(R Z5418 u90 90),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2965,Z6500,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z622 15),Z4048,Z7436,(R u15 Z622 15)⟩,⟨Z1294,(R Z4946 u76 76),Z1294,Z1294⟩,⟨Z2155,Z5692,Z2155,Z2155⟩,⟨(R u127 Z3165 127),Z6714,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3452,(R Z6903 u88 88),(R u65 Z64 65)⟩,⟨(R u15 Z762 15),Z4296,(R (R Z7692 u44 44) u108 108),(R u15 Z762 15)⟩,⟨Z1492,Z5151,Z1492,Z1492⟩,⟨(R Z2396 u102 102),Z6122,(R Z2396 u102 102),(R Z2396 u102 102)⟩⟩,⟨⟨Z247,Z3641,(R Z7082 u88 88),Z247⟩,⟨Z981,Z4576,Z981,Z981⟩,⟨Z1762,(R Z5313 u90 90),Z1762,Z1762⟩,⟨(R u113 Z2635 113),(R Z6350 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3854,(R Z7246 u118 118),(R u65 Z449 65)⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z4799 u90 90),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R Z2002 u40 40),Z5471,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z3013 u90 90),Z6548,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z669,(R Z4100 u76 76),(R Z7506 u88 88),Z669⟩,⟨Z1314,(R (R Z4975 u76 76) u90 90),Z1314,Z1314⟩,⟨(R Z2186 u108 108),Z5827,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3210,Z6740,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3500,(R Z6947 u88 88),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4354,Z7742,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1510,Z5201,Z1510,Z1510⟩,⟨(R Z2478 u40 40),(R Z6162 u118 118),(R Z2478 u40 40),(R Z2478 u40 40)⟩⟩,⟨⟨Z294,Z3675,Z7117,Z294⟩,⟨Z1031,Z4668,Z1031,Z1031⟩,⟨Z1814,(R Z5338 u90 90),Z1814,Z1814⟩,⟨Z2700,Z6404,Z2700,Z2700⟩⟩,⟨⟨Z503,Z3881,Z7296,Z503⟩,⟨(R (R Z1180 u88 88) u119 119),Z4862,(R (R Z1180 u88 88) u119 119),(R (R Z1180 u88 88) u119 119)⟩,⟨Z2084,(R Z5528 u90 90),Z2084,Z2084⟩,⟨(R u127 Z3049 127),Z6598,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z704,Z4144,(R (R Z7537 u88 88) u118 118),Z704⟩,⟨Z1376,(R Z5020 u76 76),Z1376,Z1376⟩,⟨Z2300,Z5982,Z2300,Z2300⟩,⟨(R u63 Z3242 63),(R Z6765 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3325,Z6817,(R u1 Z18 1)⟩,⟨(R u15 Z727 15),Z4202,(R (R Z7607 u44 44) u108 108),(R u15 Z727 15)⟩,⟨(R u32 Z1407 32),(R Z5074 u90 90),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u38 Z2353 38),Z6050,(R u38 Z2353 38),(R u38 Z2353 38)⟩⟩,⟨⟨Z162,Z3555,(R (R Z6987 u44 44) u108 108),Z162⟩,⟨Z925,(R Z4416 u90 90),Z7804,Z925⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5230 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2536 113),(R (R Z6216 u44 44) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3738,(R Z7188 u88 88),(R u79 Z346 79)⟩,⟨Z1078,(R Z4741 u76 76),Z1078,Z1078⟩,⟨(R u38 Z1879 38),Z5391,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u49 Z2926 49),Z6470,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z568,Z4012,(R (R (R Z7390 u44 44) u108 108) u118 118),Z568⟩,⟨Z1274,(R Z4929 u76 76),Z1274,Z1274⟩,⟨Z2133,(R Z5582 u90 90),Z2133,Z2133⟩,⟨Z3124,(R (R Z6676 u44 44) u108 108),Z3124,Z3124⟩⟩⟩,⟨⟨⟨Z35,Z3412,(R (R Z6858 u44 44) u108 108),Z35⟩,⟨(R u79 Z749 79),(R Z4260 u90 90),(R Z7650 u118 118),(R u79 Z749 79)⟩,⟨Z1465,(R Z5107 u90 90),Z1465,Z1465⟩,⟨Z2371,(R Z6096 u118 118),Z2371,Z2371⟩⟩,⟨⟨(R u1 Z211 1),Z3613,(R Z7032 u118 118),(R u1 Z211 1)⟩,⟨Z964,Z4494,Z964,Z964⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5276,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2576 113),Z6304,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z406,Z3774,Z7217,Z406⟩,⟨Z1094,Z4782,Z1094,Z1094⟩,⟨(R u38 Z1941 38),(R Z5427 u90 90),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2984,(R (R Z6514 u44 44) u108 108),Z2984,Z2984⟩⟩,⟨⟨(R u15 Z633 15),(R Z4058 u76 76),(R (R Z7448 u44 44) u108 108),(R u15 Z633 15)⟩,⟨Z1298,(R Z4951 u76 76),Z1298,Z1298⟩,⟨Z2168,Z5764,Z2168,Z2168⟩,⟨Z3186,Z6720,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3458,Z6909,(R u65 Z68 65)⟩,⟨(R u32 (R u15 Z766 15) 32),Z4306,(R (R Z7700 u44 44) u108 108),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1497,Z5156,Z1497,Z1497⟩,⟨(R Z2400 u102 102),Z6130,(R Z2400 u102 102),(R Z2400 u102 102)⟩⟩,⟨⟨(R u38 Z262 38),Z3647,(R Z7091 u88 88),(R u38 Z262 38)⟩,⟨(R Z996 u52 52),Z4588,(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z1771,Z5320,Z1771,Z1771⟩,⟨(R u120 (R u116 Z2680 116) 120),(R Z6362 u88 88),(R u120 (R u116 Z2680 116) 120),(R u120 (R u116 Z2680 116) 120)⟩⟩,⟨⟨Z459,Z3861,(R Z7255 u118 118),Z459⟩,⟨Z1129,Z4811,Z1129,Z1129⟩,⟨(R Z2029 u119 119),Z5490,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R Z3017 u90 90),Z6554,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z682,(R Z4113 u76 76),(R Z7511 u88 88),Z682⟩,⟨Z1350,(R Z4987 u76 76),Z1350,Z1350⟩,⟨(R Z2212 u44 44),Z5864,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3225 u118 118) u128 128),Z6748,(R (R Z3225 u118 118) u128 128),(R (R Z3225 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3517,(R Z6951 u88 88),(R u65 Z127 65)⟩,⟨Z864,Z4368,Z7747,Z864⟩,⟨(R u32 Z1514 32),Z5206,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u49 Z2509 49),Z6174,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3683,(R (R Z7132 u44 44) u108 108),(R Z298 u102 102)⟩,⟨Z1046,Z4680,Z1046,Z1046⟩,⟨Z1822,Z5344,Z1822,Z1822⟩,⟨(R u113 Z2743 113),Z6412,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3934,(R Z7309 u88 88),(R (R Z509 u76 76) u90 90)⟩,⟨(R u32 Z1187 32),Z4867,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2090,(R Z5544 u90 90),Z2090,Z2090⟩,⟨(R u127 Z3057 127),(R (R Z6612 u44 44) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z708,Z4162,(R (R (R Z7557 u44 44) u88 88) u108 108),Z708⟩,⟨Z1387,(R Z5045 u76 76),Z1387,Z1387⟩,⟨Z2318,Z5991,Z2318,Z2318⟩,⟨(R u127 Z3256 127),Z6775,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3345,Z6825,(R u65 Z22 65)⟩,⟨(R u15 Z732 15),Z4224,(R (R Z7623 u44 44) u108 108),(R u15 Z732 15)⟩,⟨(R u32 Z1413 32),Z5080,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u38 Z2357 38),Z6058,(R u38 Z2357 38),(R u38 Z2357 38)⟩⟩,⟨⟨Z179,Z3564,Z6997,Z179⟩,⟨Z935,Z4432,(R (R (R Z7810 u44 44) u108 108) u118 118),Z935⟩,⟨(R u32 Z1624 32),Z5237,(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨(R u113 Z2540 113),Z6230,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R Z375 u40 40),Z3756,(R Z7200 u118 118),(R Z375 u40 40)⟩,⟨Z1082,Z4751,Z1082,Z1082⟩,⟨Z1912,Z5399,Z1912,Z1912⟩,⟨(R u113 Z2943 113),Z6478,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z587 u44 44),Z4028,(R Z7402 u88 88),(R Z587 u44 44)⟩,⟨(R Z1285 u90 90),(R Z4933 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2141,Z5610,Z2141,Z2141⟩,⟨(R u63 Z3140 63),(R (R Z6686 u44 44) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3432,(R (R (R Z6876 u44 44) u108 108) u118 118),(R u1 Z39 1)⟩,⟨(R u79 Z753 79),Z4268,(R Z7665 u118 118),(R u79 Z753 79)⟩,⟨(R Z1471 u31 31),(R Z5113 u90 90),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2380,Z6103,Z2380,Z2380⟩⟩,⟨⟨(R u65 Z225 65),Z3617,Z7042,(R u65 Z225 65)⟩,⟨Z969,Z4508,Z969,Z969⟩,⟨(R u38 Z1723 38),Z5292,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2607 49),Z6310,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u1 Z424 1),Z3816,Z7226,(R u1 Z424 1)⟩,⟨Z1098,Z4789,Z1098,Z1098⟩,⟨(R (R u38 Z1945 38) u40 40),Z5436,(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨Z2992,Z6530,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4068 u76 76) u90 90),(R Z7491 u88 88),(R u79 Z646 79)⟩,⟨Z1302,(R Z4962 u76 76),Z1302,Z1302⟩,⟨Z2172,Z5774,Z2172,Z2172⟩,⟨Z3196,Z6731,Z3196,Z3196⟩⟩⟩,⟨⟨⟨Z87,Z3467,Z6921,Z87⟩,⟨(R u79 Z788 79),(R Z4314 u90 90),(R Z7710 u118 118),(R u79 Z788 79)⟩,⟨(R u32 Z1502 32),Z5186,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6138,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨Z268,Z3654,Z7097,Z268⟩,⟨(R u116 Z1006 116),Z4636,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z1775,(R Z5327 u90 90),Z1775,Z1775⟩,⟨(R u116 Z2687 116),(R Z6378 u88 88),(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨Z473,Z3868,(R (R Z7267 u44 44) u108 108),Z473⟩,⟨Z1142,(R Z4822 u90 90),Z1142,Z1142⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z5509 u90 90),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u63 Z3024 63),(R Z6564 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z690,(R Z4120 u76 76),(R Z7518 u88 88),Z690⟩,⟨(R Z1362 u31 31),(R Z5000 u76 76),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2231,Z5951,Z2231,Z2231⟩,⟨(R u63 Z3232 63),Z6752,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨Z139,Z3525,(R Z6958 u88 88),Z139⟩,⟨Z887,(R Z4382 u90 90),(R (R (R Z7761 u44 44) u108 108) u118 118),Z887⟩,⟨Z1519,Z5210,Z1519,Z1519⟩,⟨(R u49 Z2524 49),Z6188,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3697,Z7146,(R u15 Z309 15)⟩,⟨Z1053,Z4704,Z1053,Z1053⟩,⟨(R u104 Z1845 104),Z5351,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u38 Z2761 38),(R (R Z6431 u44 44) u108 108),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u15 Z513 15),Z3978,(R Z7319 u88 88),(R u15 Z513 15)⟩,⟨Z1194,(R (R Z4907 u76 76) u90 90),Z1194,Z1194⟩,⟨Z2104,(R Z5550 u90 90),Z2104,Z2104⟩,⟨Z3068,(R Z6624 u118 118),Z3068,Z3068⟩⟩,⟨⟨Z713,Z4174,(R (R Z7566 u88 88) u118 118),Z713⟩,⟨Z1392,(R Z5052 u76 76),Z1392,Z1392⟩,⟨Z2329,(R (R Z6010 u44 44) u108 108),Z2329,Z2329⟩,⟨(R u63 Z3265 63),(R Z6793 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3359,Z6838,(R u65 Z26 65)⟩,⟨(R (R u15 Z741 15) u31 31),Z4238,Z7635,(R (R u15 Z741 15) u31 31)⟩,⟨(R (R Z1442 u90 90) u96 96),Z5086,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2361,Z6066,Z2361,Z2361⟩⟩,⟨⟨(R Z191 u76 76),Z3578,(R (R Z7011 u44 44) u108 108),(R Z191 u76 76)⟩,⟨Z940,Z4452,(R (R Z7833 u44 44) u108 108),Z940⟩,⟨(R u32 (R Z1630 u31 31) 32),Z5245,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u49 Z2548 49),Z6252,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R Z379 u40 40),Z3761,(R Z7205 u88 88),(R Z379 u40 40)⟩,⟨Z1086,Z4767,Z1086,Z1086⟩,⟨(R Z1922 u102 102),Z5408,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2953 113),Z6492,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z591 u44 44),Z4036,Z7411,(R Z591 u44 44)⟩,⟨Z1290,(R (R Z4938 u76 76) u90 90),Z1290,Z1290⟩,⟨Z2145,Z5643,Z2145,Z2145⟩,⟨(R u127 Z3154 127),Z6698,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3437,(R Z6887 u88 88),(R u1 Z44 1)⟩,⟨Z758,Z4288,(R (R (R Z7680 u44 44) u108 108) u118 118),Z758⟩,⟨Z1481,Z5128,Z1481,Z1481⟩,⟨Z2387,(R Z6114 u88 88),Z2387,Z2387⟩⟩,⟨⟨(R u65 Z233 65),Z3632,Z7052,(R u65 Z233 65)⟩,⟨Z973,Z4566,Z973,Z973⟩,⟨Z1758,Z5305,Z1758,Z1758⟩,⟨(R u116 (R u113 Z2622 113) 116),(R (R Z6332 u44 44) u108 108),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨(R u65 Z440 65),Z3842,(R (R Z7233 u44 44) u108 108),(R u65 Z440 65)⟩,⟨Z1110,Z4794,Z1110,Z1110⟩,⟨Z1977,Z5466,Z1977,Z1977⟩,⟨Z3003,Z6538,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z657 79),(R Z4084 u76 76),(R Z7501 u88 88),(R u79 Z657 79)⟩,⟨Z1306,(R (R Z4971 u76 76) u90 90),Z1306,Z1306⟩,⟨Z2182,Z5785,Z2182,Z2182⟩,⟨Z3200,Z6735,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3493,Z6936,(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4342,(R (R (R Z7725 u44 44) u108 108) u118 118),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1506,Z5195,Z1506,Z1506⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6150 u44 44) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨Z284,Z3666,Z7107,Z284⟩,⟨(R u116 Z1016 116),Z4654,(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z1791,(R Z5333 u90 90),Z1791,Z1791⟩,⟨(R u120 (R u116 Z2691 116) 120),(R Z6388 u88 88),(R u120 (R u116 Z2691 116) 120),(R u120 (R u116 Z2691 116) 120)⟩⟩,⟨⟨Z483,Z3876,(R (R (R Z7285 u44 44) u108 108) u118 118),Z483⟩,⟨Z1167,Z4836,Z1167,Z1167⟩,⟨(R u120 (R u104 Z2075 104) 120),(R Z5519 u90 90),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u63 Z3036 63),(R (R Z6583 u44 44) u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z694,(R Z4136 u90 90),(R (R (R Z7526 u44 44) u88 88) u108 108),Z694⟩,⟨Z1369,(R Z5015 u76 76),Z1369,Z1369⟩,⟨(R Z2238 u108 108),Z5962,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3237 63),(R (R Z6759 u44 44) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z150,Z3536,Z6972,Z150⟩,⟨Z903,(R Z4396 u90 90),(R Z7768 u118 118),Z903⟩,⟨Z1536,Z5218,Z1536,Z1536⟩,⟨(R u113 Z2528 113),Z6195,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3706,(R (R Z7163 u44 44) u108 108),(R u79 Z328 79)⟩,⟨Z1064,Z4718,Z1064,Z1064⟩,⟨(R u116 Z1854 116),Z5362,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R Z2775 u56 56),(R Z6444 u118 118),(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨(R u15 Z531 15),Z3987,(R (R Z7338 u44 44) u108 108),(R u15 Z531 15)⟩,⟨Z1235,(R Z4917 u76 76),Z1235,Z1235⟩,⟨Z2109,(R Z5570 u90 90),Z2109,Z2109⟩,⟨(R Z3094 u44 44),(R (R Z6656 u44 44) u108 108),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z717,Z4188,Z7577,Z717⟩,⟨Z1397,Z5061,Z1397,Z1397⟩,⟨Z2344,Z6015,Z2344,Z2344⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z6797 u88 88),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3321,(R Z6805 u88 88),(R u1 Z6 1)⟩,⟨Z722,Z4196,(R (R Z7600 u44 44) u108 108),Z722⟩,⟨Z1404,Z5071,Z1404,Z1404⟩,⟨(R u38 Z2350 38),Z6034,(R u38 Z2350 38),(R u38 Z2350 38)⟩⟩,⟨⟨Z159,Z3547,Z6982,Z159⟩,⟨(R Z915 u90 90),(R Z4413 u90 90),(R (R (R Z7789 u44 44) u108 108) u118 118),(R Z915 u90 90)⟩,⟨(R Z1550 u96 96),(R Z5227 u90 90),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2533 113),Z6211,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3733,Z7177,(R u79 Z341 79)⟩,⟨Z1075,(R Z4735 u76 76),Z1075,Z1075⟩,⟨(R u38 Z1873 38),Z5378,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2914 49),Z6454,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z557 79),Z3998,Z7354,(R u79 Z557 79)⟩,⟨Z1260,(R (R Z4923 u76 76) u90 90),Z1260,Z1260⟩,⟨Z2125,(R Z5577 u90 90),Z2125,Z2125⟩,⟨(R u116 Z3106 116),Z6672,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3395,Z6848,(R u65 Z31 65)⟩,⟨(R u79 Z746 79),Z4254,Z7646,(R u79 Z746 79)⟩,⟨Z1447,(R Z5102 u90 90),Z1447,Z1447⟩,⟨(R u38 Z2366 38),(R (R Z6083 u44 44) u108 108),(R u38 Z2366 38),(R u38 Z2366 38)⟩⟩,⟨⟨(R u1 Z201 1),Z3595,(R (R Z7027 u44 44) u108 108),(R u1 Z201 1)⟩,⟨Z951,Z4476,(R (R (R Z7848 u44 44) u108 108) u118 118),Z951⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5270,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6292,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩⟩,⟨⟨(R u104 Z394 104),Z3769,(R Z7214 u88 88),(R u104 Z394 104)⟩,⟨Z1091,Z4777,Z1091,Z1091⟩,⟨(R u38 Z1932 38),(R Z5419 u90 90),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2977,Z6504,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z630 15),(R Z4052 u76 76),(R (R Z7439 u44 44) u108 108),(R u15 Z630 15)⟩,⟨Z1295,(R Z4947 u76 76),Z1295,Z1295⟩,⟨Z2156,Z5703,Z2156,Z2156⟩,⟨(R u127 Z3166 127),Z6715,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3454,Z6905,(R u65 Z65 65)⟩,⟨(R u15 Z763 15),Z4298,Z7693,(R u15 Z763 15)⟩,⟨Z1494,Z5152,Z1494,Z1494⟩,⟨Z2397,Z6123,Z2397,Z2397⟩⟩,⟨⟨(R u38 Z256 38),Z3642,(R Z7083 u88 88),(R u38 Z256 38)⟩,⟨Z982,Z4582,Z982,Z982⟩,⟨(R Z1763 u102 102),Z5314,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2636 113),(R Z6354 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3855,Z7247,(R u65 Z450 65)⟩,⟨(R (R Z1126 u88 88) u118 118),Z4800,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u104 Z2004 104),Z5472,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z3014 u90 90),(R (R Z6550 u44 44) u108 108),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z671,(R Z4104 u76 76),(R (R (R Z7507 u44 44) u88 88) u108 108),Z671⟩,⟨Z1341,(R (R Z4977 u76 76) u90 90),Z1341,Z1341⟩,⟨Z2187,Z5833,Z2187,Z2187⟩,⟨Z3213,(R (R Z6743 u44 44) u108 108),Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3501,(R Z6948 u88 88),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4356,(R (R Z7743 u44 44) u108 108),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u32 Z1511 32),Z5202,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6164 u118 118),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩⟩,⟨⟨(R Z295 u102 102),Z3677,(R (R Z7123 u44 44) u108 108),(R Z295 u102 102)⟩,⟨Z1032,Z4672,Z1032,Z1032⟩,⟨Z1815,(R Z5339 u90 90),Z1815,Z1815⟩,⟨(R u49 Z2706 49),Z6406,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z3882,(R (R Z7302 u44 44) u108 108),(R (R Z506 u76 76) u90 90)⟩,⟨Z1183,Z4863,Z1183,Z1183⟩,⟨Z2086,(R Z5530 u90 90),Z2086,Z2086⟩,⟨(R u127 Z3050 127),Z6607,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z705,Z4152,(R (R (R Z7541 u44 44) u88 88) u108 108),Z705⟩,⟨Z1377,(R Z5031 u76 76),Z1377,Z1377⟩,⟨Z2304,Z5984,Z2304,Z2304⟩,⟨(R u63 (R Z3247 u31 31) 63),Z6767,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3326,Z6819,(R u65 Z19 65)⟩,⟨(R u15 Z728 15),Z4204,Z7608,(R u15 Z728 15)⟩,⟨Z1410,Z5075,Z1410,Z1410⟩,⟨Z2354,Z6052,Z2354,Z2354⟩⟩,⟨⟨Z164,Z3559,(R Z6990 u118 118),Z164⟩,⟨Z926,(R Z4418 u90 90),(R Z7806 u118 118),Z926⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5231 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2537 113),Z6218,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z349,Z3739,Z7190,Z349⟩,⟨Z1079,(R Z4744 u76 76),Z1079,Z1079⟩,⟨Z1891,Z5392,Z1891,Z1891⟩,⟨(R u49 Z2930 49),Z6472,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z576,Z4018,(R Z7398 u88 88),Z576⟩,⟨Z1277,(R Z4930 u76 76),Z1277,Z1277⟩,⟨Z2134,(R Z5583 u90 90),Z2134,Z2134⟩,⟨(R u63 Z3127 63),(R (R (R Z6682 u44 44) u108 108) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3417,(R Z6861 u118 118),(R u1 Z36 1)⟩,⟨(R u79 Z750 79),Z4262,Z7651,(R u79 Z750 79)⟩,⟨(R Z1468 u31 31),(R Z5108 u90 90),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨Z2375,Z6098,Z2375,Z2375⟩⟩,⟨⟨(R u1 Z212 1),Z3614,(R Z7036 u118 118),(R u1 Z212 1)⟩,⟨Z965,Z4498,Z965,Z965⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5285,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2577 113),Z6306,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3810,Z7218,(R u1 Z411 1)⟩,⟨Z1095,Z4784,Z1095,Z1095⟩,⟨(R u38 Z1942 38),(R Z5429 u90 90),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2987,(R (R Z6516 u44 44) u108 108),Z2987,Z2987⟩⟩,⟨⟨(R u15 Z634 15),(R Z4060 u76 76),(R (R (R Z7481 u44 44) u108 108) u118 118),(R u15 Z634 15)⟩,⟨Z1299,(R (R Z4952 u76 76) u90 90),Z1299,Z1299⟩,⟨Z2169,Z5767,Z2169,Z2169⟩,⟨Z3188,Z6721,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3460,(R (R Z6912 u44 44) u108 108),(R u65 Z69 65)⟩,⟨(R u15 Z767 15),Z4307,(R Z7703 u118 118),(R u15 Z767 15)⟩,⟨Z1499,Z5174,Z1499,Z1499⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6132,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨(R u38 Z263 38),Z3649,(R Z7094 u88 88),(R u38 Z263 38)⟩,⟨Z998,Z4624,Z998,Z998⟩,⟨Z1772,Z5323,Z1772,Z1772⟩,⟨(R u120 (R u116 Z2684 116) 120),(R Z6363 u88 88),(R u120 (R u116 Z2684 116) 120),(R u120 (R u116 Z2684 116) 120)⟩⟩,⟨⟨Z460,Z3863,Z7256,Z460⟩,⟨Z1130,(R Z4813 u90 90),Z1130,Z1130⟩,⟨(R u104 Z2061 104),Z5492,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3018,Z6555,Z3018,Z3018⟩⟩,⟨⟨Z683,(R Z4114 u76 76),(R Z7512 u88 88),Z683⟩,⟨Z1355,(R Z4989 u76 76),Z1355,Z1355⟩,⟨(R Z2214 u44 44),Z5879,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3226 u128 128),Z6749,(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3519,(R (R (R Z6954 u44 44) u88 88) u108 108),(R u65 Z128 65)⟩,⟨Z875,(R Z4372 u90 90),(R (R Z7754 u44 44) u108 108),Z875⟩,⟨(R u32 Z1515 32),Z5207,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u49 Z2511 49),(R Z6178 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R Z299 u102 102),Z3684,Z7136,(R Z299 u102 102)⟩,⟨Z1048,Z4692,Z1048,Z1048⟩,⟨(R (R (R Z1839 u40 40) u44 44) u52 52),Z5345,(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z1839 u40 40) u44 44) u52 52)⟩,⟨(R u113 Z2744 113),Z6414,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z510 u90 90),Z3959,(R Z7310 u88 88),(R Z510 u90 90)⟩,⟨Z1188,Z4890,Z1188,Z1188⟩,⟨Z2093,(R Z5546 u90 90),Z2093,Z2093⟩,⟨(R u127 Z3061 127),Z6615,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z710,Z4164,(R (R (R (R Z7559 u44 44) u88 88) u108 108) u118 118),Z710⟩,⟨Z1388,(R Z5047 u76 76),Z1388,Z1388⟩,⟨Z2319,Z5992,Z2319,Z2319⟩,⟨(R u127 Z3258 127),(R Z6779 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3351,(R Z6827 u118 118),(R u65 Z23 65)⟩,⟨(R u15 Z734 15),Z4226,(R (R (R Z7625 u44 44) u108 108) u118 118),(R u15 Z734 15)⟩,⟨Z1414,Z5082,Z1414,Z1414⟩,⟨Z2358,Z6059,Z2358,Z2358⟩⟩,⟨⟨(R Z188 u76 76),Z3566,(R Z6999 u118 118),(R Z188 u76 76)⟩,⟨Z936,Z4440,(R (R Z7811 u44 44) u108 108),Z936⟩,⟨(R u32 (R Z1627 u31 31) 32),Z5239,(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨Z2541,Z6232,Z2541,Z2541⟩⟩,⟨⟨(R Z376 u40 40),Z3758,(R Z7202 u88 88),(R Z376 u40 40)⟩,⟨Z1083,Z4752,Z1083,Z1083⟩,⟨(R Z1918 u102 102),Z5402,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2946 113),(R Z6486 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z588 u44 44),Z4030,(R (R (R Z7406 u44 44) u88 88) u108 108),(R Z588 u44 44)⟩,⟨(R Z1286 u90 90),(R Z4935 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2142,Z5611,Z2142,Z2142⟩,⟨(R u127 Z3151 127),(R (R Z6687 u44 44) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3433,(R (R Z6877 u44 44) u108 108),(R u1 Z40 1)⟩,⟨(R u79 Z754 79),Z4274,(R (R Z7673 u44 44) u108 108),(R u79 Z754 79)⟩,⟨Z1478,(R Z5114 u90 90),Z1478,Z1478⟩,⟨Z2381,Z6107,Z2381,Z2381⟩⟩,⟨⟨(R u65 Z226 65),Z3618,Z7043,(R u65 Z226 65)⟩,⟨Z970,Z4512,Z970,Z970⟩,⟨(R u38 Z1725 38),Z5296,(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R u49 Z2608 49),Z6311,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3817,Z7227,(R u1 Z426 1)⟩,⟨Z1100,Z4791,Z1100,Z1100⟩,⟨(R (R u38 Z1946 38) u40 40),Z5444,(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨Z2994,Z6532,Z2994,Z2994⟩⟩,⟨⟨(R u79 Z647 79),(R Z4072 u76 76),(R Z7492 u88 88),(R u79 Z647 79)⟩,⟨Z1303,(R Z4964 u76 76),Z1303,Z1303⟩,⟨Z2179,Z5775,Z2179,Z2179⟩,⟨Z3197,Z6732,Z3197,Z3197⟩⟩⟩,⟨⟨⟨Z88,Z3488,(R (R Z6927 u44 44) u108 108),Z88⟩,⟨(R u79 Z793 79),(R Z4316 u90 90),Z7711,(R u79 Z793 79)⟩,⟨(R u32 Z1503 32),Z5188,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6139,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨Z275,Z3656,Z7098,Z275⟩,⟨Z1010,Z4644,Z1010,Z1010⟩,⟨Z1785,(R Z5328 u90 90),Z1785,Z1785⟩,⟨(R u116 Z2688 116),(R (R (R Z6382 u44 44) u88 88) u108 108),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z475,Z3873,(R Z7270 u118 118),Z475⟩,⟨(R Z1150 u31 31),(R Z4824 u90 90),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R u120 (R u104 Z2066 104) 120),(R Z5514 u90 90),(R u120 (R u104 Z2066 104) 120),(R u120 (R u104 Z2066 104) 120)⟩,⟨(R u63 Z3025 63),Z6566,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z691,Z4126,(R (R Z7520 u88 88) u118 118),Z691⟩,⟨(R Z1363 u31 31),(R Z5001 u76 76),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2235,Z5958,Z2235,Z2235⟩,⟨(R u63 Z3233 63),Z6753,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z141,Z3527,Z6960,Z141⟩,⟨Z888,(R Z4384 u90 90),(R (R Z7762 u44 44) u108 108),Z888⟩,⟨Z1525,Z5212,Z1525,Z1525⟩,⟨(R u113 Z2525 113),Z6190,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3699,(R (R Z7147 u44 44) u108 108),(R u15 Z314 15)⟩,⟨Z1058,Z4708,Z1058,Z1058⟩,⟨(R u116 Z1847 116),Z5353,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2762,(R (R Z6432 u44 44) u108 108),Z2762,Z2762⟩⟩,⟨⟨(R u15 Z518 15),Z3982,Z7320,(R u15 Z518 15)⟩,⟨(R u32 Z1196 32),(R Z4908 u76 76),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2105,(R Z5564 u90 90),Z2105,Z2105⟩,⟨Z3071,Z6628,Z3071,Z3071⟩⟩,⟨⟨Z714,Z4176,Z7567,Z714⟩,⟨Z1393,(R Z5056 u76 76),Z1393,Z1393⟩,⟨Z2330,(R (R Z6011 u44 44) u108 108),Z2330,Z2330⟩,⟨(R u63 Z3267 63),(R Z6794 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3372,Z6840,(R u65 Z27 65)⟩,⟨(R u79 Z742 79),Z4240,(R (R Z7638 u44 44) u108 108),(R u79 Z742 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z5087,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u38 Z2362 38),Z6070,(R u38 Z2362 38),(R u38 Z2362 38)⟩⟩,⟨⟨(R Z192 u76 76),Z3579,Z7012,(R Z192 u76 76)⟩,⟨Z941,Z4454,(R (R (R Z7835 u44 44) u108 108) u118 118),Z941⟩,⟨(R u32 (R Z1631 u31 31) 32),Z5246,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u49 Z2549 49),Z6255,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u104 Z383 104),Z3762,(R Z7206 u88 88),(R u104 Z383 104)⟩,⟨Z1087,Z4768,Z1087,Z1087⟩,⟨Z1923,Z5413,Z1923,Z1923⟩,⟨(R u113 Z2955 113),Z6494,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z618,Z4042,Z7412,Z618⟩,⟨Z1291,(R Z4939 u76 76),Z1291,Z1291⟩,⟨Z2146,Z5648,Z2146,Z2146⟩,⟨(R u127 Z3162 127),(R Z6710 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3445,Z6890,(R u1 Z45 1)⟩,⟨(R u15 Z759 15),Z4290,(R (R Z7681 u44 44) u108 108),(R u15 Z759 15)⟩,⟨Z1482,Z5134,Z1482,Z1482⟩,⟨Z2390,(R Z6116 u88 88),Z2390,Z2390⟩⟩,⟨⟨(R u65 Z237 65),Z3633,Z7057,(R u65 Z237 65)⟩,⟨Z975,Z4568,Z975,Z975⟩,⟨(R Z1759 u102 102),Z5308,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6334,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R u65 Z441 65),Z3847,(R Z7236 u118 118),(R u65 Z441 65)⟩,⟨Z1119,Z4795,Z1119,Z1119⟩,⟨Z1990,Z5467,Z1990,Z1990⟩,⟨Z3005,Z6539,Z3005,Z3005⟩⟩,⟨⟨(R u79 Z658 79),(R Z4092 u76 76),(R Z7502 u88 88),(R u79 Z658 79)⟩,⟨Z1307,(R (R Z4972 u76 76) u90 90),Z1307,Z1307⟩,⟨(R Z2183 u108 108),Z5788,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3201,Z6736,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3495,(R (R Z6941 u44 44) u108 108),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4344,(R (R Z7726 u44 44) u108 108),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1507,Z5196,Z1507,Z1507⟩,⟨Z2454,(R (R Z6151 u44 44) u108 108),Z2454,Z2454⟩⟩,⟨⟨Z285,Z3670,Z7108,Z285⟩,⟨(R Z1017 u88 88),Z4656,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z1808,(R Z5334 u90 90),Z1808,Z1808⟩,⟨(R u120 (R u116 Z2692 116) 120),(R (R Z6394 u88 88) u118 118),(R u120 (R u116 Z2692 116) 120),(R u120 (R u116 Z2692 116) 120)⟩⟩,⟨⟨Z484,Z3878,(R (R Z7286 u44 44) u108 108),Z484⟩,⟨(R Z1176 u88 88),Z4839,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z5520 u90 90),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u63 Z3037 63),(R (R Z6584 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z695,Z4138,(R Z7527 u88 88),Z695⟩,⟨Z1370,(R Z5016 u76 76),Z1370,Z1370⟩,⟨(R Z2240 u108 108),(R Z5974 u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3238 63),Z6760,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨Z152,Z3538,Z6974,Z152⟩,⟨(R Z911 u90 90),(R Z4400 u90 90),(R (R Z7771 u44 44) u108 108),(R Z911 u90 90)⟩,⟨Z1546,Z5220,Z1546,Z1546⟩,⟨(R u113 Z2529 113),Z6198,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3710,(R (R (R Z7165 u44 44) u108 108) u118 118),(R u79 Z331 79)⟩,⟨Z1070,Z4720,Z1070,Z1070⟩,⟨(R u116 (R u104 Z1856 104) 116),Z5374,(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨(R u63 Z2820 63),Z6446,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z550 79),Z3988,Z7342,(R u79 Z550 79)⟩,⟨Z1236,(R Z4919 u76 76),Z1236,Z1236⟩,⟨Z2110,(R Z5571 u90 90),Z2110,Z2110⟩,⟨(R (R Z3095 u44 44) u52 52),Z6658,(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨Z718,Z4189,(R (R Z7583 u44 44) u108 108),Z718⟩,⟨Z1398,Z5063,Z1398,Z1398⟩,⟨Z2345,(R Z6022 u118 118),Z2345,Z2345⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z6800 u88 88),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3323,Z6807,(R u1 Z9 1)⟩,⟨Z723,(R Z4198 u90 90),Z7601,Z723⟩,⟨(R u32 Z1405 32),Z5072,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2351,Z6042,Z2351,Z2351⟩⟩,⟨⟨Z160,Z3551,Z6983,Z160⟩,⟨Z917,(R Z4414 u90 90),(R (R Z7790 u44 44) u108 108),Z917⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z5228 u90 90),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2534 113),(R (R Z6214 u44 44) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3735,(R (R Z7183 u44 44) u108 108),(R u79 Z343 79)⟩,⟨Z1076,(R (R Z4737 u76 76) u90 90),Z1076,Z1076⟩,⟨(R u38 Z1874 38),Z5380,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u49 Z2920 49),Z6455,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z562 u76 76),Z4002,(R (R Z7357 u44 44) u108 108),(R Z562 u76 76)⟩,⟨Z1261,(R Z4924 u76 76),Z1261,Z1261⟩,⟨Z2130,(R Z5579 u90 90),Z2130,Z2130⟩,⟨(R u116 Z3112 116),(R (R Z6674 u44 44) u108 108),(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3397,(R (R Z6851 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R u79 Z747 79),Z4256,(R (R Z7647 u44 44) u108 108),(R u79 Z747 79)⟩,⟨Z1452,(R Z5103 u90 90),Z1452,Z1452⟩,⟨Z2367,(R (R Z6084 u44 44) u108 108),Z2367,Z2367⟩⟩,⟨⟨(R u1 Z206 1),Z3596,(R (R (R Z7029 u44 44) u108 108) u118 118),(R u1 Z206 1)⟩,⟨Z960,Z4488,(R Z7851 u118 118),Z960⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5273,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u116 (R u113 Z2571 113) 116),(R Z6294 u88 88),(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩⟩,⟨⟨(R u104 Z397 104),Z3771,Z7215,(R u104 Z397 104)⟩,⟨Z1092,Z4778,Z1092,Z1092⟩,⟨(R u38 Z1933 38),(R Z5421 u90 90),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2978,Z6510,Z2978,Z2978⟩⟩,⟨⟨(R u15 Z631 15),(R Z4054 u76 76),(R Z7442 u118 118),(R u15 Z631 15)⟩,⟨Z1296,(R Z4948 u76 76),Z1296,Z1296⟩,⟨(R Z2158 u44 44),Z5761,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3175,(R Z6717 u88 88),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3455,Z6906,(R u65 Z66 65)⟩,⟨(R u32 (R u15 Z764 15) 32),Z4300,(R Z7695 u118 118),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1495,Z5153,Z1495,Z1495⟩,⟨(R Z2398 u102 102),Z6126,(R Z2398 u102 102),(R Z2398 u102 102)⟩⟩,⟨⟨(R u38 Z260 38),Z3644,(R Z7084 u88 88),(R u38 Z260 38)⟩,⟨Z984,Z4584,Z984,Z984⟩,⟨Z1765,Z5315,Z1765,Z1765⟩,⟨(R u120 (R u116 Z2678 116) 120),(R Z6356 u88 88),(R u120 (R u116 Z2678 116) 120),(R u120 (R u116 Z2678 116) 120)⟩⟩,⟨⟨(R u65 Z452 65),Z3858,Z7249,(R u65 Z452 65)⟩,⟨(R Z1127 u118 118),Z4803,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u104 Z2007 104),Z5481,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z3015 u90 90),(R (R Z6551 u44 44) u108 108),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z676,(R Z4106 u76 76),(R Z7508 u88 88),Z676⟩,⟨Z1343,(R Z4981 u76 76),Z1343,Z1343⟩,⟨(R Z2188 u108 108),Z5849,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3222,(R Z6746 u118 118),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3505,(R Z6949 u88 88),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4364,Z7744,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u32 Z1512 32),Z5203,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u104 Z2495 104),Z6166,(R u104 Z2495 104),(R u104 Z2495 104)⟩⟩,⟨⟨(R Z296 u102 102),Z3680,Z7127,(R Z296 u102 102)⟩,⟨Z1037,Z4676,Z1037,Z1037⟩,⟨Z1817,Z5340,Z1817,Z1817⟩,⟨(R u49 Z2707 49),Z6408,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z507 u76 76),Z3884,(R Z7307 u88 88),(R Z507 u76 76)⟩,⟨(R u32 Z1184 32),Z4864,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2087,(R Z5531 u90 90),Z2087,Z2087⟩,⟨(R u127 Z3051 127),(R (R Z6610 u44 44) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z706,Z4158,(R (R Z7544 u88 88) u118 118),Z706⟩,⟨Z1381,(R Z5034 u76 76),Z1381,Z1381⟩,⟨Z2312,Z5988,Z2312,Z2312⟩,⟨(R u127 Z3253 127),Z6769,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3327,Z6821,(R u65 Z20 65)⟩,⟨(R u15 Z730 15),Z4214,Z7611,(R u15 Z730 15)⟩,⟨(R u32 Z1411 32),Z5076,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨Z2355,Z6054,Z2355,Z2355⟩⟩,⟨⟨Z165,Z3560,Z6993,Z165⟩,⟨Z927,(R Z4419 u90 90),Z7807,Z927⟩,⟨(R u32 Z1617 32),(R Z5233 u90 90),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u113 Z2538 113),Z6219,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z353,Z3741,Z7191,Z353⟩,⟨Z1080,(R Z4747 u76 76),Z1080,Z1080⟩,⟨Z1897,Z5393,Z1897,Z1897⟩,⟨(R u49 Z2932 49),(R (R Z6474 u44 44) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z579,Z4024,(R Z7400 u88 88),Z579⟩,⟨(R Z1282 u90 90),(R Z4931 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2135,(R Z5586 u90 90),Z2135,Z2135⟩,⟨(R u63 Z3128 63),(R (R (R Z6683 u44 44) u108 108) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3418,(R (R Z6869 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R u79 Z751 79),Z4264,(R (R Z7655 u44 44) u108 108),(R u79 Z751 79)⟩,⟨(R Z1469 u31 31),(R Z5110 u90 90),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2377,Z6100,Z2377,Z2377⟩⟩,⟨⟨(R u1 Z213 1),Z3615,(R Z7039 u88 88),(R u1 Z213 1)⟩,⟨Z966,Z4500,Z966,Z966⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5288,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2594,Z6307,Z2594,Z2594⟩⟩,⟨⟨(R u1 Z414 1),Z3811,Z7219,(R u1 Z414 1)⟩,⟨Z1096,(R Z4785 u90 90),Z1096,Z1096⟩,⟨(R u38 Z1943 38),(R Z5430 u90 90),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2989,(R Z6526 u118 118),Z2989,Z2989⟩⟩,⟨⟨Z643,(R Z4062 u76 76),(R Z7489 u88 88),Z643⟩,⟨Z1300,(R Z4956 u76 76),Z1300,Z1300⟩,⟨Z2170,Z5772,Z2170,Z2170⟩,⟨Z3194,(R (R Z6726 u44 44) u108 108),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3462,(R Z6915 u118 118),(R u65 Z70 65)⟩,⟨(R u32 (R u15 Z768 15) 32),Z4308,(R (R Z7707 u44 44) u108 108),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1500,Z5177,Z1500,Z1500⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6134,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨(R u38 Z265 38),Z3651,Z7095,(R u38 Z265 38)⟩,⟨(R u116 Z1000 116),Z4628,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z1773,Z5325,Z1773,Z1773⟩,⟨(R u120 (R u116 Z2685 116) 120),(R Z6364 u88 88),(R u120 (R u116 Z2685 116) 120),(R u120 (R u116 Z2685 116) 120)⟩⟩,⟨⟨Z471,Z3864,(R (R Z7260 u44 44) u108 108),Z471⟩,⟨Z1132,(R Z4816 u90 90),Z1132,Z1132⟩,⟨(R u120 (R u104 Z2062 104) 120),Z5493,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u63 Z3019 63),(R Z6562 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z688,(R Z4115 u76 76),(R Z7514 u88 88),Z688⟩,⟨Z1356,(R Z4990 u76 76),Z1356,Z1356⟩,⟨Z2229,(R Z5899 u88 88),Z2229,Z2229⟩,⟨(R (R Z3227 u118 118) u128 128),(R Z6750 u88 88),(R (R Z3227 u118 118) u128 128),(R (R Z3227 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3521,(R Z6955 u88 88),(R u65 Z129 65)⟩,⟨Z885,(R Z4374 u90 90),Z7758,Z885⟩,⟨(R u32 Z1516 32),(R Z5208 u90 90),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2515 49),Z6184,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨Z300,Z3686,(R (R Z7140 u44 44) u108 108),Z300⟩,⟨Z1051,Z4694,Z1051,Z1051⟩,⟨(R (R Z1840 u40 40) u44 44),Z5348,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u113 Z2745 113),Z6418,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z3974 u76 76),(R (R (R Z7315 u44 44) u88 88) u108 108),(R (R Z511 u76 76) u90 90)⟩,⟨(R u32 Z1190 32),(R Z4904 u76 76),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2095,(R Z5547 u90 90),Z2095,Z2095⟩,⟨(R u127 Z3062 127),(R Z6622 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z711,Z4168,(R (R (R Z7560 u44 44) u88 88) u108 108),Z711⟩,⟨Z1389,(R Z5049 u76 76),Z1389,Z1389⟩,⟨Z2326,Z6006,Z2326,Z2326⟩,⟨(R u127 Z3259 127),(R (R Z6788 u44 44) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3352,(R (R Z6834 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R u15 Z735 15),Z4228,(R (R Z7626 u44 44) u108 108),(R u15 Z735 15)⟩,⟨Z1429,Z5083,Z1429,Z1429⟩,⟨(R u38 Z2359 38),Z6060,(R u38 Z2359 38),(R u38 Z2359 38)⟩⟩,⟨⟨(R Z189 u76 76),Z3572,(R (R Z7004 u44 44) u108 108),(R Z189 u76 76)⟩,⟨Z938,Z4444,(R Z7813 u118 118),Z938⟩,⟨(R u32 (R Z1628 u31 31) 32),Z5240,(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨(R u49 Z2546 49),Z6244,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R Z377 u40 40),Z3759,(R Z7203 u88 88),(R Z377 u40 40)⟩,⟨Z1084,(R Z4754 u90 90),Z1084,Z1084⟩,⟨(R Z1919 u102 102),Z5404,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2947 113),(R Z6488 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z589 u44 44),Z4032,(R Z7407 u88 88),(R Z589 u44 44)⟩,⟨Z1287,(R Z4936 u76 76),Z1287,Z1287⟩,⟨Z2143,Z5615,Z2143,Z2143⟩,⟨(R u127 Z3152 127),(R (R Z6688 u44 44) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3434,(R Z6879 u118 118),(R u1 Z41 1)⟩,⟨(R u79 Z755 79),Z4276,Z7677,(R u79 Z755 79)⟩,⟨Z1479,Z5117,Z1479,Z1479⟩,⟨Z2384,Z6108,Z2384,Z2384⟩⟩,⟨⟨(R u65 Z227 65),Z3619,Z7044,(R u65 Z227 65)⟩,⟨Z971,Z4560,Z971,Z971⟩,⟨Z1736,Z5299,Z1736,Z1736⟩,⟨(R u49 Z2609 49),Z6326,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3823,Z7228,(R u65 Z434 65)⟩,⟨Z1107,Z4792,Z1107,Z1107⟩,⟨(R (R u38 Z1948 38) u40 40),Z5447,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨Z2997,Z6534,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z648 79),(R Z4076 u76 76),(R (R (R Z7496 u44 44) u88 88) u108 108),(R u79 Z648 79)⟩,⟨Z1304,(R (R Z4966 u76 76) u90 90),Z1304,Z1304⟩,⟨Z2180,Z5778,Z2180,Z2180⟩,⟨Z3198,Z6733,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3489,(R Z6932 u88 88),(R u1 Z91 1)⟩,⟨(R (R Z810 u76 76) u96 96),Z4322,(R (R Z7718 u44 44) u108 108),(R (R Z810 u76 76) u96 96)⟩,⟨(R u32 Z1504 32),Z5193,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6146,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨Z276,Z3661,(R (R Z7102 u44 44) u108 108),Z276⟩,⟨(R u116 Z1011 116),Z4648,(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨Z1787,(R Z5330 u90 90),Z1787,Z1787⟩,⟨(R u116 Z2689 116),(R (R (R Z6384 u44 44) u88 88) u108 108),(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨Z478,Z3874,(R (R Z7278 u44 44) u108 108),Z478⟩,⟨(R Z1153 u31 31),(R Z4825 u90 90),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z5516 u90 90),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u63 Z3031 63),Z6568,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z692,Z4130,(R Z7521 u88 88),Z692⟩,⟨(R Z1364 u31 31),(R Z5013 u76 76),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R Z2236 u108 108),Z5959,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3234 63),Z6755,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨Z146,Z3528,(R (R Z6966 u44 44) u108 108),Z146⟩,⟨Z889,(R Z4390 u90 90),(R Z7764 u118 118),Z889⟩,⟨Z1534,Z5215,Z1534,Z1534⟩,⟨(R u113 Z2526 113),Z6192,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3703,Z7151,(R u15 Z317 15)⟩,⟨Z1059,Z4714,Z1059,Z1059⟩,⟨(R u116 (R u104 Z1850 104) 116),Z5356,(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨(R u38 Z2770 38),Z6434,(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨(R u15 Z519 15),Z3984,Z7321,(R u15 Z519 15)⟩,⟨(R u32 Z1199 32),(R Z4909 u76 76),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2107,(R Z5567 u90 90),Z2107,Z2107⟩,⟨(R (R Z3092 u44 44) u52 52),(R (R Z6654 u44 44) u108 108),(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨Z715,Z4184,Z7569,Z715⟩,⟨Z1394,Z5057,Z1394,Z1394⟩,⟨Z2342,(R (R Z6012 u44 44) u108 108),Z2342,Z2342⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z6795 u88 88),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3392,(R (R Z6843 u44 44) u108 108),(R u65 Z28 65)⟩,⟨(R u79 Z743 79),Z4246,(R Z7641 u118 118),(R u79 Z743 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5088 u90 90),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u38 Z2363 38),Z6072,(R u38 Z2363 38),(R u38 Z2363 38)⟩⟩,⟨⟨(R Z193 u76 76),Z3589,(R Z7014 u118 118),(R Z193 u76 76)⟩,⟨Z948,Z4456,(R (R Z7836 u44 44) u108 108),Z948⟩,⟨Z1659,Z5248,Z1659,Z1659⟩,⟨(R u49 Z2550 49),(R (R Z6274 u44 44) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u104 Z386 104),Z3763,(R (R (R Z7210 u44 44) u88 88) u108 108),(R u104 Z386 104)⟩,⟨Z1088,Z4769,Z1088,Z1088⟩,⟨(R u38 Z1929 38),Z5414,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2956 113),Z6495,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z620 15),Z4044,(R (R Z7429 u44 44) u108 108),(R u15 Z620 15)⟩,⟨Z1292,(R Z4942 u76 76),Z1292,Z1292⟩,⟨Z2153,Z5667,Z2153,Z2153⟩,⟨(R u127 Z3163 127),(R Z6712 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3446,(R (R Z6896 u44 44) u108 108),(R u65 Z62 65)⟩,⟨(R u15 Z760 15),Z4292,(R Z7683 u118 118),(R u15 Z760 15)⟩,⟨Z1490,Z5137,Z1490,Z1490⟩,⟨Z2393,Z6118,Z2393,Z2393⟩⟩,⟨⟨(R u65 Z238 65),Z3637,Z7071,(R u65 Z238 65)⟩,⟨Z976,Z4572,Z976,Z976⟩,⟨(R Z1760 u102 102),Z5309,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z6342 u118 118),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R u65 Z446 65),Z3848,Z7237,(R u65 Z446 65)⟩,⟨(R Z1123 u88 88),Z4797,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R Z1999 u40 40),Z5468,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z3008,Z6540,Z3008,Z3008⟩⟩,⟨⟨(R u79 Z659 79),(R Z4096 u76 76),(R Z7503 u88 88),(R u79 Z659 79)⟩,⟨Z1308,(R (R Z4973 u76 76) u90 90),Z1308,Z1308⟩,⟨(R Z2184 u108 108),Z5823,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3203,Z6737,Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z113,Z3496,(R Z6944 u118 118),Z113⟩,⟨(R u49 (R u1 Z830 1) 49),Z4350,(R Z7728 u118 118),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1508,Z5198,Z1508,Z1508⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z6152 u44 44) u108 108),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩⟩,⟨⟨Z287,Z3671,Z7112,Z287⟩,⟨Z1023,Z4658,Z1023,Z1023⟩,⟨Z1812,(R Z5335 u90 90),Z1812,Z1812⟩,⟨(R u116 Z2693 116),(R Z6398 u88 88),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z485,Z3879,(R Z7292 u118 118),Z485⟩,⟨(R (R Z1177 u88 88) u119 119),Z4860,(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z5522 u90 90),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z3042,Z6586,Z3042,Z3042⟩⟩,⟨⟨Z697,Z4140,(R (R Z7529 u88 88) u118 118),Z697⟩,⟨Z1371,(R Z5017 u76 76),Z1371,Z1371⟩,⟨Z2241,Z5978,Z2241,Z2241⟩,⟨(R u63 Z3239 63),(R Z6762 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨Z154,Z3542,(R (R Z6977 u44 44) u108 108),Z154⟩,⟨(R Z912 u90 90),(R Z4404 u90 90),(R (R Z7782 u44 44) u108 108),(R Z912 u90 90)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5222 u90 90),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2530 113),Z6202,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3716,(R (R Z7166 u44 44) u108 108),(R u79 Z334 79)⟩,⟨Z1071,Z4732,Z1071,Z1071⟩,⟨(R u116 Z1860 116),Z5375,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u63 Z2824 63),Z6448,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z551 79),Z3992,Z7345,(R u79 Z551 79)⟩,⟨Z1247,(R Z4920 u76 76),Z1247,Z1247⟩,⟨Z2112,(R Z5573 u90 90),Z2112,Z2112⟩,⟨(R (R Z3096 u44 44) u52 52),Z6659,(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨Z719,Z4190,Z7587,Z719⟩,⟨(R u32 Z1399 32),Z5065,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2347,Z6026,Z2347,Z2347⟩,⟨Z3317,(R (R (R Z6801 u44 44) u88 88) u108 108),Z3317,Z3317⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36169 ok36169)
