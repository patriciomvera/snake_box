import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s35071 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539291) (lf 936838887815643172) (lf 57349)) (node (lf 1368227) (lf 131952335061104) (lf 8560226107782356140102) (lf 1368227)) (node (lf 1712265) (lf 7084387489496965791790) (lf 1712265) (lf 1712265)) (node (lf 132507192074449) (lf 1004423675128807474) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11342520455) (lf 138549404860483) (lf 9002839861568947552294) (lf 11342520455)) (node (lf 12617859212) (lf 864770299735310352) (lf 12617859212) (lf 12617859212)) (node (lf 50033618214931) (lf 119853210615894) (lf 50033618214931) (lf 50033618214931)) (node (lf 8255135803) (lf 990900776048754758) (lf 8255135803) (lf 8255135803))) (node (node (lf 26939175837705) (lf 783715955829489692) (lf 909828284765110320) (lf 26939175837705)) (node (lf 93696104730989123407855654) (lf 1080969471201902616) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 70925010313297) (lf 860280996711710732) (lf 70925010313297) (lf 70925010313297)) (node (lf 8658034785) (lf 6936723444023752441864) (lf 8658034785) (lf 8658034785))) (node (node (lf 12550627467) (lf 864791194952532022) (lf 1044932977333436466) (lf 12550627467)) (node (lf 139101174472891) (lf 927827293198991388) (lf 139101174472891) (lf 139101174472891)) (node (lf 66528037642343) (lf 1004417077253636134) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309867) (lf 7674611223571009454092) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597575) (lf 3342691) (lf 8560118002699601379364) (lf 1597575)) (node (lf 100617059377319) (lf 1080943082922508304) (lf 100617059377319) (lf 100617059377319)) (node (lf 15772377291) (lf 981880384332185646) (lf 15772377291) (lf 15772377291)) (node (lf 16846332147) (lf 1004423675531460664) (lf 16846332147) (lf 16846332147))) (node (node (lf 10403029131) (lf 927848735286345744) (lf 9002947947960004640806) (lf 10403029131)) (node (lf 62126769446959) (lf 1134986279257047056) (lf 62126769446959) (lf 62126769446959)) (node (lf 65426781003847) (lf 122606687084582) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727329366109) (lf 945870277333106768) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 936836693155217544) (lf 85769960316956) (lf 111055641018416) (lf 936836693155217544)) (node (lf 3825655833) (lf 1135026961187029016) (lf 3825655833) (lf 3825655833)) (node (lf 106994141370981130044981282) (lf 1004423672578670604) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293443) (lf 74774038839304) (lf 3293443) (lf 3293443))) (node (node (lf 990879889489084556) (lf 102265521111098) (lf 8117459206319666413624) (lf 990879889489084556)) (node (lf 1564847) (lf 837765199477293102) (lf 1564847) (lf 1564847)) (node (lf 8255283307) (lf 93464864260138) (lf 8255283307) (lf 8255283307)) (node (lf 3506487) (lf 6936804511016068513804) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9463472261) (lf 3506545) (lf 8560181053094384680996) (lf 9463472261)) (node (lf 101716168335497) (lf 819747500822282256) (lf 101716168335497) (lf 101716168335497)) (node (lf 61028331806791) (lf 9298239977124063477814) (lf 61028331806791) (lf 61028331806791)) (node (lf 8389566565) (lf 1044957721713770556) (lf 8389566565) (lf 8389566565))) (node (node (lf 1206980094170578948) (lf 11274575896) (lf 9002812842170206535722) (lf 1206980094170578948)) (node (lf 837769598262853778) (lf 105564391079960) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510733439179) (lf 122604673695752) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609606779068) (lf 1099000919389798492) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 237573) (lf 13087604822) (lf 990906273405468720) (lf 237573)) (node (lf 1531963) (lf 92369446699036) (lf 1531963) (lf 1531963)) (node (lf 7852597349) (lf 860288694903832612) (lf 7852597349) (lf 7852597349)) (node (lf 3408145) (lf 7674692286165279014920) (lf 3408145) (lf 3408145))) (node (node (lf 1564833) (lf 107215269593152) (lf 990895278289092668) (lf 1564833)) (node (lf 1597507) (lf 102265856655418) (lf 1597507) (lf 1597507)) (node (lf 1639378441399517284) (lf 105015977410608) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3195205) (lf 8560181039900245147660) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208302727) (lf 3441021) (lf 6936741474914936373286) (lf 11208302727)) (node (lf 10994736874783047434250) (lf 783705508053106704) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 62127843434513) (lf 1080969471202082880) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577781943) (lf 120952655151172) (lf 16577781943) (lf 16577781943))) (node (node (lf 5301723143) (lf 13086933016) (lf 8560280135584721895466) (lf 5301723143)) (node (lf 466981) (lf 1135002771930857496) (lf 466981) (lf 466981)) (node (lf 1810651) (lf 945830694914506760) (lf 1810651) (lf 1810651)) (node (lf 2056439) (lf 7674476113383164837896) (lf 2056439) (lf 2056439))) (node (node (lf 1269787) (lf 864786796906020910) (lf 9002839868166017318962) (lf 1269787)) (node (lf 9224227824150620029082) (lf 819740902141902876) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047274535) (lf 1044940127917113380) (lf 7047274535) (lf 7047274535)) (node (lf 3473695) (lf 1044909887589253128) (lf 3473695) (lf 3473695))) (node (node (lf 2214797329) (lf 131952334995542) (lf 1098981670956924988) (lf 2214797329)) (node (lf 56630687883271) (lf 1080983768611553370) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040714415) (lf 7248273456) (lf 16040714415) (lf 16040714415)) (node (lf 3408207) (lf 8560036937906308562980) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 548869) (lf 3318163) (lf 90167201628196) (lf 548869)) (node (lf 1315106069256880132) (lf 138549404860536) (lf 8560280153176907939914) (lf 1315106069256880132)) (node (lf 1663051) (lf 7600923345159537033262) (lf 1663051) (lf 1663051)) (node (lf 132507124957392) (lf 122607492759602) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 756683911430455428) (lf 878287698908119056) (lf 8560136018197622521894) (lf 756683911430455428)) (node (lf 91277957943850287122169870) (lf 927820696129224720) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12470512451469747699730) (lf 131949449314390) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16980598971) (lf 108858899685446) (lf 16980598971) (lf 16980598971))) (node (node (lf 44533509398537) (lf 864780749122306076) (lf 101162317971504) (lf 44533509398537)) (node (lf 101717107957911) (lf 113256140750872) (lf 101717107957911) (lf 101717107957911)) (node (lf 106390194929471084095471648) (lf 860288693293219852) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8657838145) (lf 6936741458422261956616) (lf 8657838145) (lf 8657838145))) (node (node (lf 1286173) (lf 100066497658934) (lf 7674692312553558081592) (lf 1286173)) (node (lf 12953559197) (lf 1080949679992782876) (lf 12953559197) (lf 12953559197)) (node (lf 1621357445551800420) (lf 1044926379995160614) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3440943) (lf 846753699786522636) (lf 3440943) (lf 3440943)))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 7674692301558441803812) (lf 7158066364012550996100)) (node (lf 127005875314855) (lf 6420169578360718196752) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027415693) (lf 1080959576134516782) (lf 14027415693) (lf 14027415693)) (node (lf 16577880243) (lf 122607895412792) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624270987) (lf 981891930814890000) (lf 828755793683021866) (lf 13624270987)) (node (lf 1369155863667154990) (lf 837755296490422296) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 12618104422856248573974) (lf 127558314950719) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 114852675792889672658419804) (lf 1044957723055947856) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 417811) (lf 1134992876326117404) (lf 127550328700976) (lf 417811)) (node (lf 66524279136281) (lf 131949449314328) (lf 66524279136281) (lf 66524279136281)) (node (lf 1876163) (lf 105012756578316) (lf 1876163) (lf 1876163)) (node (lf 3178761) (lf 801715507710803976) (lf 3178761) (lf 3178761))) (node (node (lf 990895282853224588) (lf 927847087293972544) (lf 8560226100085774745656) (lf 990895282853224588)) (node (lf 96718788228421268288241712) (lf 95668786692142) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16040943819) (lf 1044940128319766570) (lf 16040943819) (lf 16040943819)) (node (lf 3440955) (lf 8117396131735627300876) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1105927) (lf 3309941) (lf 9002920925262728740900) (lf 1105927)) (node (lf 128105521160357) (lf 92368641196048) (lf 128105521160357) (lf 128105521160357)) (node (lf 100949364644900102929432590) (lf 9298023806540972556346) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 138554908754148) (lf 1098983325056270396) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 9731940485) (lf 107214061027352) (lf 9002839863767970807850) (lf 9731940485)) (node (lf 8929061901273685835922) (lf 11275075608) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029675162) (lf 846751500964691976) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056863) (lf 1099005865245966440) (lf 1056863) (lf 1056863))) (node (node (lf 1677910023) (lf 11275075651) (lf 115455969345584) (lf 1677910023)) (node (lf 67623924883483) (lf 7084333436405832597532) (lf 67623924883483) (lf 67623924883483)) (node (lf 7315693637) (lf 105014366863396) (lf 7315693637) (lf 7315693637)) (node (lf 3178773) (lf 846751503984590856) (lf 3178773) (lf 3178773))) (node (node (lf 1564827) (lf 981897979403911246) (lf 891816087560699964) (lf 1564827)) (node (lf 680003) (lf 981890283158061120) (lf 680003) (lf 680003)) (node (lf 7584211047) (lf 14965833776) (lf 7584211047) (lf 7584211047)) (node (lf 3342661) (lf 9002947933666353479692) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208417415) (lf 3383707) (lf 846767993437683750) (lf 11208417415)) (node (lf 15772016811) (lf 819734303461523472) (lf 15772016811) (lf 15772016811)) (node (lf 1513271052884099088) (lf 105561170116672) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 13872528070710259515496) (lf 127558314950724) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 11745239183) (lf 131952334995480) (lf 1098971775352274986) (lf 11745239183)) (node (lf 7852236837) (lf 100062001020952) (lf 7852236837) (lf 7852236837)) (node (lf 14832853149) (lf 1044940126038065160) (lf 14832853149) (lf 14832853149)) (node (lf 2023663) (lf 6272631650169745866760) (lf 2023663) (lf 2023663))) (node (node (lf 3959644179) (lf 95663954444323) (lf 8560136024794692288562) (lf 3959644179)) (node (lf 4362575931) (lf 837755299040804892) (lf 4362575931) (lf 4362575931)) (node (lf 6912794663) (lf 1098983323445657636) (lf 6912794663) (lf 6912794663)) (node (lf 3195173) (lf 6789140486433576091660) (lf 3195173) (lf 3195173))) (node (node (lf 6509830161) (lf 119857706958938) (lf 108858899480644) (lf 6509830161)) (node (lf 12027736550504384708614) (lf 138549740404832) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129856946257) (lf 134153237332016) (lf 62129856946257) (lf 62129856946257)) (node (lf 3211601) (lf 6789167521225479897124) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473761) (lf 7674647265562168016932) (lf 77978150488493595035746308)) (node (lf 1026913085091496068) (lf 783705503086870544) (lf 1098992666073202768) (lf 1026913085091496068)) (node (lf 12175328519692063694914) (lf 8855301942174068244526) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1990771) (lf 105015709040696) (lf 1990771) (lf 1990771))) (node (node (lf 2885787659) (lf 878297594512916496) (lf 990883183661187110) (lf 2885787659)) (node (lf 131403384971407) (lf 1134986279256768528) (lf 131403384971407) (lf 131403384971407)) (node (lf 16309182611) (lf 1080983765390327898) (lf 16309182611) (lf 16309182611)) (node (lf 16846250171) (lf 936859779543466058) (lf 16846250171) (lf 16846250171))) (node (node (lf 82209907429036952849072140) (lf 89620667351068) (lf 909830483788398640) (lf 82209907429036952849072140)) (node (lf 135801968418983) (lf 119852807929880) (lf 135801968418983) (lf 135801968418983)) (node (lf 942181) (lf 76972189843468) (lf 942181) (lf 942181)) (node (lf 141304157569216) (lf 765686710691774472) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 6241394717) (lf 107214598504502) (lf 9002857885863061717048) (lf 6241394717)) (node (lf 1135012671898730652) (lf 981870488727535644) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16175145191) (lf 105014769352746) (lf 16175145191) (lf 16175145191)) (node (lf 3178801) (lf 1044912086343614476) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483101701) (lf 3244397) (lf 891802890871013412) (lf 2483101701)) (node (lf 6715398561535624495238) (lf 7600761199080276983824) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 120960239353996) (lf 864791190456238134) (lf 120960239353996) (lf 120960239353996)) (node (lf 9224480056519836713138) (lf 122608163520572) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7453250302387237781643) (lf 1080971122617221136) (lf 936842186350526506) (lf 7453250302387237781643)) (node (lf 3959873587) (lf 981870486713761816) (lf 3959873587) (lf 3959873587)) (node (lf 51133398278171) (lf 1004392885984198664) (lf 51133398278171) (lf 51133398278171)) (node (lf 114852675792886373586534460) (lf 1044950569250971730) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12013723795) (lf 107214062026798) (lf 945864778902454320) (lf 12013723795)) (node (lf 66524816023577) (lf 819747501627588636) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892547) (lf 1099000914021089292) (lf 1892547) (lf 1892547)) (node (lf 3293449) (lf 7453313342881852227592) (lf 3293449) (lf 3293449))) (node (node (lf 221199) (lf 981891934036115520) (lf 990893080339775544) (lf 221199)) (node (lf 106115557171361) (lf 864791195288076342) (lf 106115557171361) (lf 106115557171361)) (node (lf 15772246187) (lf 1098983323848310826) (lf 15772246187) (lf 15772246187)) (node (lf 3375425) (lf 7674692288364302270476) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4764803079) (lf 3449251) (lf 9002947946860493013028) (lf 4764803079)) (node (lf 1044936279962468516) (lf 6715398548333900709904) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8781650092566125297862) (lf 1080966172667281466) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121147479) (lf 122608834625604) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537246853) (lf 102265520603160) (lf 8560136020396645777450) (lf 10537246853)) (node (lf 7852204083) (lf 819750793317302296) (lf 7852204083) (lf 7852204083)) (node (lf 68725987057755) (lf 105012487815176) (lf 68725987057755) (lf 68725987057755)) (node (lf 974959) (lf 134148204101727) (lf 974959) (lf 974959))) (node (node (lf 5838921751) (lf 13087604856) (lf 127550597431344) (lf 5838921751)) (node (lf 94905178124558541550600218) (lf 783712103512260636) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6778560549) (lf 1004411579561197604) (lf 6778560549) (lf 6778560549)) (node (lf 3490073) (lf 74774039003144) (lf 3490073) (lf 3490073))) (node (node (lf 1564815) (lf 1080977173353726030) (lf 936852083834486844) (lf 1564815)) (node (lf 178127595151426) (lf 1135012670488936512) (lf 178127595151426) (lf 178127595151426)) (node (lf 16175194347) (lf 122609505796144) (lf 16175194347) (lf 16175194347)) (node (lf 3260743) (lf 1098955282677858316) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13745036271623) (lf 3506559) (lf 1044926379994775590) (lf 13745036271623)) (node (lf 8633913991695749628042) (lf 7084387473004291375120) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14027448465) (lf 113256140816462) (lf 14027448465) (lf 14027448465)) (node (lf 13872528070710125199416) (lf 134153237332036) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 11745222791) (lf 13087211544) (lf 936846584397054000) (lf 11745222791)) (node (lf 1499191) (lf 102260353220632) (lf 1499191) (lf 1499191)) (node (lf 16980353181) (lf 74774039224328) (lf 16980353181) (lf 16980353181)) (node (lf 1827007) (lf 6936714436824497684488) (lf 1827007) (lf 1827007))) (node (node (lf 6107389979) (lf 1080959579020197934) (lf 990889780730953778) (lf 6107389979)) (node (lf 8389107771) (lf 7600923335263932383260) (lf 8389107771) (lf 8389107771)) (node (lf 15638257831) (lf 1004400584578973734) (lf 15638257831) (lf 15638257831)) (node (lf 3162407) (lf 738667311950757900) (lf 3162407) (lf 3162407))) (node (node (lf 12953329809) (lf 1135026963804553306) (lf 114356457701444) (lf 12953329809)) (node (lf 1035941177349128326) (lf 6863008546213539004462) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 70926084186217) (lf 1004403883919212594) (lf 70926084186217) (lf 70926084186217)) (node (lf 3277139) (lf 765702103854563364) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1597573) (lf 3162467) (lf 6936804524210208047140) (lf 1597573)) (node (lf 10847144912193109418018) (lf 927820693310210064) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 99740291233317385788735498) (lf 8855364992568851546158) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986896947) (lf 1004411580903374904) (lf 7986896947) (lf 7986896947))) (node (node (lf 2885902347) (lf 878304191582781456) (lf 7674737338654227218470) (lf 2885902347)) (node (lf 1071961176664260750) (lf 79172891050000) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 2007251) (lf 1135039055815114848) (lf 2007251) (lf 2007251)) (node (lf 68727732084845) (lf 1044946177043005514) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 720655664502898824) (lf 89620667432988) (lf 1044938474622779440) (lf 720655664502898824)) (node (lf 9076653869361651826838) (lf 138546787303448) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 843811) (lf 909804096918732812) (lf 843811) (lf 843811)) (node (lf 3219847) (lf 74771354484744) (lf 3219847) (lf 3219847))) (node (node (lf 51131384569869) (lf 927843788759089210) (lf 1044936275599589432) (lf 51131384569869)) (node (lf 516143) (lf 1080949680529866780) (lf 516143) (lf 516143)) (node (lf 16175145129) (lf 1004403883382341674) (lf 16175145129) (lf 16175145129)) (node (lf 3424565) (lf 801717704049704972) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630618117) (lf 3375473) (lf 1044925280483311652) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 8855139796094808195088) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14765654156) (lf 1080963973643943990) (lf 14765654156) (lf 14765654156)) (node (lf 8389566579) (lf 936852082962071612) (lf 8389566579) (lf 8389566579))) (node (node (lf 9887580933094851559428) (lf 1135014318145765392) (lf 1098971775351783466) (lf 9887580933094851559428)) (node (lf 102816619585683) (lf 1134992876326060056) (lf 102816619585683) (lf 102816619585683)) (node (lf 50033349713947) (lf 765686709819359240) (lf 50033349713947) (lf 50033349713947)) (node (lf 141304224719037) (lf 1099000918718709842) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 204819) (lf 105564391891008) (lf 990902974870536240) (lf 204819)) (node (lf 12886417590) (lf 92369446420508) (lf 12886417590) (lf 12886417590)) (node (lf 1990819) (lf 105014366699556) (lf 1990819) (lf 1990819)) (node (lf 3244301) (lf 828737105475076104) (lf 3244301) (lf 3244301))) (node (node (lf 86441664369572614215221262) (lf 1080971125838446656) (lf 1098979471933669432) (lf 86441664369572614215221262)) (node (lf 1153027620231151800) (lf 864793394311331898) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13429788193594314408036) (lf 122607492284464) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3506497) (lf 936825693676273676) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4764917767) (lf 3219847) (lf 9003056033251550101540) (lf 4764917767)) (node (lf 1400875) (lf 783705505771405328) (lf 1400875) (lf 1400875)) (node (lf 8781650092016033906830) (lf 927847082797678656) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986798679) (lf 114355585286212) (lf 7986798679) (lf 7986798679))) (node (node (lf 1140973579) (lf 107215269134360) (lf 1044928579018194986) (lf 1140973579)) (node (lf 7852154917) (lf 981880382318559256) (lf 7852154917) (lf 7852154917)) (node (lf 1567320846489067610) (lf 891787499385962504) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2105591) (lf 630578717843881992) (lf 2105591) (lf 2105591))) (node (node (lf 1677910025) (lf 819750800632234030) (lf 828760192534904882) (lf 1677910025)) (node (lf 102816351084699) (lf 6863008536317934354460) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892455) (lf 1004417077119418404) (lf 1892455) (lf 1892455)) (node (lf 3490077) (lf 8560226073697495678984) (lf 3490077) (lf 3490077))) (node (node (lf 2214830105) (lf 1135020366734786638) (lf 990895279363031100) (lf 2214830105)) (node (lf 1459221259480481796) (lf 1135020367070330958) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943823) (lf 122610311200816) (lf 16040943823) (lf 16040943823)) (node (lf 3195211) (lf 747687702660694052) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1188959098322862084) (lf 107215269134371) (lf 9002812839971183280166) (lf 1188959098322862084)) (node (lf 12684927117) (lf 9297996761853464100880) (lf 12684927117) (lf 12684927117)) (node (lf 1712273) (lf 113257751511118) (lf 1712273) (lf 1712273)) (node (lf 8389615707) (lf 1004413780866187334) (lf 8389615707) (lf 8389615707))) (node (node (lf 1187857) (lf 138551552344088) (lf 1098976173398310960) (lf 1187857)) (node (lf 30239992635415) (lf 102262634922008) (lf 30239992635415) (lf 30239992635415)) (node (lf 778327) (lf 1099000913752653832) (lf 778327) (lf 778327)) (node (lf 8658067569) (lf 8560027915313891016712) (lf 8658067569) (lf 8658067569))) (node (node (lf 12550643867) (lf 107214061633582) (lf 8117459203021131530290) (lf 12550643867)) (node (lf 68723839311901) (lf 864776898415689756) (lf 68723839311901) (lf 68723839311901)) (node (lf 16577781927) (lf 91265841004582) (lf 16577781927) (lf 16577781927)) (node (lf 3326247) (lf 7674593209172499939340) (lf 3326247) (lf 3326247))) (node (node (lf 319523) (lf 10939727968) (lf 120953527566404) (lf 319523)) (node (lf 1908935) (lf 819750796135940142) (lf 1908935) (lf 1908935)) (node (lf 62129722499121) (lf 122607492431922) (lf 62129722499121) (lf 62129722499121)) (node (lf 3539287) (lf 846766893926055972) (lf 3539287) (lf 3539287)))))) (node (node (node (node (node (lf 90117) (lf 3178845) (lf 945846087204601892) (lf 90117)) (node (lf 1400995) (lf 131954482544752) (lf 990900776921169990) (lf 1400995)) (node (lf 15638077577) (lf 837765194645454894) (lf 15638077577) (lf 15638077577)) (node (lf 141303419314385) (lf 1044940128856637490) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 9731907717) (lf 89619861536784) (lf 846767993974652966) (lf 9731907717)) (node (lf 12617810060) (lf 8855301925681393827856) (lf 12617810060) (lf 12617810060)) (node (lf 63227757748243) (lf 1080983764853276758) (lf 63227757748243) (lf 63227757748243)) (node (lf 16980599027) (lf 1004423676470984774) (lf 16980599027) (lf 16980599027))) (node (node (lf 44531361882121) (lf 878297595318222876) (lf 936849882931986480) (lf 44531361882121)) (node (lf 93696104730989123407855638) (lf 105561169854488) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12987084341976450695248) (lf 105012756086796) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 8658034753) (lf 747672312182259720) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698111115) (lf 927841589735833654) (lf 9003056040948131495986) (lf 14698111115)) (node (lf 12685107357) (lf 9298086840443081441308) (lf 12685107357) (lf 12685107357)) (node (lf 66528037642341) (lf 945847187588923430) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326251) (lf 765688909715030028) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1204363) (lf 3178857) (lf 828752498637864996) (lf 1204363)) (node (lf 96218610196615) (lf 79172890460176) (lf 96218610196615) (lf 96218610196615)) (node (lf 14698504331) (lf 1080959575597514798) (lf 14698504331) (lf 14698504331)) (node (lf 16443662547) (lf 1044940129259290680) (lf 16443662547) (lf 16443662547))) (node (node (lf 11476770955) (lf 89619862044688) (lf 1044926380263669798) (lf 11476770955)) (node (lf 62125695688721) (lf 92369445945368) (lf 62125695688721) (lf 62125695688721)) (node (lf 47834326425623) (lf 14965792816) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727329366077) (lf 990906273606893648) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1204243) (lf 89620667629596) (lf 114354578554928) (lf 1204243)) (node (lf 8120639543) (lf 131948912312344) (lf 8120639543) (lf 8120639543)) (node (lf 1892581) (lf 1044940126306500620) (lf 1892581) (lf 1892581)) (node (lf 3318163) (lf 1098953083654111240) (lf 3318163) (lf 3318163))) (node (node (lf 990895282853224602) (lf 102262634995770) (lf 9002902921859335503928) (lf 990895282853224602)) (node (lf 1581121) (lf 864786797241565230) (lf 1581121) (lf 1581121)) (node (lf 7315742795) (lf 122606955561002) (lf 7315742795) (lf 7315742795)) (node (lf 3522871) (lf 828739301813977100) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11074084997) (lf 3539313) (lf 891802893421166628) (lf 11074084997)) (node (lf 128105521160359) (lf 837761899331797008) (lf 128105521160359) (lf 128105521160359)) (node (lf 61028197556295) (lf 1135007169977974838) (lf 61028197556295) (lf 61028197556295)) (node (lf 13724936103172250681444) (lf 105015977803836) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1206980094371930116) (lf 11274838040) (lf 6936804527508742930474) (lf 1206980094371930116)) (node (lf 1089973376620322978) (lf 113260972589080) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 138003542139083) (lf 860285394489851912) (lf 138003542139083) (lf 138003542139083)) (node (lf 1139548161054572732) (lf 127556167499880) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1243008891927805956) (lf 119859855032410) (lf 1044949469739221040) (lf 1243008891927805956)) (node (lf 33539064487979) (lf 1134999475544096796) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047258181) (lf 1004403882979688484) (lf 7047258181) (lf 7047258181)) (node (lf 3457297) (lf 7748479262460251439112) (lf 3457297) (lf 3457297))) (node (node (lf 1826977) (lf 1135012670153392192) (lf 1044938474622844988) (lf 1826977)) (node (lf 565315) (lf 1135009371954053178) (lf 565315) (lf 565315)) (node (lf 1639378441600868452) (lf 122608163455024) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3227973) (lf 891789699281633292) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355786375) (lf 3506557) (lf 7674611237864660615206) (lf 13355786375)) (node (lf 10994736881380117200906) (lf 9297942718657935556624) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 62128917192721) (lf 8855419045659984740416) (lf 62128917192721) (lf 62128917192721)) (node (lf 135805928259766) (lf 122610311200836) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 5301985295) (lf 119859854393368) (lf 990885383758381098) (lf 5301985295)) (node (lf 7852204069) (lf 837769590141796376) (lf 7852204069) (lf 7852204069)) (node (lf 16980353243) (lf 1004418174752014344) (lf 16980353243) (lf 16980353243)) (node (lf 2056431) (lf 8117197971152999383048) (lf 2056431) (lf 2056431))) (node (node (lf 1946378259) (lf 864786790463569966) (lf 846774591044419634) (lf 1946378259)) (node (lf 9224227824150619963546) (lf 9297978754052024352796) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7449927751) (lf 1044957720103157796) (lf 7449927751) (lf 7449927751)) (node (lf 3490079) (lf 9003056017858387312648) (lf 3490079) (lf 3490079))) (node (node (lf 4362346521) (lf 131954482479190) (lf 909835981346619460) (lf 4362346521)) (node (lf 12027736550504854511682) (lf 1135026964140097626) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8855513644349823500462) (lf 12818677808) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3457359) (lf 747687705345048612) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 90119) (lf 3375457) (lf 1098968476816900132) (lf 90119)) (node (lf 11342749829) (lf 138551552344184) (lf 990902975944425546) (lf 11342749829)) (node (lf 58829979639883) (lf 864786791738638382) (lf 58829979639883) (lf 58829979639883)) (node (lf 140753663541456) (lf 1099000916571226162) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1138699) (lf 92369916657680) (lf 846767996659007526) (lf 1138699)) (node (lf 91277957943850287122137102) (lf 9298086833846011674640) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12470512453668770955282) (lf 1135039055815114838) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846315739) (lf 122608834936902) (lf 16846315739) (lf 16846315739))) (node (node (lf 44533509529617) (lf 878307490923020316) (lf 1098979471933243440) (lf 44533509529617)) (node (lf 135802102669491) (lf 1080977167783411736) (lf 135802102669491) (lf 135802102669491)) (node (lf 12987084341976450596896) (lf 1004403881369075724) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 17249050865) (lf 765686708007419912) (lf 17249050865) (lf 17249050865))) (node (node (lf 1946378253) (lf 107214598307894) (lf 8117414170323392626744) (lf 1946378253)) (node (lf 16980123837) (lf 85769960734748) (lf 16980123837) (lf 16980123837)) (node (lf 1621361843598311524) (lf 1044957720237375526) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3457327) (lf 76970377740300) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1089541) (lf 3342697) (lf 8560136017098110894116) (lf 1089541)) (node (lf 127004935774343) (lf 6715317483540607893520) (lf 127004935774343) (lf 127004935774343)) (node (lf 14832722061) (lf 9298239972726016966702) (lf 14832722061) (lf 14832722061)) (node (lf 16846315731) (lf 1098983324787834936) (lf 16846315731) (lf 16846315731))) (node (node (lf 11476885643) (lf 89619862126608) (lf 846770192460939306) (lf 11476885643)) (node (lf 1369155862660497424) (lf 864776894657298456) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1794139) (lf 860264503768612872) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419772) (lf 114356457824336) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 679955) (lf 1134996726765027356) (lf 7248314416) (lf 679955)) (node (lf 4362543129) (lf 1135039055815114776) (lf 4362543129) (lf 4362543129)) (node (lf 1876131) (lf 76973062479884) (lf 1876131) (lf 1876131)) (node (lf 3211529) (lf 9002812823478508863496) (lf 3211529) (lf 3211529))) (node (node (lf 270363) (lf 927848738507571264) (lf 936849884811231288) (lf 270363)) (node (lf 96718788228421268288241696) (lf 1080959579355742254) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040943787) (lf 1044957720505810986) (lf 16040943787) (lf 16040943787)) (node (lf 3506491) (lf 8560117989505461846028) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1006706695) (lf 3252619) (lf 8117504231320823922724) (lf 1006706695)) (node (lf 128104447385737) (lf 1080956279210246160) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912858300615) (lf 927843785873408058) (lf 114912858300615) (lf 114912858300615)) (node (lf 2023543) (lf 1099000917242314812) (lf 2023543) (lf 2023543))) (node (node (lf 10537279629) (lf 100066497314840) (lf 846770192997908522) (lf 10537279629)) (node (lf 4094107699) (lf 131952670539800) (lf 4094107699) (lf 4094107699)) (node (lf 9224371956933029609626) (lf 860290892048072712) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007735) (lf 1099005860212703327) (lf 1007735) (lf 1007735))) (node (node (lf 3691192343) (lf 13087604832) (lf 1044956066809086000) (lf 3691192343)) (node (lf 94902964506261946789871642) (lf 7600842270470639566876) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7315693605) (lf 122606552907812) (lf 7315693605) (lf 7315693605)) (node (lf 3277077) (lf 9002857859474782650376) (lf 3277077) (lf 3277077))) (node (node (lf 1826971) (lf 113260637192270) (lf 8560199080687033729084) (lf 1826971)) (node (lf 1630403) (lf 105564391342144) (lf 1630403) (lf 1630403)) (node (lf 7584211023) (lf 122608834625584) (lf 7584211023) (lf 7584211023)) (node (lf 3162439) (lf 8560280119092047478796) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13356032135) (lf 3408255) (lf 91264028901414) (lf 13356032135)) (node (lf 12550758539) (lf 8855256889685120040976) (lf 12550758539) (lf 12550758539)) (node (lf 1513271053890756624) (lf 1080969471739166784) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 13872528070710259515448) (lf 12818677828) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 13892722831) (lf 131954482479128) (lf 828760191729549360) (lf 13892722831)) (node (lf 958525) (lf 1080963973643681816) (lf 958525) (lf 958525)) (node (lf 2072797) (lf 1044909887320743944) (lf 2072797) (lf 2072797)) (node (lf 2023647) (lf 738665108900970504) (lf 2023647) (lf 2023647))) (node (node (lf 6107127827) (lf 95668451147822) (lf 846774593728774194) (lf 6107127827)) (node (lf 35738222026781) (lf 8855274910680699322396) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040927463) (lf 1099000915631702052) (lf 16040927463) (lf 16040927463)) (node (lf 3227941) (lf 738667309266403340) (lf 3227941) (lf 3227941))) (node (node (lf 6510092321) (lf 119859854442586) (lf 936859778536783940) (lf 6510092321)) (node (lf 15503843527) (lf 131952670605424) (lf 15503843527) (lf 15503843527)) (node (lf 62129856946225) (lf 134148203995184) (lf 62129856946225) (lf 62129856946225)) (node (lf 3244369) (lf 765702101170208804) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 8560090981101837107236) (lf 1106053)) (node (lf 1368103) (lf 819734300642705424) (lf 1044956067077619804) (lf 1368103)) (node (lf 12175256455500754599946) (lf 864786794020339758) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7852679251) (lf 122607895085112) (lf 7852679251) (lf 7852679251))) (node (node (lf 5033271307) (lf 819744752043212816) (lf 1044926379994939430) (lf 5033271307)) (node (lf 131403384938639) (lf 981863890047156240) (lf 131403384938639) (lf 131403384938639)) (node (lf 133605361344659) (lf 9298239996915272777818) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846119099) (lf 945866978798223434) (lf 16846119099) (lf 16846119099))) (node (node (lf 82209907429036952849072136) (lf 107212853395484) (lf 936852081955274800) (lf 82209907429036952849072136)) (node (lf 7010591510958326464662) (lf 6443155480) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 876647) (lf 122604942295052) (lf 876647) (lf 876647)) (node (lf 3162371) (lf 801715503818473480) (lf 3162371) (lf 3162371))) (node (node (lf 4093878285) (lf 1135014320695902262) (lf 891813885987291192) (lf 4093878285)) (node (lf 532543) (lf 1080949679992864796) (lf 532543) (lf 532543)) (node (lf 15638257833) (lf 860285396771553322) (lf 15638257833) (lf 15638257833)) (node (lf 3211569) (lf 76973062094860) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630585349) (lf 3309933) (lf 909817289648930852) (lf 4630585349)) (node (lf 8486322024707362447522) (lf 702640712478588944) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13960298636) (lf 8855301946572114755638) (lf 13960298636) (lf 13960298636)) (node (lf 2007157) (lf 891816086688284732) (lf 2007157) (lf 2007157))) (node (node (lf 1155085) (lf 89619862323216) (lf 990885382684278826) (lf 1155085)) (node (lf 3959840787) (lf 85768349646872) (lf 3959840787) (lf 3959840787)) (node (lf 67626206978123) (lf 747672311309844488) (lf 67626206978123) (lf 67626206978123)) (node (lf 139105067245789) (lf 1044957723190165586) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12013756563) (lf 102265857007674) (lf 1044943972181000240) (lf 12013756563)) (node (lf 106115288719529) (lf 837761900137103388) (lf 106115288719529) (lf 106115288719529)) (node (lf 1990891) (lf 1004393987374891044) (lf 1990891) (lf 1990891)) (node (lf 3326217) (lf 7674674271766769500168) (lf 3326217) (lf 3326217))) (node (node (lf 778267) (lf 105564055797824) (lf 9003002001051137835064) (lf 778267)) (node (lf 141300197728441) (lf 100066833203254) (lf 141300197728441) (lf 141300197728441)) (node (lf 1126030764498567338) (lf 1099000916034355242) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3408193) (lf 8560136003903971360780) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2617368583) (lf 3506553) (lf 8560280132286187012132) (lf 2617368583)) (node (lf 1044928033423917192) (lf 6862972500923845558288) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8191291231262545068174) (lf 1135009369001033786) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8121147447) (lf 111063492804676) (lf 8121147447) (lf 8121147447))) (node (node (lf 1155205) (lf 102259078152216) (lf 9002857878166480322602) (lf 1155205)) (node (lf 4094058533) (lf 837765192095219736) (lf 4094058533) (lf 4094058533)) (node (lf 53332555816989) (lf 74773166587912) (lf 53332555816989) (lf 53332555816989)) (node (lf 974943) (lf 134155384815724) (lf 974943) (lf 974943))) (node (node (lf 12282159251) (lf 138549740724348) (lf 1099005860212703280) (lf 12282159251)) (node (lf 103916399648939) (lf 8855220867485170778140) (lf 103916399648939) (lf 103916399648939)) (node (lf 16443580645) (lf 1004413778584485924) (lf 16443580645) (lf 16443580645)) (node (lf 3244315) (lf 1098953083654275080) (lf 3244315) (lf 3244315))) (node (node (lf 1826959) (lf 113257751363619) (lf 9002947960054632546364) (lf 1826959)) (node (lf 178125514752004) (lf 113260972736590) (lf 178125514752004) (lf 178125514752004)) (node (lf 16175194343) (lf 115454224359472) (lf 16175194343) (lf 16175194343)) (node (lf 3293511) (lf 747687701318516772) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13745036271621) (lf 3539327) (lf 91266713255974) (lf 13745036271621)) (node (lf 12684976293) (lf 837748701971038224) (lf 12684976293) (lf 12684976293)) (node (lf 16174948559) (lf 981897974907617358) (lf 16174948559) (lf 16174948559)) (node (lf 2056315) (lf 134148203995204) (lf 2056315) (lf 2056315))) (node (node (lf 13892706439) (lf 138546786885656) (lf 990889780730806320) (lf 13892706439)) (node (lf 31339772796967) (lf 981886979388424216) (lf 31339772796967) (lf 31339772796967)) (node (lf 1826911) (lf 122604674187272) (lf 1826911) (lf 1826911)) (node (lf 9445859000902036996286) (lf 738665110243147784) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 85232590957988797898440714) (lf 1080971124630487086) (lf 1044932977064706098) (lf 85232590957988797898440714)) (node (lf 68723570860061) (lf 864776896133988380) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040911047) (lf 860288695038050342) (lf 16040911047) (lf 16040911047)) (node (lf 3211559) (lf 747674507178983436) (lf 3211559) (lf 3211559))) (node (node (lf 105563922071696) (lf 1135026965952036954) (lf 1098992666072973380) (lf 105563922071696)) (node (lf 1712327) (lf 7084369475098456277038) (lf 1712327) (lf 1712327)) (node (lf 62129722695761) (lf 860290894866645042) (lf 62129722695761) (lf 62129722695761)) (node (lf 3359063) (lf 9002776810074652622884) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138823) (lf 3195235) (lf 828752495953510436) (lf 1138823)) (node (lf 10847144907794593103878) (lf 79170608758800) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14698537163) (lf 927837188803641390) (lf 14698537163) (lf 14698537163)) (node (lf 8255332435) (lf 1004413779926663224) (lf 8255332435) (lf 8255332435))) (node (node (lf 5033385995) (lf 864780748316999696) (lf 891803992932794406) (lf 5033385995)) (node (lf 1071961176664227982) (lf 1134986279256850448) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443482323) (lf 138546787582048) (lf 16443482323) (lf 16443482323)) (node (lf 68727732019293) (lf 1044957722653294666) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 936828446616682632) (lf 107212853477404) (lf 103361341259824) (lf 936828446616682632)) (node (lf 9076653868811560468630) (lf 119853210615832) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942187) (lf 936825694683004940) (lf 942187) (lf 942187)) (node (lf 3227907) (lf 891787497708060680) (lf 3227907) (lf 3227907))) (node (node (lf 85837127663781805736280076) (lf 102265520914490) (lf 101162318069816) (lf 85837127663781805736280076)) (node (lf 1581247) (lf 9298239962830412316700) (lf 1581247) (lf 1581247)) (node (lf 1080992019110461608) (lf 860290894329774122) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3359031) (lf 7674647252368028483596) (lf 3359031) (lf 3359031)))) (node (node (node (lf 303109) (lf 3441009) (lf 90167201792036) (lf 303109)) (node (lf 101716168335525) (lf 702640714760290320) (lf 101716168335525) (lf 101716168335525)) (node (lf 1695823) (lf 1080963973644025910) (lf 1695823) (lf 1695823)) (node (lf 68727597867109) (lf 1004418178241675324) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9887580933094851559428) (lf 85764256006168) (lf 6789203553321033809962) (lf 9887580933094851559428)) (node (lf 133603213631667) (lf 95668786282520) (lf 133603213631667) (lf 133603213631667)) (node (lf 67626072694811) (lf 1004396184519131144) (lf 67626072694811) (lf 67626072694811)) (node (lf 139104664395965) (lf 1044957723861254236) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 237587) (lf 105564391104576) (lf 1044946171204288560) (lf 237587)) (node (lf 12416630952) (lf 981877088213221404) (lf 12416630952) (lf 12416630952)) (node (lf 8929278100447367282850) (lf 122606552743972) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293453) (lf 9002839845076273135624) (lf 3293453) (lf 3293453))) (node (node (lf 1319067) (lf 105561169854499) (lf 891816085010546748) (lf 1319067)) (node (lf 9445602264933595545760) (lf 981886984623177786) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13429788193594314408036) (lf 105015708942384) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522881) (lf 1044912086343778316) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4765048839) (lf 3375485) (lf 1098968476817391652) (lf 4765048839)) (node (lf 32438747488267) (lf 8043564121643404345360) (lf 32438747488267) (lf 32438747488267)) (node (lf 1712209) (lf 8855365002464456196160) (lf 1712209) (lf 1712209)) (node (lf 7986798647) (lf 122609505796164) (lf 7986798647) (lf 7986798647))) (node (node (lf 3154255887) (lf 113260637044760) (lf 93465736675370) (lf 3154255887)) (node (lf 958515) (lf 95663954444312) (lf 958515) (lf 958515)) (node (lf 1567305453124927516) (lf 1004411577682149384) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 2105583) (lf 6789032397843495747592) (lf 2105583) (lf 2105583))) (node (node (lf 2214797321) (lf 819750794189783086) (lf 7674674294856513683506) (lf 2214797321)) (node (lf 138001260109995) (lf 7084369465202851627036) (lf 138001260109995) (lf 138001260109995)) (node (lf 7449944167) (lf 1004418176631062564) (lf 7449944167) (lf 7449944167)) (node (lf 3522845) (lf 936823496532164616) (lf 3522845) (lf 3522845))) (node (node (lf 2214830097) (lf 1135020368882270286) (lf 9003002003250161090620) (lf 2214830097)) (node (lf 1630279) (lf 11275075670) (lf 1630279) (lf 1630279)) (node (lf 16040943791) (lf 127550328660016) (lf 16040943791) (lf 16040943791)) (node (lf 3244363) (lf 7305658340891777351716) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1188963496369373188) (lf 105564055560256) (lf 6936804525309719674918) (lf 1188963496369373188)) (node (lf 103365502861452) (lf 7600923328666862616592) (lf 103365502861452) (lf 103365502861452)) (node (lf 16174948497) (lf 1135020364117311566) (lf 16174948497) (lf 16174948497)) (node (lf 8389615675) (lf 936857580520210502) (lf 8389615675) (lf 8389615675))) (node (node (lf 9346855575561) (lf 92369916755996) (lf 846777889042399280) (lf 9346855575561)) (node (lf 65424633258023) (lf 1135009369000722456) (lf 65424633258023) (lf 65424633258023)) (node (lf 778319) (lf 860277698176778252) (lf 778319) (lf 778319)) (node (lf 8658067553) (lf 738665112927502344) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698127515) (lf 1135002774548742190) (lf 8117477217419641045042) (lf 14698127515)) (node (lf 8389107741) (lf 9298023790048298139676) (lf 8389107741) (lf 8389107741)) (node (lf 15503777959) (lf 122606687125542) (lf 15503777959) (lf 15503777959)) (node (lf 3162411) (lf 8560036924712169029644) (lf 3162411) (lf 3162411))) (node (node (lf 352291) (lf 13087211616) (lf 127550597431364) (lf 352291)) (node (lf 1630345) (lf 8855256906177794457646) (lf 1630345) (lf 1630345)) (node (lf 62129454063665) (lf 1004411580500721714) (lf 62129454063665) (lf 62129454063665)) (node (lf 3359067) (lf 90164517273636) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 155653) (lf 3244381) (lf 990882084149395492) (lf 155653)) (node (lf 1466531) (lf 1135039058432458864) (lf 1044943972449714246) (lf 1466531)) (node (lf 1908873) (lf 8855274920576303972398) (lf 1908873) (lf 1908873)) (node (lf 1153054011731804368) (lf 1044957721042681906) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 11342520453) (lf 107212047581200) (lf 7305757421183091310630) (lf 11342520453)) (node (lf 1433647) (lf 864770301345923088) (lf 1433647) (lf 1433647)) (node (lf 12470512453668972421186) (lf 131948912312406) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980599019) (lf 1044943972181205062) (lf 16980599019) (lf 16980599019))) (node (node (lf 26940249612301) (lf 878301993364799516) (lf 990893079265738800) (lf 26940249612301)) (node (lf 93696104730989123407757334) (lf 113255469662232) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12986944728738600452128) (lf 122604942131212) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 8657969249) (lf 765686706665242632) (lf 8657969249) (lf 8657969249))) (node (node (lf 14698373275) (lf 100066497577014) (lf 1098976173398786098) (lf 14698373275)) (node (lf 16980091067) (lf 981870486714236956) (lf 16980091067) (lf 16980091067)) (node (lf 13282196226605860044900) (lf 1004418176765280294) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359023) (lf 801717702841729036) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1335443) (lf 3211625) (lf 9002839860469435924516) (lf 1335443)) (node (lf 127005338443943) (lf 1134986279256260624) (lf 127005338443943) (lf 127005338443943)) (node (lf 8634058124478159274122) (lf 95665565466670) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662515) (lf 1044957721445335096) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624254603) (lf 107212048089104) (lf 1098969576329019430) (lf 13624254603)) (node (lf 62126769446929) (lf 783712100156669976) (lf 62126769446929) (lf 62126769446929)) (node (lf 65426781003799) (lf 122607895044152) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727329235005) (lf 1004423677142073424) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 188435) (lf 85769960579100) (lf 115454224400432) (lf 188435)) (node (lf 35737953558553) (lf 8053850136) (lf 35737953558553) (lf 35737953558553)) (node (lf 1925349) (lf 1044912086343999500) (lf 1925349) (lf 1925349)) (node (lf 3326211) (lf 6936777487219280986120) (lf 3326211) (lf 3326211))) (node (node (lf 8117414157133615939724) (lf 107214866939962) (lf 7674755362948341383224) (lf 8117414157133615939724)) (node (lf 35738222010417) (lf 927837192024866862) (lf 35738222010417) (lf 35738222010417)) (node (lf 7315742763) (lf 1004411579963850794) (lf 7315742763) (lf 7315742763)) (node (lf 3359035) (lf 7453313345080875483148) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074117765) (lf 3195253) (lf 7674755351953225105444) (lf 11074117765)) (node (lf 128104447402121) (lf 864783497096069136) (lf 128104447402121) (lf 128104447402121)) (node (lf 43435743043599) (lf 8855301948771138011194) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980549875) (lf 103361341546556) (lf 16980549875) (lf 16980549875))) (node (node (lf 9731940491) (lf 13087604760) (lf 828755794488393770) (lf 9731940491)) (node (lf 1089971177395601554) (lf 11274993688) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9224371956933029675210) (lf 1004400582565707784) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609204125884) (lf 127550597431391) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1237015) (lf 11275075619) (lf 114356457701424) (lf 1237015)) (node (lf 32439015923739) (lf 6715398554930970476572) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047258149) (lf 860290893927120932) (lf 7047258149) (lf 7047258149)) (node (lf 3490065) (lf 8117414143935113560072) (lf 3490065) (lf 3490065))) (node (node (lf 1269911) (lf 1135014321366990912) (lf 103361341325372) (lf 1269911)) (node (lf 581699) (lf 927847087629516864) (lf 581699) (lf 581699)) (node (lf 1957999) (lf 12818350128) (lf 1957999) (lf 1957999)) (node (lf 3260741) (lf 8560226075896518934540) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208351879) (lf 3539325) (lf 801731996492890150) (lf 11208351879)) (node (lf 12550791339) (lf 7084369458605781860368) (lf 12550791339) (lf 12550791339)) (node (lf 1513271053890756686) (lf 981890279936835648) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 70926621122665) (lf 127556167467076) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 9731956875) (lf 10939531288) (lf 1044928579286925354) (lf 9731956875)) (node (lf 958521) (lf 864791188308672536) (lf 958521) (lf 958521)) (node (lf 14832853149) (lf 1004423672310235144) (lf 14832853149) (lf 14832853149)) (node (lf 2056415) (lf 8559919828922833928200) (lf 2056415) (lf 2056415))) (node (node (lf 3959660571) (lf 878307492130979886) (lf 7674692309255023198258) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 7084387479601361141788) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7986798663) (lf 105014367191076) (lf 7986798663) (lf 7986798663)) (node (lf 3522847) (lf 1098953083654602760) (lf 3522847) (lf 3522847))) (node (node (lf 6509830169) (lf 13087211606) (lf 936857579513495620) (lf 6509830169)) (node (lf 12027664488512300269574) (lf 131952670539872) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1974385) (lf 14966161456) (lf 1974385) (lf 1974385)) (node (lf 3490127) (lf 765702099828031524) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 155655) (lf 3408225) (lf 6936777502612443775012) (lf 155655)) (node (lf 15369314469) (lf 702640708586242064) (lf 1044949470007853136) (lf 15369314469)) (node (lf 50033081278475) (lf 8043645202929371578414) (lf 50033081278475) (lf 50033081278475)) (node (lf 1153054011731804368) (lf 860290895269298232) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1006739467) (lf 107213659176976) (lf 891803990382641190) (lf 1006739467)) (node (lf 96218744414351) (lf 79171280355344) (lf 96218744414351) (lf 96218744414351)) (node (lf 16309248211) (lf 1080983764853325914) (lf 16309248211) (lf 16309248211)) (node (lf 16846315707) (lf 1098987168514957382) (lf 16846315707) (lf 16846315707))) (node (node (lf 82208726765350394861289480) (lf 927831143905607708) (lf 103358656905264) (lf 82208726765350394861289480)) (node (lf 101717107859607) (lf 113257751363608) (lf 101717107859607) (lf 101717107859607)) (node (lf 843877) (lf 1004406080392364044) (lf 843877) (lf 843877)) (node (lf 17249050817) (lf 7674611221371986198536) (lf 17249050817) (lf 17249050817))) (node (node (lf 6241361947) (lf 1080963977066709046) (lf 8560136028093227171896) (lf 6241361947)) (node (lf 139101174472861) (lf 1134992876326535196) (lf 139101174472861) (lf 139101174472861)) (node (lf 1621361844068098150) (lf 122606687453222) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3506479) (lf 936825693676109836) (lf 3506479) (lf 3506479)))) (node (node (node (lf 872488965) (lf 3178861) (lf 846766897147379748) (lf 872488965)) (node (lf 100617059360903) (lf 6862891436130552741904) (lf 100617059360903) (lf 100617059360903)) (node (lf 14832771213) (lf 1135002771931463726) (lf 14832771213) (lf 14832771213)) (node (lf 16846315699) (lf 1099000916973879352) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624369291) (lf 107212048171024) (lf 93463052156970) (lf 13624369291)) (node (lf 1369155863667154960) (lf 927827290380009496) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 51133398278219) (lf 1004379691844468744) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658288700) (lf 1098992666073096272) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3422773267) (lf 1135014318951071772) (lf 134148203774000) (lf 3422773267)) (node (lf 8120705081) (lf 138546787581976) (lf 8120705081) (lf 8120705081)) (node (lf 1925351) (lf 122604942622732) (lf 1925351) (lf 1925351)) (node (lf 3227913) (lf 6936804508817045258248) (lf 3227913) (lf 3227913))) (node (node (lf 778273) (lf 107215269314624) (lf 9002947957855609290808) (lf 778273)) (node (lf 96718788228421268288176160) (lf 95668786888750) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16846250187) (lf 105014769844266) (lf 16846250187) (lf 16846250187)) (node (lf 3522875) (lf 828739304498331660) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1543577607) (lf 3375481) (lf 8560226089090658467876) (lf 1543577607)) (node (lf 128105521160329) (lf 92368641392656) (lf 128105521160329) (lf 128105521160329)) (node (lf 131405666967755) (lf 981886981401952314) (lf 131405666967755) (lf 131405666967755)) (node (lf 8121147507) (lf 108864469516356) (lf 8121147507) (lf 8121147507))) (node (node (lf 10537279629) (lf 107214597963800) (lf 7453331375972059414570) (lf 10537279629)) (node (lf 3825623077) (lf 11275272216) (lf 3825623077) (lf 3825623077)) (node (lf 9224371956382669815962) (lf 846751503112175624) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007727) (lf 1099005867393450088) (lf 1007727) (lf 1007727))) (node (node (lf 5838675991) (lf 131952670957680) (lf 120953527566384) (lf 5838675991)) (node (lf 94905178124558541550665770) (lf 783712102841171996) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7852564549) (lf 891817740586237988) (lf 7852564549) (lf 7852564549)) (node (lf 3326229) (lf 936823494653018120) (lf 3326229) (lf 3326229))) (node (node (lf 1237135) (lf 113262784675918) (lf 8117504244514963456060) (lf 1237135)) (node (lf 1663171) (lf 1080969474960392256) (lf 1663171) (lf 1663171)) (node (lf 7584210991) (lf 111063492804656) (lf 7584210991) (lf 7584210991)) (node (lf 3211591) (lf 1044912086612508684) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7305658333200028598407) (lf 3441023) (lf 891803990382477350) (lf 7305658333200028598407)) (node (lf 15772115115) (lf 819734305072136208) (lf 15772115115) (lf 15772115115)) (node (lf 1712335) (lf 9298239982621621616704) (lf 1712335) (lf 1712335)) (node (lf 13872496543863466164280) (lf 7248535620) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11745222795) (lf 10939727896) (lf 846774590507466800) (lf 11745222795)) (node (lf 958501) (lf 100063611633688) (lf 958501) (lf 958501)) (node (lf 1810589) (lf 1044957718224109576) (lf 1810589) (lf 1810589)) (node (lf 1958111) (lf 6567779555349635563528) (lf 1958111) (lf 1958111))) (node (node (lf 3959644171) (lf 95663954616366) (lf 9002857882564526833714) (lf 3959644171)) (node (lf 68723839311931) (lf 837755300651417628) (lf 68723839311931) (lf 68723839311931)) (node (lf 16577798375) (lf 1004396186532397094) (lf 16577798375) (lf 16577798375)) (node (lf 3309861) (lf 7674584201973245181964) (lf 3309861) (lf 3309861))) (node (node (lf 10805813393) (lf 1080983768276009050) (lf 111057922768964) (lf 10805813393)) (node (lf 13893165191) (lf 1135039058768003184) (lf 13893165191) (lf 13893165191)) (node (lf 62129856913489) (lf 134155384815664) (lf 62129856913489) (lf 62129856913489)) (node (lf 3162451) (lf 7674611236765148987428) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 801730900873592868) (lf 1138821)) (node (lf 30239724199943) (lf 837748699420622864) (lf 1099005860212736104) (lf 30239724199943)) (node (lf 12175328513094792527882) (lf 9298023799943902789678) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7852679219) (lf 891817741928415288) (lf 7852679219) (lf 7852679219))) (node (node (lf 2885804043) (lf 878301992559493136) (lf 91266713419814) (lf 2885804043)) (node (lf 855780147877691534) (lf 9298140877041540218896) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1089990970752647314) (lf 1135026961187274842) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 9298289549712696230074) (lf 990902975072010314) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 114908697059469) (lf 981874339434151964) (lf 945859281344233520) (lf 114908697059469)) (node (lf 9076653869361651925158) (lf 131948912230424) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 942183) (lf 891789698409218060) (lf 942183) (lf 942183)) (node (lf 3187075) (lf 828737101985349640) (lf 3187075) (lf 3187075))) (node (node (lf 6241361933) (lf 864793393975787578) (lf 936849882932084792) (lf 6241361933)) (node (lf 516155) (lf 85769960816668) (lf 516155) (lf 516155)) (node (lf 16175145189) (lf 1004400584847409194) (lf 16175145189) (lf 16175145189)) (node (lf 3244337) (lf 1098955282677366796) (lf 3244337) (lf 3244337)))) (node (node (node (lf 106501) (lf 3342701) (lf 936838887815807012) (lf 106501)) (node (lf 8486285992611741450374) (lf 8043483056850111528976) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 120960239353996) (lf 864791192066850870) (lf 120960239353996) (lf 120960239353996)) (node (lf 68727597867123) (lf 1004411581171810364) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 15944059559947) (lf 107212048367632) (lf 1044928579018031146) (lf 15944059559947)) (node (lf 7718002739) (lf 1080949679992307736) (lf 7718002739) (lf 7718002739)) (node (lf 51133398212635) (lf 1004393985495842824) (lf 51133398212635) (lf 51133398212635)) (node (lf 139105067245757) (lf 115455969452114) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14161436819) (lf 107214867333178) (lf 108858899480624) (lf 14161436819)) (node (lf 105565532897448) (lf 864783497901375516) (lf 105565532897448) (lf 105565532897448)) (node (lf 1925315) (lf 860280998322323492) (lf 1925315) (lf 1925315)) (node (lf 3178765) (lf 8117396129536604045320) (lf 3178765) (lf 3178765))) (node (node (lf 188431) (lf 107215269396544) (lf 1044936275868319800) (lf 188431)) (node (lf 141300197695649) (lf 1080963977402253366) (lf 141300197695649) (lf 141300197695649)) (node (lf 68727060930667) (lf 97860763140144) (lf 68727060930667) (lf 68727060930667)) (node (lf 3440961) (lf 846753703007846412) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4764852231) (lf 3539321) (lf 990882085223497764) (lf 4764852231)) (node (lf 1044936279962468488) (lf 7084333429808762830864) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8781650092566125297806) (lf 1080966173204283450) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7986896983) (lf 111057050353732) (lf 7986896983) (lf 7986896983))) (node (node (lf 1286285) (lf 107214866432024) (lf 891806189405896746) (lf 1286285)) (node (lf 499763) (lf 864786790262095896) (lf 499763) (lf 499763)) (node (lf 68725718605853) (lf 122604673859592) (lf 68725718605853) (lf 68725718605853)) (node (lf 115457138689183988937637950) (lf 6124949611188743929864) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12282159239) (lf 138551552704636) (lf 134148204101680) (lf 12282159239)) (node (lf 103916399648923) (lf 783712105122873372) (lf 103916399648923) (lf 103916399648923)) (node (lf 15638241445) (lf 936853736860024868) (lf 15638241445) (lf 15638241445)) (node (lf 3375389) (lf 891787500258377736) (lf 3375389) (lf 3375389))) (node (node (lf 8191210140627507527822) (lf 113260637388878) (lf 8560235109484052758588) (lf 8191210140627507527822)) (node (lf 1459221259480481796) (lf 1080977171541786702) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175194319) (lf 115455096930352) (lf 16175194319) (lf 16175194319)) (node (lf 3342663) (lf 6567788577942053109796) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9739988966106397196292) (lf 89620667195420) (lf 1098969576328527910) (lf 9739988966106397196292)) (node (lf 11476967565) (lf 8855274904083629555728) (lf 11476967565) (lf 11476967565)) (node (lf 132505178595473) (lf 8855419053356566134862) (lf 132505178595473) (lf 132505178595473)) (node (lf 8389615731) (lf 134155384815684) (lf 8389615731) (lf 8389615731))) (node (node (lf 13892968591) (lf 138549404860440) (lf 1044932977064558640) (lf 13892968591)) (node (lf 31339772796951) (lf 102261024309272) (lf 31339772796951) (lf 31339772796951)) (node (lf 794719) (lf 1098983321566609416) (lf 794719) (lf 794719)) (node (lf 2105473) (lf 7674584199774221926408) (lf 2105473) (lf 2105473))) (node (node (lf 10537361555) (lf 95665565057059) (lf 97863783186482) (lf 10537361555)) (node (lf 4362575901) (lf 864776896805077020) (lf 4362575901) (lf 4362575901)) (node (lf 16040911015) (lf 1004403883113906214) (lf 16040911015) (lf 16040911015)) (node (lf 3227943) (lf 6936723446222775697420) (lf 3227943) (lf 3227943))) (node (node (lf 1335331) (lf 131952334995552) (lf 115455969345604) (lf 1335331)) (node (lf 15638077639) (lf 7600878309163263246382) (lf 15638077639) (lf 15638077639)) (node (lf 62129722695729) (lf 1004406082942500914) (lf 62129722695729) (lf 62129722695729)) (node (lf 3424599) (lf 801730896981262372) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204359) (lf 3228003) (lf 7305739405685070168100) (lf 1204359)) (node (lf 10847144912192639614982) (lf 981863889643962384) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15772278987) (lf 1080959575597432878) (lf 15772278987) (lf 15772278987)) (node (lf 7718199347) (lf 936849883938816056) (lf 7718199347) (lf 7718199347))) (node (node (lf 5033517067) (lf 878307490117713936) (lf 8117477210822571278374) (lf 5033517067)) (node (lf 8781505959233624260750) (lf 1080943083460100112) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 2007261) (lf 1135039055815180400) (lf 2007261) (lf 2007261)) (node (lf 70926889558125) (lf 111057922941002) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 936836693155233932) (lf 1080953531236483100) (lf 1098981670956531760) (lf 936836693155233932)) (node (lf 1515577) (lf 1080983764853276696) (lf 1515577) (lf 1515577)) (node (lf 876611) (lf 1004418175020449804) (lf 876611) (lf 876611)) (node (lf 3252619) (lf 936823494652854280) (lf 3252619) (lf 3252619))) (node (node (lf 121508719730829) (lf 1080966176089964602) (lf 1098979471933341752) (lf 121508719730829)) (node (lf 1564859) (lf 1134992876326813724) (lf 1564859) (lf 1564859)) (node (lf 1925227) (lf 1004406082405629994) (lf 1925227) (lf 1925227)) (node (lf 3408183) (lf 801717706734059532) (lf 3408183) (lf 3408183)))) (node (node (node (lf 565253) (lf 3457393) (lf 1098968476817063972) (lf 565253)) (node (lf 92919941079177) (lf 9297861653864642740240) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535523139655) (lf 100063611977782) (lf 44535523139655) (lf 44535523139655)) (node (lf 8389599349) (lf 1004423675799896124) (lf 8389599349) (lf 8389599349))) (node (node (lf 1206973497100812292) (lf 89620666875928) (lf 801734196724121642) (lf 1206973497100812292)) (node (lf 133602945163411) (lf 100066832859160) (lf 133602945163411) (lf 133602945163411)) (node (lf 104576584825608357357961242) (lf 105012487651336) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606975708) (lf 120953527591004) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 237593) (lf 107215269986368) (lf 111057922768944) (lf 237593)) (node (lf 105565532897448) (lf 92369446502428) (lf 105565532897448) (lf 105565532897448)) (node (lf 1876069) (lf 860285396368900132) (lf 1876069) (lf 1876069)) (node (lf 3326221) (lf 846751501300236296) (lf 3326221) (lf 3326221))) (node (node (lf 1319063) (lf 105564055994432) (lf 909830483788464188) (lf 1319063)) (node (lf 1153027620231151776) (lf 102265856458810) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1639371844329750628) (lf 122607894986800) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3547567) (lf 76973062258700) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 3391869) (lf 765703199339659302) (lf 9597689991)) (node (lf 58827831894059) (lf 783705506442493968) (lf 58827831894059) (lf 58827831894059)) (node (lf 62128917192783) (lf 927847084408291392) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986667575) (lf 115455096930372) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301739535) (lf 113262784528408) (lf 8560226092389193351210) (lf 5301739535)) (node (lf 4094107685) (lf 1080959575597105176) (lf 4094107685) (lf 4094107685)) (node (lf 1567320846287716380) (lf 1004413776705437704) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 2105567) (lf 6936606350433440595976) (lf 2105567) (lf 2105567))) (node (node (lf 3825410057) (lf 837765199141748782) (lf 8560118010396182773810) (lf 3825410057)) (node (lf 7010609527555859234970) (lf 819740900531290140) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7986815079) (lf 990896932388569124) (lf 7986815079) (lf 7986815079)) (node (lf 3359007) (lf 9002947931467330224136) (lf 3359007) (lf 3359007))) (node (node (lf 4362346525) (lf 10939531350) (lf 1044938474891575356) (lf 4362346525)) (node (lf 56630687948871) (lf 131952670539862) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911055) (lf 127556167467056) (lf 16040911055) (lf 16040911055)) (node (lf 3293515) (lf 7453232293481722200100) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1188963496839159814) (lf 113260637044803) (lf 828753595465138214) (lf 1188963496839159814)) (node (lf 12617859236) (lf 864770299064221712) (lf 12617859236) (lf 12617859236)) (node (lf 1728595) (lf 1080977168320561230) (lf 1728595) (lf 1728595)) (node (lf 8255332443) (lf 945864779774967878) (lf 8255332443) (lf 8255332443))) (node (node (lf 26939175854089) (lf 107213659275292) (lf 101159633616944) (lf 26939175854089)) (node (lf 65424633159703) (lf 105558888153112) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827035) (lf 1004392886252634124) (lf 1827035) (lf 1827035)) (node (lf 8658067521) (lf 9002749773083725561864) (lf 8658067521) (lf 8658067521))) (node (node (lf 12550627475) (lf 1135014320159031342) (lf 9002947954557074407474) (lf 12550627475)) (node (lf 12953559227) (lf 927827291588378652) (lf 12953559227) (lf 12953559227)) (node (lf 9076870068535266164902) (lf 1004411579695415334) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195179) (lf 747674511205515276) (lf 3195179) (lf 3195179))) (node (node (lf 417827) (lf 138549404860512) (lf 1099005860212703300) (lf 417827)) (node (lf 15637995657) (lf 819750797746552878) (lf 15637995657) (lf 15637995657)) (node (lf 111225898279995991998988336) (lf 1004413779524010034) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3391835) (lf 891802890870849572) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 286725) (lf 3277149) (lf 1044925280483147812) (lf 286725)) (node (lf 1351717) (lf 1135039060579942512) (lf 1098987168515063878) (lf 1351717)) (node (lf 127557309087880) (lf 837765196256067630) (lf 127557309087880) (lf 127557309087880)) (node (lf 140753663541480) (lf 105015306715186) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 11342585993) (lf 734172510832263184) (lf 7674692302657953431590) (lf 11342585993)) (node (lf 26941189349415) (lf 9298023783451228373008) (lf 26941189349415) (lf 26941189349415)) (node (lf 12470404365078690807826) (lf 8053850198) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16980599003) (lf 1044957722384859206) (lf 16980599003) (lf 16980599003))) (node (node (lf 44533509398541) (lf 837759151358033948) (lf 1044936275599491120) (lf 44533509398541)) (node (lf 101717107957927) (lf 981897974504865816) (lf 101717107957927) (lf 101717107957927)) (node (lf 12987084341976450695200) (lf 1004400582834143244) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8657969217) (lf 6789167505832317108232) (lf 8657969217) (lf 8657969217))) (node (node (lf 8043618171440365453450) (lf 981891933365026870) (lf 846777889579302968) (lf 8043618171440365453450)) (node (lf 139100906021021) (lf 85768350122012) (lf 139100906021021) (lf 139100906021021)) (node (lf 13282196226605860044900) (lf 1004423674323501094) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3408175) (lf 828739301008605196) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1597587) (lf 3228009) (lf 846766894463025188) (lf 1597587)) (node (lf 100616656707719) (lf 756690508969115664) (lf 100616656707719) (lf 100616656707719)) (node (lf 14832771275) (lf 1135002771931267118) (lf 14832771275) (lf 14832771275)) (node (lf 16577880275) (lf 105015709368376) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476787339) (lf 981874338628845584) (lf 801734195516145706) (lf 11476787339)) (node (lf 1369129474381430800) (lf 819740897712504856) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 12618104422856248672278) (lf 122608834625599) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68726792364093) (lf 1044949469739343952) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 221203) (lf 107212853674012) (lf 120952453627952) (lf 221203)) (node (lf 66524816023607) (lf 138546787385368) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990885) (lf 1044957718492545036) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 801715505026449416) (lf 3350935) (lf 3350935))) (node (node (lf 990895282651873420) (lf 1135009371618508858) (lf 8117504242315940200504) (lf 990895282651873420)) (node (lf 96716463925156082222497824) (lf 95668786610222) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7181262891) (lf 1004423674591936554) (lf 7181262891) (lf 7181262891)) (node (lf 3391803) (lf 7674674273965792755724) (lf 3391803) (lf 3391803)))) (node (node (node (lf 90169349832837) (lf 3277173) (lf 8560199067492894195748) (lf 90169349832837)) (node (lf 101716168319113) (lf 927833891879370768) (lf 101716168319113) (lf 101716168319113)) (node (lf 100949364644900102929465358) (lf 864793391090106426) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980549861) (lf 122608163848252) (lf 16980549861) (lf 16980549861))) (node (node (lf 1155211) (lf 95668450738200) (lf 7674674290458467172394) (lf 1155211)) (node (lf 1089973376418857106) (lf 119858042454040) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8191345281055680184474) (lf 1004403881100640264) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056887) (lf 127558314983528) (lf 1056887) (lf 1056887))) (node (node (lf 1677910035) (lf 11275624544) (lf 1098992666072973360) (lf 1677910035)) (node (lf 67623924949035) (lf 6862972507520915324956) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852630117) (lf 1004406082002976804) (lf 7852630117) (lf 7852630117)) (node (lf 3522833) (lf 8560136001704948105224) (lf 3522833) (lf 3522833))) (node (node (lf 1269903) (lf 113262784593998) (lf 1098981670956597308) (lf 1269903)) (node (lf 614467) (lf 105564391260224) (lf 614467) (lf 614467)) (node (lf 7584211051) (lf 6375899184) (lf 7584211051) (lf 7584211051)) (node (lf 3293509) (lf 936825695555420172) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355835527) (lf 3359103) (lf 828753594659766310) (lf 13355835527)) (node (lf 11745452171) (lf 819734302790434832) (lf 11745452171) (lf 11745452171)) (node (lf 1513262256791076880) (lf 1080969471202164800) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 66528306077753) (lf 127550328922180) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9731956871) (lf 13087014936) (lf 9003056036550084984874) (lf 9731956871)) (node (lf 499749) (lf 100061329932312) (lf 499749) (lf 499749)) (node (lf 16980353243) (lf 1044909887320481800) (lf 16980353243) (lf 16980353243)) (node (lf 2056383) (lf 630578721870413832) (lf 2056383) (lf 2056383))) (node (node (lf 6107144219) (lf 107214061355054) (lf 8117414167024857743410) (lf 6107144219)) (node (lf 1548349) (lf 8043618171436002656284) (lf 1548349) (lf 1548349)) (node (lf 7986798631) (lf 122606553235492) (lf 7986798631) (lf 7986798631)) (node (lf 3178789) (lf 738667307924226060) (lf 3178789) (lf 3178789))) (node (node (lf 4362346513) (lf 138551552344150) (lf 990900775847247940) (lf 4362346513)) (node (lf 12027736546106338197510) (lf 11275272288) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129856946281) (lf 134148203733040) (lf 62129856946281) (lf 62129856946281)) (node (lf 3539279) (lf 6567806592340562624548) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 155659) (lf 3440993) (lf 801730898189238308) (lf 155659)) (node (lf 15369281669) (lf 92368640606224) (lf 9003056057440805912656) (lf 15369281669)) (node (lf 58829979607051) (lf 864786792409727022) (lf 58829979607051) (lf 58829979607051)) (node (lf 140753663492304) (lf 1004406083345154104) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 1812045835) (lf 783715955024183312) (lf 936839987327434790) (lf 1812045835)) (node (lf 131403384971431) (lf 1080943082923016208) (lf 131403384971431) (lf 131403384971431)) (node (lf 14698569875) (lf 119854821277786) (lf 14698569875) (lf 14698569875)) (node (lf 16846250203) (lf 1099000917913403462) (lf 16846250203) (lf 16846250203))) (node (node (lf 82209907356971112272592904) (lf 927848736091652124) (lf 891816085010481200) (lf 82209907356971112272592904)) (node (lf 135802102669479) (lf 1135020364117164056) (lf 135802102669479) (lf 135802102669479)) (node (lf 876645) (lf 105012756250636) (lf 876645) (lf 876645)) (node (lf 17248952513) (lf 8560054936911655288840) (lf 17248952513) (lf 17248952513))) (node (node (lf 2214830093) (lf 100066497855542) (lf 846777892263657528) (lf 2214830093)) (node (lf 16980091037) (lf 8855419025868775440412) (lf 16980091037) (lf 16980091037)) (node (lf 1621361844068098148) (lf 1099000915765919782) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3522863) (lf 990868890009862156) (lf 3522863) (lf 3522863)))) (node (node (node (lf 73733) (lf 3195245) (lf 9002857874867945439268) (lf 73733)) (node (lf 127005875364007) (lf 7084252365015470014480) (lf 127005875364007) (lf 127005875364007)) (node (lf 14765654218) (lf 837769594302578742) (lf 14765654218) (lf 14765654218)) (node (lf 16309182643) (lf 105015977476156) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624500363) (lf 1080953530431176720) (lf 909820588183650346) (lf 13624500363)) (node (lf 1466419) (lf 85767678558232) (lf 1466419) (lf 1466419)) (node (lf 67626206978131) (lf 860277697908342792) (lf 67626206978131) (lf 67626206978131)) (node (lf 114852675792889672121417788) (lf 1004423677276291154) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5570256915) (lf 95668787241006) (lf 936857579513495600) (lf 5570256915)) (node (lf 8120639513) (lf 783718704608559132) (lf 8120639513) (lf 8120639513)) (node (lf 1990887) (lf 1098983321835044876) (lf 1990887) (lf 1990887)) (node (lf 3260681) (lf 828737102790721544) (lf 3260681) (lf 3260681))) (node (node (lf 221207) (lf 981890282822516800) (lf 8560280143281303289912) (lf 221207)) (node (lf 96718788228421268019740704) (lf 1135002774884286510) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16846250155) (lf 93465736896554) (lf 16846250155) (lf 16846250155)) (node (lf 3350935) (lf 9002839847275296391180) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 3424633) (lf 936838889694953508) (lf 2617319431)) (node (lf 828755251310133384) (lf 1134999474738790416) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 131405666967695) (lf 9298140900131284402234) (lf 131405666967695) (lf 131405666967695)) (node (lf 8121147495) (lf 108858027065412) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187981) (lf 102258473984024) (lf 7674692304856976687146) (lf 1187981)) (node (lf 466995) (lf 138549740404760) (lf 466995) (lf 466995)) (node (lf 1810525) (lf 1004406080123928584) (lf 1810525) (lf 1810525)) (node (lf 1007679) (lf 134153237332076) (lf 1007679) (lf 1007679))) (node (node (lf 3691175955) (lf 131954482937968) (lf 1098999263142838320) (lf 3691175955)) (node (lf 94905178124558541550665754) (lf 8043564128240474112028) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852564517) (lf 891802892548751396) (lf 7852564517) (lf 7852564517)) (node (lf 3424537) (lf 990866690986770440) (lf 3424537) (lf 3424537))) (node (node (lf 1826967) (lf 1080977171206242382) (lf 8560226102284798001212) (lf 1826967)) (node (lf 1728707) (lf 105564391538752) (lf 1728707) (lf 1728707)) (node (lf 7449731119) (lf 122609103093808) (lf 7449731119) (lf 7449731119)) (node (lf 3227975) (lf 9003056020057410568204) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122313) (lf 3473791) (lf 936839987327270950) (lf 1122313)) (node (lf 102816082649227) (lf 9297978747454954586128) (lf 102816082649227) (lf 102816082649227)) (node (lf 16174948559) (lf 981897974504931406) (lf 16174948559) (lf 16174948559)) (node (lf 13872528070710259417144) (lf 14966161476) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 13892706443) (lf 8053612568) (lf 97861098684464) (lf 13892706443)) (node (lf 11363716799950966112292) (lf 1135007169977434136) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 16980353181) (lf 105012488142856) (lf 16980353181) (lf 16980353181)) (node (lf 1958079) (lf 6789140484234552836104) (lf 1958079) (lf 1958079))) (node (node (lf 6107127819) (lf 107214061436974) (lf 936846584397201458) (lf 6107127819)) (node (lf 4094124061) (lf 9297996768450533867548) (lf 4094124061) (lf 4094124061)) (node (lf 15638257863) (lf 122606686961702) (lf 15638257863) (lf 15638257863)) (node (lf 3326245) (lf 8560027917512914272268) (lf 3326245) (lf 3326245))) (node (node (lf 12953329821) (lf 119859854639194) (lf 1044949469739221060) (lf 12953329821)) (node (lf 15503777927) (lf 138549740404856) (lf 15503777927) (lf 15503777927)) (node (lf 62129856913457) (lf 860288695843356722) (lf 62129856913457) (lf 62129856913457)) (node (lf 3195219) (lf 8560054952304818077732) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1204357) (lf 3539297) (lf 9002812838871671652388) (lf 1204357)) (node (lf 10846928735012479320070) (lf 864770297587499024) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12175328519691862294538) (lf 927837187193028654) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7986896979) (lf 891813887665029176) (lf 7986896979) (lf 7986896979))) (node (node (lf 5033287691) (lf 837759150552727568) (lf 1098969576328691750) (lf 5033287691)) (node (lf 1071961176664260774) (lf 1080943082923098128) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1810643) (lf 131949449314400) (lf 1810643) (lf 1810643)) (node (lf 2072701) (lf 1004423676739420234) (lf 2072701) (lf 2072701))) (node (node (lf 114909770817677) (lf 981891931620196380) (lf 990895278289027120) (lf 114909770817677)) (node (lf 9076653869361651925142) (lf 8053768216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 843843) (lf 1004411577950584844) (lf 843843) (lf 843843)) (node (lf 3195139) (lf 846751500763267080) (lf 3195139) (lf 3195139))) (node (node (lf 6241624093) (lf 878307492936286266) (lf 990893079265837112) (lf 6241624093)) (node (lf 516151) (lf 1134992876326617116) (lf 516151) (lf 516151)) (node (lf 15638241449) (lf 860288695306485802) (lf 15638241449) (lf 15638241449)) (node (lf 3326257) (lf 6789203536828359393292) (lf 3326257) (lf 3326257)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 990882084149559332) (lf 2483134469)) (node (lf 8486322021408760414342) (lf 702640713149677584) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14765605004) (lf 100062001283126) (lf 14765605004) (lf 14765605004)) (node (lf 8121131123) (lf 1004413780195098684) (lf 8121131123) (lf 8121131123))) (node (node (lf 15944059559941) (lf 1134996725959720976) (lf 93465736511530) (lf 15944059559941)) (node (lf 63225878437907) (lf 85769960259608) (lf 63225878437907) (lf 63225878437907)) (node (lf 67626072694859) (lf 860280996443275272) (lf 67626072694859) (lf 67626072694859)) (node (lf 141304224719069) (lf 122609640243282) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 945853788618670227) (lf 105564391079971) (lf 1098987168514752560) (lf 945853788618670227)) (node (lf 105565532897448) (lf 927833892684677148) (lf 105565532897448) (lf 105565532897448)) (node (lf 1990851) (lf 1004396186398179364) (lf 1990851) (lf 1990851)) (node (lf 3195149) (lf 8560117987306438590472) (lf 3195149) (lf 3195149))) (node (node (lf 778263) (lf 1080969474624847936) (lf 9003056044246666379320) (lf 778263)) (node (lf 869299194305118368) (lf 100066833399862) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 68727060930661) (lf 105015306240048) (lf 68727060930661) (lf 68727060930661)) (node (lf 3473729) (lf 891789696731480076) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2617434119) (lf 3187075) (lf 1044925280752042020) (lf 2617434119)) (node (lf 1044936279962452104) (lf 7600842263873569800208) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8781650092566125265038) (lf 1135009369001230394) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7986896951) (lf 122609103093828) (lf 7986896951) (lf 7986896951))) (node (node (lf 1171471) (lf 105564055535640) (lf 936842186350690346) (lf 1171471)) (node (lf 417829) (lf 95663283355672) (lf 417829) (lf 417829)) (node (lf 68725987057693) (lf 891817738707189768) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105595) (lf 6272523563778688778248) (lf 2105595) (lf 2105595))) (node (node (lf 100065692762246) (lf 819750793317302307) (lf 6936804531906789441586) (lf 100065692762246)) (node (lf 138001394393267) (lf 9297942725255005323292) (lf 138001394393267) (lf 138001394393267)) (node (lf 16443547813) (lf 936838888822538276) (lf 16443547813) (lf 16443547813)) (node (lf 3391773) (lf 909801898767892488) (lf 3391773) (lf 3391773))) (node (node (lf 1318945) (lf 113262784872526) (lf 8560280145480326545468) (lf 1318945)) (node (lf 1459221259480481796) (lf 113260972933198) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175194287) (lf 122609640030256) (lf 16175194287) (lf 16175194287)) (node (lf 3162443) (lf 6789149506826970382372) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9739988966106397196292) (lf 11275624515) (lf 7674647266661679644710) (lf 9739988966106397196292)) (node (lf 12684976269) (lf 837748703581650960) (lf 12684976269) (lf 12684976269)) (node (lf 1974481) (lf 981897976518230094) (lf 1974481) (lf 1974481)) (node (lf 8389615723) (lf 909835982755938374) (lf 8389615723) (lf 8389615723))) (node (node (lf 7600842263877932630150) (lf 138546787147800) (lf 97863783039024) (lf 7600842263877932630150)) (node (lf 65424767508519) (lf 1080966172666970136) (lf 65424767508519) (lf 65424767508519)) (node (lf 778331) (lf 1098953083654496264) (lf 778331) (lf 778331)) (node (lf 8658067577) (lf 8117306057544056471560) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537361547) (lf 95668451344430) (lf 1098976173398458418) (lf 10537361547)) (node (lf 8389140541) (lf 8855301932278463594524) (lf 8389140541) (lf 8389140541)) (node (lf 16577781959) (lf 1004406082137194534) (lf 16577781959) (lf 16577781959)) (node (lf 3309863) (lf 7305658327697637818380) (lf 3309863) (lf 3309863))) (node (node (lf 303139) (lf 131954482479200) (lf 1044956066809086020) (lf 303139)) (node (lf 14027382921) (lf 8043600166933097791534) (lf 14027382921) (lf 14027382921)) (node (lf 70926084186193) (lf 105015306387506) (lf 70926084186193) (lf 70926084186193)) (node (lf 3490135) (lf 828752495148138532) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335431) (lf 3309923) (lf 7674674287159932289060) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 79171279847440) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893197963) (lf 8855419035764380090414) (lf 13893197963) (lf 13893197963)) (node (lf 16577896691) (lf 1004418177973239864) (lf 16577896691) (lf 16577896691))) (node (node (lf 9597722763) (lf 927831143100301328) (lf 8560226090190170095654) (lf 9597722763)) (node (lf 35737416622097) (lf 9298239956233342550032) (lf 35737416622097) (lf 35737416622097)) (node (lf 16376365266) (lf 122606552866852) (lf 16376365266) (lf 16376365266)) (node (lf 70926889492573) (lf 1099000918181838922) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 936836693155233928) (lf 1080971123422527516) (lf 108856349327408) (lf 936836693155233928)) (node (lf 4362543159) (lf 119854821228568) (lf 4362543159) (lf 4362543159)) (node (lf 942115) (lf 990868890211549196) (lf 942115) (lf 942115)) (node (lf 3285391) (lf 1044909887320358920) (lf 3285391) (lf 3285391))) (node (node (lf 846764701413228684) (lf 102262634922019) (lf 7674737348549831868472) (lf 846764701413228684)) (node (lf 1564855) (lf 819750800967778350) (lf 1564855) (lf 1564855)) (node (lf 7449976939) (lf 105014769516586) (lf 7449976939) (lf 7449976939)) (node (lf 3424567) (lf 9002812825677532119052) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630814725) (lf 3482023) (lf 7674737337554715590692) (lf 4630814725)) (node (lf 128104447402149) (lf 783718703803252752) (lf 128104447402149) (lf 128104447402149)) (node (lf 61028331806795) (lf 1080963974181027894) (lf 61028331806795) (lf 61028331806795)) (node (lf 8121131109) (lf 1044940129527726140) (lf 8121131109) (lf 8121131109))) (node (node (lf 1206980094371930122) (lf 107212852920344) (lf 7674647268860702900266) (lf 1206980094371930122)) (node (lf 133603213598867) (lf 102265856147480) (lf 133603213598867) (lf 133603213598867)) (node (lf 104576584825608357357895706) (lf 74773166424072) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609606975676) (lf 122610311331932) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 204805) (lf 113260973285454) (lf 945870276460675120) (lf 204805)) (node (lf 12886417576) (lf 1080956280015552540) (lf 12886417576) (lf 12886417576)) (node (lf 7315726437) (lf 1004400584444756004) (lf 7315726437) (lf 7315726437)) (node (lf 3375377) (lf 7453331357280361742344) (lf 3375377) (lf 3375377))) (node (node (lf 1319055) (lf 105561169879104) (lf 936852081955340348) (lf 1319055)) (node (lf 1153027620231119008) (lf 1080966176425508922) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1639378441600868458) (lf 103358321360944) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3178821) (lf 7674737324360576057356) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10134560903) (lf 3416479) (lf 6789167522324991524902) (lf 10134560903)) (node (lf 10994736881380318601250) (lf 8855220860888101011472) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 53331750412305) (lf 105559559422016) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880247) (lf 122609640030276) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301723147) (lf 10939449368) (lf 9002947950159027896362) (lf 5301723147)) (node (lf 499769) (lf 95665565057048) (lf 499769) (lf 499769)) (node (lf 1567320846489067548) (lf 936823495659749384) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 2105535) (lf 630578719186059272) (lf 2105535) (lf 2105535))) (node (node (lf 10330428900450345598984) (lf 864786790262095907) (lf 828760195219259442) (lf 10330428900450345598984)) (node (lf 9224227824150620029098) (lf 8855256896282189807644) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047274567) (lf 1004423674189283364) (lf 7047274567) (lf 7047274567)) (node (lf 3440927) (lf 990866692060708872) (lf 3440927) (lf 3440927))) (node (node (lf 6509830173) (lf 13087014998) (lf 9003056046445689634876) (lf 6509830173)) (node (lf 47834057990151) (lf 119858042503258) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911023) (lf 127558314950704) (lf 16040911023) (lf 16040911023)) (node (lf 3359055) (lf 8117315080136474017828) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1188963496839159812) (lf 10939531331) (lf 7674674288259443916838) (lf 1188963496839159812)) (node (lf 11409850508) (lf 8043645186436697161744) (lf 11409850508) (lf 11409850508)) (node (lf 63228026216531) (lf 9298239990318203011150) (lf 63228026216531) (lf 63228026216531)) (node (lf 8255332411) (lf 1004418178912763974) (lf 8255332411) (lf 8255332411))) (node (node (lf 18143082815497) (lf 783712100156727324) (lf 891813885987192880) (lf 18143082815497)) (node (lf 93694038668630720082395158) (lf 105559559241752) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827023) (lf 1004393985764278284) (lf 1827023) (lf 1827023)) (node (lf 8658034801) (lf 747672308155727880) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698111123) (lf 878304194132918326) (lf 990889781804892210) (lf 14698111123)) (node (lf 106115557187741) (lf 8855364982673246896156) (lf 106115557187741) (lf 106115557187741)) (node (lf 1908841) (lf 1004413778718703654) (lf 1908841) (lf 1908841)) (node (lf 3244331) (lf 6789167508031340363788) (lf 3244331) (lf 3244331))) (node (node (lf 1351843) (lf 138551552344160) (lf 134148204101700) (lf 1351843)) (node (lf 1908945) (lf 9297978763947629002798) (lf 1908945) (lf 1908945)) (node (lf 111225898279995991730552880) (lf 1004418177570586674) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3490139) (lf 909817289648767012) (lf 3490139) (lf 3490139)))))))
set_option maxRecDepth 524288 in
private def p35071 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8e610082388583081416042c5840a0b1224ac3cf092908c6100823086270e7c1894317873e0c5a918c39d24610b2610282c88587081416142c7840a0b1a138c20304e10fc61e583f087730e6c1dc43bb87360eea1dbc39b076d133627e84cc899313f426444c789fa131a265c4fd09954cb61e5932ca5bf07bc96f41a9840a06a2034c20100d14cfe2a98648a67b203c3a7c8510e9d0a6611882370aea0a6299dc5530b364ce629786488fef20543fb479f90a21e7a99bc5d70c0d4cd60c98ee6a66708c411980130a460842998c1ef07794cbe032932b04694cb6035857b07e14cae07880ed00514ca627a87090a0d3e3e88b81931f1d1d6e3de875aa64f1a241af450b89ea142a2e9c5d30ba214ea992c80f109f214442753218196069a771d321032e064c77153238ae2166a990cedd032a3d120bbc1ff00c24c6c01481ed01ca05dc0ea531f8e164a94989853aa63b0f342d8853a86c30e741b0531b8086018404453198b4a0244290826110421e0e3d78782804300640108088a62f0074044531580c208da989c5790aea1bca988c26506bd4c3e1518c12a61b1a241b052a58e164a92985c70d07754c262af80510b164c1e03d930590521cc64048730a60708042b882328c33036c14545678ace186417d8521043a1c9c4104363873a0d8a980c39d0d120d8a97fc17903494bf637b863d0d590a6e1d0829aa5f70e6c0f783b6843f07e4027821ea5f3150c2c552f7820228fc52282a114954bd62d285a723d94bce14b92f18bbe176c29d52ef83f6024413143d78a860f5a976c1ff04760c5c11c444d884a113421c52eba5d63c540818f86a5d7041c0848edaa5d31be435643d580720f52973c39d0c4218941af52e583f6027413147158a9216941e181fb012200e438a47c790121f1a3c2c5570c911dfe3e4874d8f5e1d323a1c70d0d81053e23181e90e0a13d42e6839901b60d04405881110d220fc3ae878510ce1d0c41e92e30516044408985fd0bfe09642b0804f012200b42d2853f04c61e043bf880910961c8440e87750022148410e814f0cae06e436a81610ce60d8a971c5cd07320a8c06d8288a5c303a408e52df871a4b7638683bca5b71bf41d552d989ea1c142318508a5af07c41de52d587860f562a483d4a5a73e2c13c910ca5a30f2c27f83f082430274130411b824206fc08d52cfa59e153c2a591fea59f40ec2a3903ca59b4b348f8854d24214b362a3854923e54b2e09a849486070e5c18152c98e561f02963c033005a3ee2954c39325514b1601983d480cf0f2c03380f507e148ce1839232a58700a491b82bd062d4b063d892bf90d21e1295ec80d0eaf217c3ab52bb8d0a1a0c29d52b98b52178a11ac201046948ce1009232877f0e6c1df52b78aa6166a95ac1b102214ace1e581f1023e019c07583f0a563059c25f445589fe03d422a52af8d16123426452ad8f72204e40a8812a5570e2c35f52a983d60eba953c68102e20d3a952c5d10de54a8e27e839d0d261bca0d4c62f026a0b120d3c1a7037606a2948c52125221702950c56900b60fa294fc20900f24a763b4872b90b21caa94dc5d70c154a6638586bca52f49fc3b552958d421702418c02d020602f238ec71d106216f2949c7cb0f7d1c8e1e887c70e461db410443d187860f42948c82d10ae2062947c5f50b794a362d185bc87b30f0c1ec528b8b4a16f2944c6a30b7d4a1e2fa85888333066426e528587aa1704941c7c324ff212c418477ba4fe1dea38ac2630ef61c543df83d8a503040405e47d78fae49fe42b87bea4fb153401e83d8a4f718b434982c6a4f3077c0dc85070eba21a440552778792184c095848a8e9720dc3a55275818249ce3eb88570e6949c60ca80c2a4df0534328815f0cde49b63a8881510a549ae2ea860aa4d306fc0de829b0dd20c62933c5d70535183e3cd88691099170e34384c880d315c4121830d00d208da2dfc5c30a1e16fa304c6090db6183a932c5a30b8149762898588a4a7162c3b8d25d0ee111562f084548d8b0e8414c46c38d861b5c36240098012000c929477989fe1152393c7270ef1498e3bb87d390121f4a926d24d0ef5498642b87d68f971c543e54007800e00042b0821aa4bf1f2c92ec8571045496e42b877aa4b31f343ec52518b4a49423f8c00700061694130471f8e3e1fc292bc009000249562af83e6904b162c38cc71910491f3638c87cca4a7168c20a5251905a1702927c033006200b47b5524d90ae20b2925c5c10b7a492637c85fe8ee721643b9429587420a523eec7230fb9491e3b988590ef9491637f866aa487215c3b8524190961dfa91fc6fb0e0a16e291ec5610b1548ee4089239907e1d0a91bc15502a600a21dec39b077948d606d829f022548ce0358236a4630dfc0f783bca45f1e94434885a875b0e4c1d6522da45a0cb418f8bb6a45b2f3c1918bb095cb48ac916832f06462b92916d22b186a0c84581522b865a0c7c1958aeca45311b41f852278bf617e48da5225837e071c0d24973860e0ce2104c1f70411224644889b9113a0a8c4b24891912225cc14f88b0a4470a84910c2a514a546068c085f90be644628c0d11b0bf6477287ad0f521ee17ec8c050f58bf217cc87a521f86560cb4478489185420a94448521d85420a94530521b84760a0a90cc6dd0dae061426443d387860f4a90bc1eb0755) (ReplayFast.packedGroup 6 0x1d643dc541d81ba04429dfd3bf07b1506e385929aa8334f7413283bd037606fc9ed54178dc64eaaa0ac1bf0779504e3f994119016142aa07c22d281b0ae4014540b84ca4c029ecc16506e64f62a04c1f125b9501e0bd81a48ebf48e43af47e18ffa1f82a02c1792601500e36c86e10d81500639e8834a7ff173c22346298c521bca9fec1ef27f71c3c1de53f98b9e0a229fbc1ef25fd4fd60598436a7e71c643b453f18db60a6a9f7d3cb26f94fb63ee8760a7d716bc13853e98d220d8a9f3c80b257e4b8c12c8280a7cb09949d581c726014f8e1bc86fd07594f8626b93df8df614229eec2650dae1b6c1b181c72755053e151814ea7b74eac3718362a7b319ec1a853d7899a4f560d48360a7a70eb435793d1908e1eca9e7c59926994f362c587190e6d4e1606b81b127094e460bd9390a6cf4d9c2fe53cb8f724f26409850aa78f11b49c6533d8a164cf40af40d181a206829aac70526aa4b629e2c31915c94f0e38c882ea783102422353bf8ede1f229ded2bf0e7d4eee13485b2a6cb0eac9b2815ea77348dc18c53b781c611229dac69309994ece23182a526e54dbe2e5936ea7630a7c06d937f875a4dfc08853af8d1a05f415f8364a75b03a49d5c2650d894ea62cc860890cb1094219475b8eb621929d3c08702354e960b8868106a14e8e0b884bea743096413f539f80c208d29ced3550a114ad695a819aa73715c411a5399829a057a9cbc17b09954e562e58446a727059c26a8679097d4e4620d84caa71f4a5c2e0537783be4dda9c6c41b08a94e2e42085fea713106c9c3c1850d26132a9c2c35104b21b129c1c70707594e0623c811ca6ff1d143dc537d8e120eb29bdc04304214de62048436a6ef4b649bad2bd03354dce38483ad26e34ab4284536f81ba111a9b6c0cf0871210e3dd8842a6d71c4c3df536980864d1a9b3d3630a154d963a887b8a6c7204c420536181d209949afc5d70d894d762f086c4a6b7173c14553598e3e1f129abc67909794d563579353908e20329a8d2d9269f48ec089534d88ee18229a5c47925c14d263e387608f071e0c3b153478aaa08429a2d109215243f438a8f86a687206c405532f8e4a202a98fc05d00be075298cc7210ec14c460dc881ea5e7175422b52ed8036022296dc0dd02254b1609a82c6a5871bec958c4d70a0d4a962eb8296a53f1eb440b52958f4a0d3a942c1350c5e0b1a93cc6ad0a8e1aba0a7c39d029d05de11e8176a4e3080498f526983f64c62226c3cd089949569768234a46b0e7c961522989ea49e290bc3c325090a6610082988acf07e42b3487387424bca438c031253d21be100932e90db00d4938486b8a8e4a521ebc03307ad21a634292a48c330e6430c485f87424c4242ec39325b521661e192c48243169c09048578e1e182a428c4f72561212e0e09268907f0f1492a48158a8a08221d7c393075d0a261cc828884bf07ec12f426383f6098a130c1fb04c110661e384189013079c91a450989ea14221f1c3c507c50fa61e283e8860b0e5c182421d83f2087210cc1f90431086e0fc821a842f07e410b428b87320a2a20ac3c708290c061cb830085ff0e5c17f434d872a0d323ffc393242d0eae1c983aa87530e4c1d443a787260e9a3dec3cb245112261e4848887cb0f141f243e7878a0f9a242c3c90909121e1e48486897f13dc25f444789f6111a3aec7bd0eb91eee3de87ba8f5b1ef43d647a38f7a1e8a3c7c7bd0f1d1d1e3de8746837320540dc4759902a1d623f2c8150fc91ebe40a87fe8e8b20543a24751902a1d42008c7af00211e5e3d787968edf1ebc3b7473d8f5e1cf2399c7af0e651c8640487208e77202439d483d907e20f23f1c83f0fc51e2e41f878a8f3321443cc47f590a21fd2423c85f10b91ff642f87fc8f4f217c3d3481b90d2206a392c8690e491fee43487fa8fe721a43f947df90d21f7a3d2c8690f491e6e434879a906f20dc4234807906e201a0b9c84b02e5201642588048fd7212c3f547db90961f6a3cac84b0f291ce642587388fd321643f4479390b21e4a3b2c8570ec91c4e42b87128fdb215c3f646d590de1b52433c8730da9208643586d4903f21c436a481d90da1b5240dc8670da9148640e85209033206c2904765903214823b1c8210a411d8640f852083731d8c0dc475f8ec206e23aec76503711d4e3af81b88e4b1d740dc41738ea605ca008c72500211c8639080108e371c6c00847178e2e0042389c71300214d060ef84f50a12203442f816510ba19ec356880b10d21e9416d834e88971094225843886970e541a5434f872a0d3a1a8c39506a112f627b84bc894f13e425344a989f212a2224c4fb0891104e1e38412882f0f1c20b4411878e1042245c3c90915141e27a85068a0713d4281450589ea1412994c1eb26514c9e1ce93268b8713f42e1531b847a4c6a985c39b26154c561009314a63b080c98e530d873a4c32919c57b24654b660f492d8a5531c2495452e58b4e4b92970c1f125c14b2e31792caa4fb0f0c93e527b840a49ea953c395254d4a861e292a0a55f13f495752678742499a14bc3a1052d0a761d0829c842307fc108445989fe1162262c4fd098910961e6842488a713fc229445189fe114222bc4ff08ad0c561cf831486330e7c18c431b873e0c6a1b2c39d06c90d7e1ce835e86bb0e741ae4237840208da119c2010465)) (q (ReplayFast.packedGroup 6 0xac43664c4b877e1b6c36c92191681267e13386c482db19ec1ca81e908c6249449086fb09ea4b640b693551016203440885b70b6a211c41e8c4b26ba267c5aa80db25691ef63de9444a4971d5c40685068f7b135c0ef86fb0f7a31540b2867b2682117c63e924b1852036c9e693dd187e0ac41a787ab1026141a9eec33317d54f3662a867b02ca135c0ef86fb09ea0efc36c94250f4a4e141a782b1187d4e161ca87a50e4a0d3c0a282af062d492e0b284551346102420d825919220d4442887af0f551ef626b86fb08c64f720d8c1b127da2de45cc8a3b05462d54a1d8a3b17320a8c5aa8b4103d2116c37d867b02da133c2688b910f7a0c741998ab716c2052c158846d170203742e585218a16203c405879f0f4a148417f834d0dc6084c12c82968f7b19ec5aa8a3b03d22e6422d86fb077e1b6436b86db0f7a4e149e68b810b961b36a0885218f4a1f7c1a7844702c21024265416d8cf60e545a081e90546249449086fb09ea142436693551016203440d85b70b6a1e944238c4b02da0ccc5b082b10cb60d34290924124960d3a0b6c64b16aa249449083bf270a1b6c1a7834d243205b41308b612482196c29053eda7da5112a24c7191031511609e8a22a7db4fb4a1fc13d16514fb60d893ed287b04f4581497584420a5c14a86e912e94fb69f6941985460df4a0c9439827a2b7a366c6cd0bd64d529f6c45b0df6135c9eed34128791ef636d80f508360a6c22c822504461ef290dc449088e157c9f68416a433088414d8975839a0c620d8c97516f22e6451d921b099e13445c881b1077a0edc90c93d586662d0290cc6d716c24f745b6818527aa48629eec341056243b43ccc2c3058204cc95742ef8f320bba9e6c0d701ba0a6c5c0841b08b215ec03587bc836307a437d845b06fa2db40d8850aa70b0abc1588b6104420c52925c16d04c1171e2e680db0cf607a40898111005a171c41c92bf0f4a4b8c145924b04b6013c39a8713056626ee0b4834e8b8f07a406d8111022600b42e6867b072a1bec27a94390bfa17fc3c3878b0b6e1e9c36a924b0aba4f320d8cb41102220f491c880b0fbe1e94407879f0cf607a4492892108b61bec2e383bf063a0ccc55b8b6102960ac41a78303036205a40b6865708da044c0888b81005a4f722e3c811107a48e440587a5257e19ec0f4892512421bec36d83b328722d549c28111256a1cd42e389bb287d171e408883d101a211c2fe86ab0b8e172431c86410ec950fe39a925b102220f440587a50cf60e5437d84f50b6e16d44cf8261056a0d3290dd21b168150ee5b693e786fa50629aec1e90df61424408883d101a211c40587a5124a248427a83950cf64d5493c85b5133e4ad406e93850bc22e0295ac8112472202c3d292b4a43707a422d86fb0a1220344238c4b10161e9490d837d26ba2db41df867b06662d8415892a7069e2e440b084e1255e0b0c879521ba22e0edc216921aa6bb1b6c0f486fb0a12204441e9239101a211c40587a5257e249449084f507660df4a1c8b6d16aa0e5433d935524f216d44cf9385256b044c088802d249703044ddc16d01220d424cfc7350e761d9441985c92496157440d497588b61bec0ef84d727c24d044dd8975133e2a1453b837d0779267e40687570276204491c845b256a02d405b8bcf133e0ef24d1c0f526b9267e408883d24722034423880b0fbe116c1be8c551346267c625943b27bb03742e584470892044c2fe85ff0b46157c02885b72631312e31c867525d125d64ba8a4c986b0f6460dc0bd17831cf43e4497583be135c22d93e1101a1d5c09d86fb102248e440592bf26824ad405a80b701662f0488b842722360a04888910d04b20f1c2d1854912ea31542de93dd105a30a493080db27f210524bac8112472202c3ef93e718964f74236897508b630d460d4c4b88da267c22d8c4b186b03742e58449022601449b583d89783116c26b86970e221bec9a0837d178126fe3e483d89377135c22d813b0df64d04a1f845b03be135c9f09445222e0ef42168a8518d6311c4df89bb1f1202d405b814f186a304aa22d445150a0df453b54458df6116c0ef84d727c220343ab8811247220f440587df257e205c95a80b5016e02cca228c6b188e26fc4dd8c351826036c2e692e3022618642fe85a5288f098c0278c5d8e421e0261ac9bb137e26f463589c108b6077c9f08811107a202c3ef86fb04ca30d42e285db0bc2177c2fe85ff18ba16dc2da80dd089209fc2af858b041a208c29d86110ec930d613289bb137e077c9f08811107a48e440587df102e1bec27a93ab052e035c07a82210226317461a85cb08920e5c2fe85ff288e16dc0a59308a88b077c22d84f5077e0df41998c551346267c57c8c2f02960e5ca23943aa87f135ca1f9445085a445aa23c0dd0b96111c22481130eba17f42d1805102ce058c20b87db0e35511634b8711287e0edc90dd10d22360a0c90d8247049241a478b91190a9221642b094438b16510638c87c0a87f1a5c388845b0df6135c9a0837d287b04f457c543b88da312aa1cc0db0b9a044c30c85ff00de084c2bf8254a86f035421c543581aa4bfaa19cae521f550c6348826d06c550be98f8088a85b071c08f542b8e9e1ed41d7542987da114aa13c4eb0d8150964058506a6e707ac9b9540d84d65032a11c7fd101950861d6941f8336) (ReplayFast.packedGroup 6 0x500493253338a7e157c2f992598b124f0c2de4e158e7653ba6aad259082935361009332995f1e0439d94c8867b34f46b9833d287a543c6b083d90f821c64a1e8d54867b34f46b99511067a33a465e8cd707b21f0438c85890bea33ba19eccaf297634f4a8888590f821c6419e4d4185460a9456a433d9ae634f4a888201073e0e8419e94e126650cf6a6e839f0736385411d833c995f34f46b994dd2a1e35846a68d39195e157c42c87c10e3216242fa8d649a7b35cc1cf83a1260608fc12195291a7a3502a94cd73073e0e84981824329f20b8416b8deeaa4f1a84932548fa91e01e2a92c03f006632ba69ec2cf29f234f2a91c091012654866cf94e91ca5547e01983d9259201e2a8ec03f0aa21c8a3c1c5a70f064b92a8dc0330f921f04399871900f60ca497c55198ef60f62a8bc39d073e29d41588a6aaa2b5374726855f1b8a54442c485f51cd5530ea618828a9db199ca5e4e159c4e38542af94ecaa2753e47015511aa2239942a48ec2aa2314fc2a18e6aa87b08f4a1e550faa1e15142a18d48aa1f39942a88d60aa1b1e7c3a9550b8e32161a6aad4dd1a9a157c69c85890bf610046aa550980a201eaa83c10100f154162998648aa0753146a0550180720f645e094c8a9ff0904a1e54fd8e3252f2a7dc05102ba01eaa7cc39d073e0e84a7bc2c3058214bca7ac01d047153ce1ce839f1ce2532c6fb54f1814609c2a77c091017953b69438dba99af53741cf83a10ab2157c11c806119ad53ae3e38858a9d30e741d094e78b6202bc1385449a892162aa72c5a50ec9538e095861309111f4638f87d0a53b4a741044335873e0e6c19a54e19ac208ec71154df89f6038c0dc54dd873e0e84a6dc57b00d608e2a68c09329a153662af83e2a9af17cc2de54d5813a169c20b54d381260302a68c76d0e7603029d0c0b32741533e93f85baa99b14fc94754cb8c4a0b0aa64c0910181531e2d292eea98b0e7c1cd8338a9871f1c1ec54c18abe52fe02883e8a97b157c97c54bb873e0e6c5724d73873e0e6c19c8ae51ae552e634b94b783120e42a5ac39d073e0b0c1608527002e0842a59c0432963155c108543d873e0e84118c06104614bce2e6943c88eb11d497954af86ee2172a56c3950cf6206aa55c36d02a21974158831f06062174a54c79b0f61529e38381e7054a4dfaa52c03f0e45528e1018201052d18a631686288d5f19ec35754a1a35a0bb480f499f80524cac4cf549f8c8a191c978549d8d8a0a6c13482250a75526e0df8778a933141c9928670a7ff038c9ff54978db21ba430354958ca2053425441ab90261ebc28481ab097d504626886790df6077c9f0837b282102a6054809f086550ee0f480dd2876142aa49c0cd03da0692a48c04f006601eca47d2c907a552360c286930991506637d941881cf03940738028a9170594a44c67b069d521e1c29300a90b0e1436054838cc20c6aa40c6fb09a21422a0ec1e908be5072182c65d02a20c12a3fc4d7033551f60a68651094d51ee3cf87a8a8f31e9c41046b1a6a61ac2a3bc0cd269551d6a3987a3102d4dd60ef816709a64dd42835469865251a2a39c3290296194c182547189a22ae2a37c679273951b60f2815ea8d7194433554698296519e380933d83ca4cf2a32c4ed0345518e0f183770dfa0cac1d5546182f20d8a632cb2d09a22c7a068c4ed01a23194014545fa8be325c54e845f18f9517ea2f846308c231e2a2fca9908ba2a22a2ec5e101ea115a9a0c1512681516e3d387b2a887510c1ec5459810e047aa02c38728094df60f5937ca7471a049d1545789e21b02a2ac4f1286d514e0bc930ca8a3079c9718707257e1ec41d7544f89d62482a26c0dd03b6117c9f0923ba4760442a05c17928151e860a8865d03721e84181475f8ebe0442a25c4f5029a4cbc2855445809e08729c6c5e1271950fe14a81cd063550f615185fc988f0a8c5aa416d82da4e1463584ed25fe311aa1dc4470fc71f8c40852ff81aa0e0c97f4c47950a311c6344c6582ea0682623cc4701aa13b4632867b09da4b64405880d0f4a211c97482db069e05840d04c6589a231940bd81a0a84b0ac495353ed82a24fb2a0cc50728234d4c35653ed89f20e5432e82b106064f763d18866a7ab125424f539d8df64e729e6d32b05354f261e783cd098d4e3607a829aa70b13b41c4935d81aa069a9aac1b502254d0632e830283630e241de416d82da2e540b681b08847108c0c184caa58b1d743f352b5816610e2626c67b0cf23132625c333077e1b6436d921897031d6c0cd492589c2248620d842e836304f4592416d836205b44908b79173228ec23193e716aa0a8c2e34921a88a05b40d8943f124250f23dec04f0f79248623194190b8d1ef62b093188d9b102405984328b8f0df4889452189c24e220b6c1b10df605b45428c6b188e2de423182f789ae4d020b6c6fb0f7a2e6451d8b6d08c619ec0b684cf09a22e442908b5505460bdc9ea8b6105621e6487842f78b9a0a8c06d8b6d02da13445c884cf0cf60e540f484630df613d41df91030db21b5c2e392bf1036186410986cd05ee2d82366d38502c24abc26492c50629171e1518463124a248439f85c7168114860f4846316da4e345c080dd0b961b3418e93d516c20ac462581af0a41312e1a793c90f551b369c68b810b9603745b681e908c60efc36b8c4b16c2))) (q (q (ReplayFast.packedGroup 6 0x203c1728ac5909e19ba45dc8bb1d7613f458981c3039603540d04ab1aaea127a45dc6e50dba1af45628d632ace3aec55781c3039613f427f8ec704f2349c0d08195006a2ac455688bb09323acc7348437087204ac23f85492ae62c1e1f98e86958b559c01d8ac503120e1c5838ec705ae152c7028625058e048c0a1874b0f8a55b2562cac5160f0bb47664ac5807607dc562831d1d762abc65484f309fa13fc3198ec705ae152c70295751d660f2409595691d0e128c73483d90f7e1f243a6814303220634ab78b1b160e2c7c1ef87010ce21c4c42980df037155be16b8e052aea3acc75d95712add55d627e955eaae33aecab882d71c0a3b1c2a5803b03ee2abc27e83cd25963acc095847f2ae63a1cab4c4ff265a362c73483fb2ad155ce1e484fd09fe0f7c1ee8e6907b21efc3b287130b3a022c212557189fe2ab42698b08aadf12b474d556d87b239a2ab5c3bd067155a6a488cecaacf1b9436e86c0a8e32c9c712c63d16492c4ea388b131636135c5904b1389a613545934b118c4a1922562ce251d762b14ab38e2505be390436e81c304f2349c0ca8ab7065a0efc5554ac5aad63892557c6dd038613f45628e2516222c4cab48ebb09a613445578b19162e0cb457e838d077555ae0e181cb0342068c13c9566aad32b14712849d05ca3b329fcc0e327f1559e1708d62aacb557c24f547986320b0a9b1cb050a111dfe3bf81429bbf04ac309931899071ce43964c6f8e0a118c96c8b05a6c617fa578c68128f2509256bc4fd09fe3204641845d18dd0ea638383a8958b2b1437686dd0c0e377c58984ff160a1bb40e986dd03862c5422e87052ace349cab28ced04820a6c56b82a115fa0ef41be838906ce0e2c5788aaf05ee2c62ab3c4ff160a2c4c58a845d1d5213f4588842d01aa3aec2698aaeaacb02cc0e981c300de04640808a1aaac715840279561850e086aaafc3cf2595366e2c48d9b00f155762a194a4aab71a4c0c28362a7a71bf433c93d2aab3168caabc5492a6555569928506aaa708040ff8250aaa311cc22b554fa64a19aaa38cab128e22acaaa6d4410b11552e02d821aaa9315c4a884eed85b60bb477655478a36122a3e8c7d10909551634384c4aa8714bc11b55418a7e4a3c9f98208aa7f040c061553d820254ee04980bc825f0f240979539811e1c4a266c17b099954de2b0804f043554d61a982c6aa5f024c20a552b8abe01441f344158b461052a89c48b0fa220faa88c307046d540e2b09444a9e71dcc38b54bb860e0b12a10c21b05561e543ba4cfbaa3a33ea764ccfb2a3a3b22767cd450cd53b2667d819d05ae37da715c1dd284136c62a8803f0411366e151821a9ae715446b4c03f07b135962d285c09abb1c0c33583af1a8b1eec42a4c4f989e314c2698b6e9a6b54ac97c4d2f8a9200f490b4d298f760eba67dd4bb2a05014e0fc809500a6004267ac3d9259201ea665c7270f91153e2028250833b153ca798ccb19f635241ce839f07420e6c16082c3004614cc31282711ad234d467a8d2f072206746948d5d0d423592697cd691a921a5c694cd650b4a3406a9788330b8133d66b482eb1a89332ea79833d03f20e741cf83a12a4234a416082c3296a008c308853304e2332ca888d2f1b620f0c13c85a51c920b7c7158247049233d46b98ec899970b941ce839f05820b0c29983a1004609c430894b51a5253cc6658d0f04f20bac7174ccb9a0209e46654d0187860cf40fc8d091a02091c12485a5195635cc6914ccb87860cf40fc82eb1c1a366c12382490b4a332c71f8d7387ae15849a44d29aa423b3c7358d291ae60b947134d7387860cf41ce839f058652d42998247049235cc6778ec31bc636b402783d70ac20a1c3df9243043553cea79854d0a8e39aaa79c39d073e54442a494cb1d9d153e15795130aa2153ca795513a94a544aa99c3d9250616f2a98c611058554be3e3927caa4b013ca8f5521873a0e7ca65551580460b02a89c2ed2a230abca7954ff850e0aa26b9c39d074253c269ec76f102921ae2d2886a867b35cca7c833c99d3024c2568416867b34f419e8ce90a8a53fc3918df6a9ff34f419e803f1bed53a62af80510b1201e423083e6a52f4a5c2de528f8abe17cc2c44e2380f24c142c44d3d9c460cf46748545251e3714104876b24fe34f29dfc5fb0b114a3e711833d19d21514104833d19d215149df4e23867a00c401f82cd19a235cca7f8e109a7b0cf467485451cd654849474ce99a7a35cc67494ff1c460cf4166951299d334f46748ec2a9bb024c20a4ce99a7a0cf467480310a9653743b687c707b23992a6ec33d0a9650f6018820899af16942d18da929d23a6219ecd73287a0cf4a949511067a34f46b9952f2a4a5374019854919d2335c13a8cbd196e17d492cc5a524b15376a978d3d1ae65374a8a95310852101aa98cd7329ba394c72695110b46157c6e2853f0bea4962a92d52f067a54946a4552f9ae650f6a1e8d491ae650f469c95111a7a35842fa853f073e0e8403082390ab254b62c4952b90521f1c1e85511867a54446b25529aa5200cc0168d0eaa53334401c8caaaa2335cca1e8e6b006633ba19ec33d1cd60cf46e2833d2a2a5444a90c5a50b465482a8acd3d1cc954466b98d3d0a7e17d42de882f0e325452a87c7370e5601e2a70cae51b7550062af85889c2b385441953c38182) (ReplayFast.packedGroup 6 0x4c2612080612a214b46a6787c2a58b37ec9968d709cff13fc6c2932d1cfd32d627f8cdb265a32d294ec4ff1c324cb46ba523fa53a01ea763c76904113aee12093149d67490c394492989fe24a2754c1fb050e048274dc30705853a1e2a293be9cf313f427f80a5084939a60fd853f29c931de63b8b9a9c83510497c4e059b4a4cb46b64daba6920f52435c3c32ade21aa6b1c28724d1349e016930899db0a1ca104ca989fe15842af89be9927013c438447f88fe4c62643c7c90e7a53ba63bcc9309a6326263ac037102931ce21e80ba986b040461a4b07aa161f0256bc4ff00a2013c4dfce8b265a3632494c5610abe1966699932d1aa117a60f58709075e4ab4994456389fe15842af8d7f265a39e2280c7d707b1119e962844687bf12041ef8712888313fc2b0855f087f35ec9968e5087cf13fc6c7932d1d1d0f8627f85610abe037e6c3932d1d05025e27f932d1b0e0fdc0278ce480ab00e4060873d137d004604b849d01be39a40088d2700720f4c0088ebb1cd2349c01c87c90e7a01540608dab012624a206fc0111a4e025c0ca80de87bb091c9bd40e18c4a54d206fc49d1d7501560088d271cd200e40ca94c880a753245e092d48023025c24e8ebb09323acc0298ea908523a6c25680531d5210a474d8b07012e12647598e69007a127475d83d30f7e1fb4095848b0a3e0f0c3e4805501be0f7c008861b0a22146c0708ca909e6026c763818d8f8649fc3e28807031a136c26c81d90d3e11120c6c1e5247e111206fc09709323acc734803d07a61efc3f6812b0916146c0298ea924c210442148e9a80a739a404b803d093a3aec1e987bf0fda498424c8eb30256014c06f8e9b095a10f4245851b0821037e7348097007a127475d83d300a61f043f487bf0fda1f240708055029a1264759812b078632a4279956d1b5607ec1f380df0a2a0f841ee848b002212c404a875d03ca078423340df87ce39a427e8ec70a9255b46d585a503f61bb422d86dd0c0a025c24c8eb300aa00f424e8ebb07a6014c25087c5100e1efc070814d02560f0c3198ca909e613fc56b87650c3610fc22084db18e607640c680df0eb9110627984fd09fe140440d884d0cd2324422e8c76887f13f427f84410bd10f9e73484fd1d8e1524ab68dab0b4a07ec376845b0dba181404b84991d66015401e849d1d760f4c02984a10f821fa43e288070f7e1fb409583c3195213cc27f843f15ae1d9430d85630a020f9c43385e98bd231d22b1c4f309fa1364646869f0bd2219a21fc4a10a2a158c1ee848b095e219c28085f708c9014e3e487bf01c201540a68097093a3aec24c8eb309fe3a1c9968d8b03f210fc2568ad71d36196402987f9095110fe27f8e87265a362c0fc87c5100e1efc3f692610f92038402a814d1cd2025c01e849d1d761264759812b078632a4279848b0a36186c30b84a90ff21fdc0298e9b0822105c06f843f0136207c3ae850103b2136a029c4ff265a362c0fc80e100aa05347348097007a1264759812b078632a4279956d1b560fec0298ced02b6013c3ae809900212b5e02a8097093a3aec24c8eb31cd20f0c256847f1d3655b46d58ec70b4a15243b240559cd2025c01e849d1d761264759812b078618cc0708ca90dda1b7427984fd09fe358c74d956d014a10a46d58ec7084a3aa430292d50a5a14942998ad70f7e1f2425884af0f961fb424485150c2e187470280551d0e4cb49688d8b003a018c0298ced02ba056c0ac875d10aa1924163866d280a04f45c5405589e60fa41f1805900aa11047208c87190a17dc766c669109e2072720c1e50eba0f9a6b1ce69012e00f424e8ebb09323acc09584ad090e1c7c45d4929aada3a6a1f3c4410a02219a05dc05b0ad20f9a04bce69007a3b342a680e107b21f1441b95812b0611f4309812b1252190c17682e5027a0bac6b1849f012e1a74763409787b21efc3f684890f92133c720867909da02ecab480e1029a1cf465484f3012e2e5205dc4b902e23a6cab6842b1b563b1c38a8d26812f0794283880f10161d3c3fd872502be12fc04b80fb017524a60708ecd2b06184c2a683d90f7e1fb40958489029a11f4ac087c90e7a0f0c654849f0c7a04f4ac28e9b097224a2997c1e50e02141c5c1d3250cdd24a626784f309fe13ac2768b97170624a40f287010a0e037c9975585aada10ac6d594c91a4d560e76684fd2b05560676684fd2b02560e75983cf25960b6c70247538fea1d4aac0cecd0a9a0f643df87ed24ed55fe095848aaafb1f5c96a557b8d4e1702abcc06325a149d693a8416aaef213c3a955738a661252ab8c549242d55be41987c707a955b627e84ff2acf02bc2d88424a8e318941634aaf8e9622ee3e283d2894700d409583c90efe0f52070c8bb099e038434b8497093a559c7348eb31d9a04ac309927d0f7e1fb4245867909463a6c428842b0ff63b1c693880b0d3a063c2839470894722ecab384971d6612747668613025639a493e87bf0fda122c0b380e10cf249845578ca909e655b4754842d1a4e3b1c0c7869d2a5e2c1c222c4a3094211142219310aadb22ec24e8ecd05da358c070956706f6390422d86cd2ad309e46935567892e12747348eb31d9a00f493e812b0efd038645d849d2acd037e06f80e10e25559e45d84eb164e13b455c81df1d9a2c9c45d84cf155e2cb432887010a0e)) (q (ReplayFast.packedGroup 6 0x35f60ee81e703c628326bbc1eb03c62c926b8c38b281135be2ec853a9adb0a8c06d846324764b6269ec0dd08c2172c2244d1d8db61b8c35e4cff8b9631ba674c47b0c1532d60b38b3783be066a2f8c327064a2c9228cc70128d5110640b87bb25510fa638081e5282651f214cc2ed05b634fa0c8c1911cde064414c8d4b07d2110472d44a988023352220c04b0802335428c8dc887d3064414c8d4b012a00ecaa042998afe064424c818d012a397c095844119aa00bc14c8e1302ba53ec397874b02860b7c71882791a26065424e8e628533110466a86ed03a61b740e185b90476011468983e9053209cc6e481190c0e1b1497b43e99c620b5419d83071bf1064625483e90be206442a1804b007a04ac1ec87c90f821d3438c82e10b162cdc6504ca7880210e2254c3e9063a17c40c880950a8606340258441007a04ac1ec87c90f821d34399871929f6162c656849d09520654650c32f02852cde24e8b3685330a6437886ed03a6073c37585b9002609cc1c586c50f0a14bc92a4c9f84e61b1259bccfd032a357a14cc625060e0b14161801d05310fa6aae8191012a150c0c683e919fa342c220823b007a32b41ec87bf0f921f043e587330e3232821f4c5f1012a063459b8d4307d2110466343e98096150c01a83d90f821c642c585890dfe1f2439987bf0fda49843e5812b0c6601bc028952b29d20fa4a8f85cb28d6037424e885309521f946548446966f02540258543006a0f643e087190b16162437f87c90e661efc3f687cb0be204ac0c88633031a13cc6538c9f166e32c4028952b2a120fa4a8f85cb02b2056c250946b01ba213442a875d103612ec30d848a966f070c0e584ff0482100424e8d591abe06840ca8b3708ba2cf2653c0950096150c01a83d90f821c642c585890dfe1f2439e87330f7e1fb493087cb0be204ac0c8818d0386072c27f84410476328424e8ce5034206546548b37167a030c2e5845d28753286025858b0b121bfc31981c303960144a8494e907d2056ca358853093a204c0d0850b137f04f459e45f1832202542a184990c6606340258d1d006a0f643df87c90f821f2c399876f0e3217c42c585890dfe31d46ad844119c60144a8483e928fa51ac3f9c7f3109917c601a80950a860f643e48733031a00d4a7d8ce305c211046ad41918be206442a1803d07b21f243b782091acd24a625684dc8be3064404a8543031a00f41ec87c90e6601142dc844119e653ec71445b98aae17c20c8c18d032216e434fc557008a17c611d82108b7300f42a183d90f821c6402585890a8617d4a528d3a83ef1c049ba4191812a150c025803d07b21f243e087330e32162494785f51ba236f4a7d8401198106366c689bf1b0a02546bd803d0a860f643df818d1b0e12746c78613032235fc1e2804b0b4639a43b28d6d03ee34cc17582731aed064604a83c5009655b46b68e691b1906364df84cf093e02546bd803d0a860f643e1927f0f921d343df87ed24c226fc6c28929194213cc6538d7f095a121c245851b0c36105c208809b1b1a06340a18191088a17c434f85b8994f26fc6c28d7b007a150c1ec87bf24c21fb43e4873d194e1f0c93f84291cf236046c6859d0a4a14cc2f985b90d2e1922653c92919fe06546548ca71afd32a6256954719d1329eab694c91ad926fe27e83cf259635c424c82db1b1d24a627e812b02523614aaf8d708cb300041ec4299860e1bc40e9829887cf018412083072a2214bc1f344a99c42339421fc02f29f50f5e0818dd0812b02542a1843e812b12a427f8659265a10fc1e18095196a0f5c3e0871900964a1c6b74659887e0f0c04a8cb507ae1f0438c804b0cb11d4e11d83070675196625492871b95158e27f86588a3300c42a292870a2f34f441544a989fe26fa21fc4ff087d0f860188814812b0f8404a8d510a8a5294728409587c202521f3c2c305330d4c14c43e189fe4cb41fb8d8107c217ec6b743e189fe4cb46bd8543007a0f643e087190096162204acd7d012a148c11e937a812b55e46be809507c2145c94e84a91aa2110417283e6895355e42548d7c812b55e46be82d71aa2110416d83e6809715642b0855f009632d4abc80948a2f55e49df40958ac2157c0258cb50ab235f42548929047a4dec220852707ce0b9417582db253a02541f044a985ae0b841f093092539110611e94b28273007416240958dda074c6be8e35060e0b14161801d06a61b1411c404b8abe158404a83e7088200cc653855d0a1a145427982db07b21efc3e487ed0e9a1ccc1f095751cfe012c09584890286122c0b38752809715842af809507ce0b6c1f095751cfe1104019850d07b21efc3f685150272122c0ad855f0ac2110404a83e70272012c653815909e6157428a80330a1a0f643df87ed05b60f84aba8e7f091212a43fc875d0fea1f0438c855b097620743328ca90be2163a1f0c4ff2589012e019850d07b21efc28b851900961c4c06c951e812b157c2b084410066329c2ae850d0a2a145c28c84f309fe127424c83d907c239fc3df812b0fda122424584ad0962158cab6940502b6056425487f90eba012c38980951c0950162b0855f093239fc24e83e10a2a04ac22080330a1a0f643df87ed091612c424487c90e661d34653855d09e6050c3a9c07f00f6076c026804b0ea612a2653c4ff194e4cb465053bf9afa) (q (ReplayFast.packedGroup 6 0x124c264566d950e52b4538566ba62608e2b34c42d093d50b60dd942ca53b127424b929caccf071c1b25665840608144d795d91329592e0de964aacc748bc35756618a86547ab16c63d0e0258b2b2eca2d145619ec329965cacb70614b2d565f8296194c0f2863d2b960424afe565dab922072925c4d7249651fab2dc4e1255d596637186db0d7d57260a586532b91595e267849ea87f080c1008205287d59563f287b8aca707741ba83aaaca308040ff824eac9f07a422f850aac070cb4b0156438a5e14cc2f1475b8eb64bf2938c6ef0dc61bb437485d324e2080c102964282ab0c5c18a81550469566637186db2b3159360e6811eac97073408e5643ac860c6a767c33128c618f476756498c7a1462b23c1bb0779591637b9644a5734ae4217564583be58e2a2bc6e30db6515ab21c1c506c95906246841b098958fe27681a6ac7b08041028314ac774c94336563986f6135c31e962dac5a141a42dd4ad0cf60dcc42d86acac6f15ac2cd4d6f8bba35bab1ac22300d958ce18f9606989708141e7862f0a751b1e1998c4b0442212a338c20304025632336c6710d8e19b2b18c0f703a958be31e87010a0658b6407880d109e211c3358efd8d964bf2282cefd0a0958ae6138c2d2b962ffab14c14d26c9589e2768438ac4b01bcb11c3db080d588642788470d5556a619895a88d5718f4355533d829a1bec99e561f8aae47fab0ec17b09d2132ab0dc31d066619ac3298a12ac331c0428556178046007407b56158e0218f435844a782a2129a358c4d727c20dec35853dd80de094a578c39715e140460f281e1149136366c693dd20b137466e8905105b6404277ed2bd166d3bb67768efc8d571aac365866aa63f4c7c06856139f8a199c7e4561180c6114a9eec2db05da404a3a8c14b0dfe51a4a3685fb0ea2214c5624305872e19749ee8304821f48e4087560f89ae0de4ad0560d82960c0a38bc0790e561c5a9b8c70926e21ffab05c7050a1558261108338ac0f0dd4ad855f9abf25002982d305280103260649236ac0b194c194866ea4db04cc0ea415fa4da057a8d9c6a70d4646cab01c3752b4158061439247aa96491c09055ff8e6201e2afec7012bf7057c936866aabf3208cafbd2432a9557d6a52919aa99f533c3b555f38b4a16f43f8c82d106a496c3b787f10411552e2b4954aab9b04ccae64ec78f263b1aaf8c7fd0f653bb61038eed05ae3caaaf7c03b041157b626786c0abd704f450755e98df60bda033d32d00ce0a52af3c4ed086d5796381936494db29b41978323142529b653683211445578e2fa8faaabc35784197832315d5578661f83211651291e5258a472bbf117452455dd96020cbc63555dba44e46ac2fa91a8a6cb078c9b255d9830a0d92aebc06b04695756964807eaba74cb420355d18ac254dc3b885889dfb3bb477e54a98e06078ca5455cf98b6117c633554f83c605ce1d58d450cdd05b631e954f0a15049e0b68c9c813718f437b80dd09f607843358853109a1d443f281b9295a206c0af8447024e026c33c813d027e01c40b9871aab9b0d5416355cb83ca194c0a587010a16203cae4c79f109e57229f6c67b27d9572618182db0cd5571e2fa91f0ab8b1bdc31e866aab87127421c55c180c2017c18d55bf9eda040477a55bd8e02079428555bba0a20b448084fd585b63f52adccccb2a6956de94192d4ab6b1ddc3e992a0ab5f56d42fc95aeab6b415c2fd904eab6700ccab855b183d64f2aad7c5f5209952a6a3994a9075556b6084951eab5700bc77955a983c64f2a3bdd3bf0ef60f52ad3c381058d569692d8120ab470404a8f55a1a6524ab43ff53cb8e124f2c3ff5305a60a01e2acfc1f1077d56762b09442ab370144a8f559989d61af25c1cb830a15565e3e483d4ab2b1ceca9d55938e721dd2061c0c30a152b16329866e8187203c3298ac4817f030c00180beab234d2493e558fa64a142aac6c0e90529562e31e832d23215626019804f2a6e561e7598078ab0b15842c488231052490c3e3800707b1560e01c954daa9a0f62ab4c5612ad156062b0858882730c1c09c9510aadf2134335556980665546a028d9b809e1efc3e487c124861ccc38c8d9aaa8f149c29183072a22007416454438a86510a3c1c3c70f05267ea51899ea93b4bc4a4e47a189f21e82a25c1e52895503e102940ea6ff079c9bf444d8b52113291ac537246954fe016953ea9af14fca6b52878a7e4a1aa37c4d128dd50ee22f943aa8ff077ca3f53b183ce4ec217bc37105ed36160998d8491c3077c4704d6d83d235b265ac4d31969550601b8208aa6b150c1e854fb80720f62947c53f251d49962a49264a9bf0e64a6f5451854a51429d9c1e9276553a638783be9cf3055473c54e58baa5542a45c3732915502e1c2940aa7c707749f153e183be4f829c8c4e927210f561e183d4824307ec09047ff8e121ffa23ac0eb08e9362e0c68d8aa82706ec0e3811ca133157c2b09098a80b150c42c53bf8122169413053698a9a0f62984c41f01de114a97bc56b0ada1bca0d8c1ef03610c0e3298302889314243f18448a59705ec26452c585c20b9477e529d8dd21b8c31885d29cff16a42124e79844e0c62702c5610435374616b82ed22f9363616b82ed2305361e12593689b0b072c0e48d818c520b1a6bfc4ff01d60752470c4d30a0d237e46f88e10a75) (ReplayFast.packedGroup 6 0xa84b6153d783ca1c04b0c88170f765b7cb8396dca61f0d9c3604b1f824e02ccb5e86e32d42288cb6c8adf261e1754b848b0d163e5c2c5964b1f8db606c455b86e30df60dec17b93e115f2202c406837d0fbe1d5c1dc83bd27fe32d419981bb08124f5c58f56a181aa5a82b85c38b0c1210b43a156a18c7e5a82b84c45b0c115a86b5080d5024e4d34b69d6bd2dc9553e1c584eb0e8518fe9a681278b3218fc36d954f03625af40938c8badb65b5a093c63f0db6049caa783bf03ae0ee41c5837d06ce06c405997090eb60cbc645475b8e0257b455a8af71656059426b867b0eb651faaf6c2a308c62a9456982f715c1322e380857f2da657b46459639171157b615184632c1604f440795ed16ad5c2631f86db2a9e06c4b77d6bd2dd35b64b50d6ef2d4118fe2cc86db024e553c1df81d707720e2c1be8367036202ccb5e85972dca18fcb4f832f2dad5a7e380832f141a2894b4f8a148c7f1b6c0d8863f2beb5ba4b6b463f8db606c41dc838b077e075cb7287010c7e294e51c9639153d18fe36d81b107720e2c1df81d72dca09e40de857f0dd2294c18b8b112e1217e481191b90c7e57d2b84c7011706142cb84880f2bda28f2b84d6451521294e36d81b107725b9413c8a52aa9f5af42cc8c6b2a9e5bf61978d4097071c043288b82aa9f5af42cc8c6b2a9e1664b7e8d40aa9f5af4542954eae0f594cb81c2a11451553eb5e8599151e5af42cc8d4118d6553c52a97031505553e2cc96f70afe553c52cc65114b157b6427863d0cd9553e0f286e30db619bcaa78ecf10a60d9cb7388132bda141a542d707150a0cbc50b570786560cb4511570585aa456a5f9cbf318655c0e06a96e28d33206c34c8668adf72ddcb7cc2a316915bc663682a318295b36329832702e5299653296f114d52fce1518bf2824f16640934af38cf219ec579566d8df61122992c38b0e852d361bb83751479049e06a81268ad75be438084f514b21944337954f2cda2132093d6fb06660fe42cb83ff0492090c126831d0ad65af409393250afe5b341c58b4d2dae030c2318ab52c8a2caa5a6cb4d2db75b6c1519701827a2e4a5a6d6d3169a0a8c09e8b88969b04f45a656cd87f20ffc2b596ccadb704f45a85325ad7a15ac126824304920ffc2cb83f92df60ccc093831d14a70fe41ff857f0b8a4c941be838b2dd61c04b6d884d0f4a294c1cc9701141a591451257018e025bfe27a813d2cba28f2992c56b0afe1b6c13e83bd014616ac0eb81bb037e178cb4e845303524c74312849f099e5bac38093250a0d049eb7296cd07460d9c1c583b1024d5b3636d827d077a080c05185ab29e206ec0de81bf0bc65a74b658453079a4c7415f96ccadf75af4635831d0afe3504b7d857f2dab5b54b6856fd8afe5bee54796f9ada63182b6aca590ca25b8cb6a56f78e061bfc54156f5915e0a8444d56f3853e2feab78c2a114a14c9699296daa52b194cae281650cf60ac494a884ca7db2d145a38b5727da2d32093d6d9024e5bbe151813d16a95b5651c96d51505294e5148a5314a2298cb76c2b129155bae50f96e9827a28da955c6e30db64aaab73ca6305422a7ab72d21d2db15b560ee96d4adc70a84b6ec13d145d5b4609e8a28a43b04f451d4a7d98c2296653e8a58951f48745474c61ada20a8c14f8c60ada71c040f2926f0ca204245c1521da43a0a94b6e56d198160a9460e4a8fada62a5a53eca7d05422a3a987cb03053e2b7a90ecc67053e308a635d6d1243a31ac14f8c28a43b487498756d1ada22a72061c701018607a4285880f109e2b14b70caeb05462b42061c701141a284c0ef80c2adb32ca456f82a314453506b6c8d41142e0a8450856df9506594c51c56dd8546303ab6dc66f158a299e3288a66adb32c04510829f15b95b5e56d8b230546287ab6ac37502e55b4e52e82a115015b4690e8a84ad9f09f41de80a303765a72b66c0d300515b2e1f6806cad8b0a04b3f86e32d265b14b3d56c9877e5b1e0de8318ad8b0afc01456c3827a28e2b60c6230f095afe23d8432ad7b021cb54526d8dde1bb4098926cad771c1c1d556b9848e08f418c568f81565a4a9a1d6a318ce3044b478c4518da318427a850b073219ec3289342ad6f0794afe56b58e060eaab59d60f16555ac62b983f0ad5f47442fa91cead5b0b6c80a56ab8dc61b6ca1356a988f259f27accf590bf617d47ad4f599eb217e47b056a78c4a0b12b52c0eb08a559d6b3a8c4506de2ddab51c7010e06319ab50cb29027a2e620b9c70302e55a7e0b2924aad3b1b8c13b83612d255a6e2a49524ad0f5a1caee56998abe4a1ab43c32d2d0d553e381954eab371524acd5697865e591261cc6510ca630e2b4ac1eb03be079455556938b5609c2b48c1ed01960462b47cc6703ca2c02b43c32b2d0e2ca2b46c01f0036004c113923700d95a2e16a9160ad13464416d9156ad0f2c0c1508adea46b39e491a5685a43e270419788d8ad07270431e89c496df0da41ba837716dd59360de964cad032bfc0ec8b74acff080c0ff827eacfb033c08d567b85020d841384c378ca630dab3cc5492a3d562e1bb958aa83f07741ba941f2ca559de1ba836916d959d61ba836916d559c6b3882a12ce70dd41bb8b56ace30dd41bb8b9aacd71bbc37186ed0db659aab37c365072102863128784813f028404f81d486ab04cc1aa82c08927))))) (q (q (q (ReplayFast.packedGroup 6 0x322e94a96952d011ea638187a9075d17c62f88c8b06622ba29c4c91d09a627b29a9c707075d30de3288c36a6871c1c2fe52b18e0a4d9a94fc1eb0e124fba064c41b08a5031606280c897172d849a08b8aa52b5a540f181dd15653b5e06784329dab09940bc838306c535169f0929f27b1322e2f88c3c98c30dec33c86ac98b721543dd965298a73cec0808fae82db1c040b64c478e02563c28c45ab963e59c41bd96fa814f1bbc37685ab04e25a3c05381d48f5b0e5432983230562219c3d187ad17e70c0c0d7834e963f2c7c15296f094ff1eac0838759166d296631e87a928c520769a992fc81874f3c06147a99a8a19b23adcd452b8915ae7d381011e6509ee10181ff04f506ce1bd8a8681370cbc328814d0135043e02d821c8187030c17b810e82bf05340af946a821f5af436d80c3036235040d981e118d62a3c2b58b1f2d0e043c2ec962d09a22c7c37185c50eb6318c9c8934308be316a3add5fd18c117661bb96a0821f5af436d80c3036235040d98a8f18d6043c2b58b1f2d0e597c53283830bb115ae38081e10db606c415284632de25864407884f065e18f4a358c608367030c0d982f7871e515a0d9c10f01865af436d81b118d62a1454786db0362049c6a086e30b8a079417b81b306ce0e0cb1684cf09a21d6c9658a7d0ad611f42fd83e88eb71ea453f42f7adee2a0c52c8ece83671b6c0d88d4103ca0bdc53281270c7a1d6c0d983710cf6506426781a68f530a8452d475b8db606c42ecc89105061b8c0bc836105760ae4a3085ab040609ac374820b041a00a491b853b2d7215ccb4684ed24490bde36d81b1151e194c1cb81272dee1b8c2e284f52b965724767881d150619e422e8a7f272229ea061d6bd0dc61b6c37480c30bb20ccc1dc83bf06ce0df41c581d7037606f418b92850f522fccb6c96d70e021d6caf68107156a2bdc17b8b2a97e704f45f98c4705462e6c5b58b930c7a19eca0c84cf09a213245c74c4796a22d5c197962d099e13442648b4e97e7311c5cc47a98f525b645068a15144a5b5c31e867b09ae50623d4c13d147628f451b832f2c5a133c26884c914691766b5e8d410bb21ea4b6e97068f53350415297068f3b1bdc95845d9ad7a3504b61813d2e0628ba0d9d22314e1030eb5e85c501860d9c2ec837d07162fccb7481b32dc20e5c32983230f3a2ad457b8b2b056219ec37b87a88f3b0c8c1519294836706cc3ce813d16bd1e76151813d168906ce2e283970652194c629813d17362dac37b82b10cf658343ce879f0f4e20740d9834e98a70ca42e286ff054604f49f64bf38b8a29b4b728bf31442284c5068a15144a1bfc1cb8653056219ec3d4d48b0f521e9c3cf8821036e0c0a5f9d6d52d861714b728a6d2dd61bfc1cb96fe8bb3030c1b396bd18d635045328bf303c21764b834bf3ad7a35045328c6b0652597454748ebacc64f622ecc653065205cc2bf814b06525794a54806f0426314a061c6db01860c741dc8ae481872fccb5e8c8b29322fcc9c4820d041607fc08796bd0db657d46a083b9077a091c11d81bb037a06fc06181070212118c22f8edd1daa23ac56e8ab516160dbc14385d91ade5b2c57b8ed704d65b12061cd4103d2030aafacbf329321b8cafa96590dc658aaafad49917e65af453295cb2cbe118cb558b1ea9335bbc5f9d6bd2bea5b4cb5e8a6d0dc65974b0d94992d8629b42e2845d2d562fcab0dd6bd14da5b4cb2e96f3141a1b6c1de81d707725af4380850b2c8a203c512884f255618ccb0d565d8e02350453296d12b921ed4b7196dea713043c1414bf3ada20e649c44a6597e629925bdc36f06e22dea629c33904a918fe1bd8c52821f18fc08756398bf617e490a55fd8c7a1bdc0f3832d295e4f5e6a2946a9dfb3bf4ae2410f81aa043a529c1e303b228ba087d6bd021e294cb6b5295954a2b84569929515a1294e529810f2db52c7eb78829f1855294eb5e810f2be91d0e8ab82d7203106d60f5850a821f18fc0874127adce2a1a087cb1f024e02ccb5e86db27ae06c43a183b9077e0d9c13c837d0716075c12b806f14a61d6c197810f08c604f45cd8b890c7a19440a695fc821f1c042859467102206d40874a53ad3e294c20095da94a71c0452947438db64f5c0d88b1f063a0ccc3a181e92cba5c242318ab50e021b8cb1c954f16555c269eb8743063a0cccb2e8b1f2d7a1b6c0f481b101871c04061850b101e213cb858ab515d658e4329970916555c2e0f487010a16203c42786db03620a8c2fa8aa515a258543298ae12e1319ac31992aaacbb1b6c0d88b1f0dc658acb2cc463027a2d7cb2f954f173558ae0f487012b9658ac1518b5f2c72553c620562bab9607a43808b452c72553cb154743a7ae0c7436d81b1163e5af43718743293328340ef87012c72553c512474386660c7436d81b12da20e64b8496c303ca1b6c0d887010dc617142fd845d27120e2cb2c87430c66133ca4c538983ca1c0427a813d146228ac51e86532b925974407881d0a0e19e4267938914695c26199831d0db606c4b79d5cb2dab04f451553d7ad7a35049eb80d52de55a861b88c44a7af0354b6a96bd1a822c7c0938a852da25a84541922727ad5b5606a96bd1a825b54b79d6f32e0f04f4b7d56f3854a5b7614f813d16a52fce5f982a52de55b56b5e8b1f063a3504b6893d72d422a0c2fd96d4ad43) (ReplayFast.packedGroup 6 0x17d49218e652a96369a5adc2d31a1e0e841ce94e71ca639ac6ec8e2f04e62d6a6eccdd905aa37da10ac3a1073a539c7298e6b05a6343ca9185a31b8a0854151829f020233447008d4904e638bc71e88330e76398e01a8193018138f673582d31a1e0e841ce94e71ca6168c7008d4904e638bc6e281c103920e6ca6685bf1cca1a5c125819f2d0d38062a592972bad08561698d0f07420e74a738e531cd608545adcd492bae00dcaca876c842b09cc7178dd91bee38041398e2f07420e74a738e531cd60b4c68795230b460f1c6e2833d03f207040e4839f0736067c01a8129032654ec39a873d0e2620d410a85bd05422d6a700ce6b0a8e14fc7388e652a4237dc6c383a1073a539c72982d31a1e548c1e3833d03f23344a94804f2a761cd4094871285a709d46a4827705a638ba6ecd52105d639c2169c0b3033a0b4c6fb4da787fa39326afc33d050e367a690c1e303ce287a306c7b5109e1fd43a7833103d64ab43809495029a5bac28c946d0a82014492f40df832a065c7c44097812e037c0088dd90bf61bb436e845b0c1a5c646af86e50386072c690827504f238f41b183bd034659d2690c09719cb116c21c40df9d7e398c04b854901be34846ec85f919ca1f0c93f97191abe09d49458da699cb398c2a497191abe21646c38ce481bf025c22d92b4812f3a9473180df0022150c01e83d90f8649fc3e4873d0f7e588474b8e011a423a0c6d3809d012d3a0eb8c82751abd380673180df0022150c01e83d90f7e1f2439e87c324fe58849fa40979cc6037c01e8e010022012c2a183c303f6169c3898765012e3abc7418ec100b60642b10d25b1cc6037c01e80110a8655b42148da71a423afc9df94ef25160a8c6ec4e2183f6024438940df9d7e588473197191abe361c67280330aaa152442c87c90e66037c1088045086d037e06f97191abe092403d815d1c415c6e1908a64ac43398cb8c8d5f1b0e3394019956d0852369c6908ebf01221524b109716a63307e498c530582024c12b8cd51d1cc55c5e60d8858ac4304046ec40df89fe013c02880de9c0304ac0948e009d5f18543098e019c0255d4757485d8dfa0cb442e87b52c421ecab8acacb027a2cfa5f9c67b05620c8c5f98653109a57125f9c79b0f4a2fcab86c4d703be5062956d6e7255a5ba2b5ac1bd077d177e1d085df0de5248649087ce8307060cb8653d187124fea5c0cb810d594b2e0f883b699031ab49e896b492434b2c27a84f909ee320422d8920a59713e427a84f709c23202311c6210c464b2ab89c1850d260d82b02c3cd2c095c360bf802888431084273842eac0b107429d53b5830a4ed2271c4e32a891a3eb02860f2c191a2e345868f0a75047e122811e98e31c2c305441389f613dc209450180721404b86441989f613dc04e85a70831200e20888032e211f3e27d84f909ea31c2209c7cf0f961f6c3df841300060f62b86c4fb09ee5c32b88c4f709ea5c42b87c4f709f2184cb8792d4ae231a8426c570fa6b21212208c4fb09ee168c20854d989f613e4a6c570d8126104ab85d3592e1313dc27c812b090d200e9308802ae0f01441f247eb8fd61daa0b4d25b0132098c0b48712ada313c4b6856ff8e1a0ee220bc5a3082d546e2b0804f0f7e546c9219444adf7135c1bc93b2ade71c14284569581c65a52b78d37b0a464e7a9b8c1eb26e15bbe17682db201d18ae31482c28c4f18ac31386f2ac8331d43b5879505513b1e76382a8aa2711aca15c7eb0f854f5e310861f0de54d6e0f3870327ae0eba337c68b2c81186e18f82b10ffe516c1a645ed81c64d6a2f4c70903d60ebc3da884f0ca219bc3dc88130a160534a1583310ca21c240f584f5072611742fd85ed0bd20ebc3da87b10fea206ca4a947d0c3612bc09580512a2550ae198870903d6519ca3685fb2855497e3da87b90fea204ca4a964f2802497c41f56eb8ca219bab74c2a526a55b9e38296e583d2118c2854fe786624aa203fc2db1fcd01f603f800100f9137693e880509b92eaeb728bab14960a7c5e645778aee1bcab72d6e5054a0a8451f56e597460a8c52256e3a94600a4995806105355b865e78a4d054a2faab6fc20105395b760f38842adb70f3421b56d983ce0eb2b4ac5cf27fe5a5414556d783ce1ea2b6ac5cd10355b4e23094a6ada30e3c36156cb87124b5ab62c5910b2a4aeab61c4eb0d855aae0598280ad47460488956a18dc61b5c305569f867e0c52b4ac7e50f1906460c88010a60b01442fa853f26094d8e38281df26c55a3e5978b3f05422cd2b43cb3517a20dcc5dc4c8d991a326426a8b92ad032fa426a8b3cabdb1544af64a5383c2294ab38c6ff2d455836194960ca76f173c9db55d78a965502a29c57b2bad0e1e1c39452888b13ec2224177808605da233c4fb08cd0f7e1e283dea89f11b4a275663807a5562b2fc7010a0d597694183d0990f321c1ec494f80c2253ab2cc3d92c571364402c8050f852eee0b38165177515d60748118846715d411953438aaa58da421d38310864d0ab0dcf67032a401298cc05b2631412682481211fe557d602780511fb557b62a4854320ad57562a2854b0aa247ea4a7c575046924f62f98f208a0b077c2824931929e24c4150893cab1f168c857549990b200ccaea4f7780a2013c7bb546180a2013c84d53ef8a9a547a9f6c051009e41b294ac549259d)) (q (ReplayFast.packedGroup 6 0xd34594817501a2047c0bb81af14460a945818acd25be4f9c3638dc507162adc57c8aed05860ef41b782b122d606fc2fa829b048645a20d7c11f02ea034447888ed01d20a6c0d7940916062b3411093ad293a2bb457c820d05060ce457282c3019659dc17fc2b122ad06be0ba8d7101a203a414d8175069a2ca4566822115da0d9c362825916061c1c9d6838f15f22b9455b82b12ca60594a2d834a82ef0d34594817501a205da08fc34d165205d4068811f02ef1c3458182a5035e288a08fc1750d060d3459480d10742047c51182a516060e2c1de82ff0d7d047e1d080d102ea1a0c1a680e905361b1412c8479023e1afc56685fd0de60c040bb8b028bfb070ca2c411f8426149c9eb85fd0386047c991430186ce034407486c504b20a6c0ba92df2b3e0e0455b8af902ca0c022fec19127ad0c0618e82130c960c3c57682b1069651ec180434d959a03440ba870b1ce10bfe0e193d682eb05d458182ff14460a94186cb29279e2b3217fc175160603440d7c0e905361b1412c8acd02ef4eb430d8af882eb06bc51182ff02e9055e098815682eb2cb459280d101d21b1412c829b03e20e849d68af906e205d455b84d727c24f640b2845b0f5604743ac80b3166d05d60f888f107125b2c0659691076e1b74120833b061a07540ba817705050bfe0d78a2305fe51dc55b42ff90161e9406881af144603a43628259165a4f649f38af8835f2cb459286fb27ce2be433d82ff101620343d28847035e2adc26b837329160b6c35641afa7ce2be433d80d107124bec18e8371159a1b1c57682b1035d0bfe17f8acd0d8e2bb217fcb2d164a4f9c57c834d06e20ac417f8ab71cd607bc59492d918ca05eca32434d86ce0e2455b82b105ff135c9f0816514fe522a0d7c80f10161e7c3d2834f069a06bc12c82ff04260a5a068c0d11649131e1528461108503462eb8b290bc22c3437185c50e0a117406884c7165a23bc35784cf09ae319455b817b272e524c2048a2301ba111c3f387df0e8e20e4a0e85fd01661a9c0d28e9703de2c0a477c4c7165a03442eb8b290bc22c3422e86db06ce3a5c581837d03622be4af48ab68d5f175c59485e1161a117438286db0d5e1424408881724721eec68e88ef160534762638b2d01a2175c59486e327064f8c1b68ab71daa2be2477c4c7165a03442eb8b290bc22c3422e86db03624b5c55b8a231aee5aaca0e46af83be07ac55b93311605131e2638ab728ae131c55b80d106ce0e3474b8b02898f077c06885d716521784586845d0e0a347428488170f76131c58183752705131e47888ed293e4aaa068c0d1165a34746ec40d18bae2ca42f08b0d08ba034455b84c714460a9458193e70d5d131e2638acc8d5f57a457c44c78bae2ca42f08b0d08ba034455b8d772b1a4f8440b87bb101a211c3ab880b03be1c1427d85c5050a23bc1108aed0cb62be49f384c71605196e3d284d70cf605949ec8373295a1abc93c947f0cae196c9344d7784b209946a28af881a3175c59485e1161a117438286e30db606c476a8b0315f235dc068836d0cf6142456693711016203440b831d0f4a211c3dd92e9098e0b444ba8259069937665928dd905ee2ada6ecc5e1161a175c594845d0e0a077c284880b102e1e943dd8e8314460a945818acd27ce1b1c1c58af915da0ac41b78dd89d07175c59486e91ae22c0c1ba96bb15ca2b3418e822112ea0c5412c8265055e2be4211c165069503462eb8b29054a288c0748acd164a1b8c741958d0446034468e8b2c81a3133c47888ed0d2e135c6328ab7084605ec06a81ed01a13a5e59285e1161a175c594845d1aee4df43dc88132c153a0e12c8b250bc22c342eb8b2908ba1bb41d088f111da0a94511826504ce347457c8b2d18ca351455b817b01aa5a440f6931e9a3b133c47888ed293e347230dcb250426088430d8aec9ce31664303461b85620da46bb87092456186c1d586cb0f6a1e7c1804e6b83de4f42263c3a315ca52ba247c17f091e131a732d0a921d60d0c87d4e5380a215a403c8eb3288939361cb814b0eb938f631d85b70d5138be06e96d29c231424a1184be9bef1c3c1dc4dd982ca4b649bb880b01661e941408259069537161c596fe9b4f0b6c8054d9f809e59826afc37117e52c1615185cd0e0a5b9c2318b049a931ba44a783189a1f081cb7782d722ed33462a8854523312fc62a485430a9a48525adc52d0a4a166a169c2032dbd097ea79821a842b0cf41ce839f0742371410a8d9f1abe0b4c687819d1bee369c12f82791c5e0d0c5f88ba105e60924708425f9b8a0cf46d38b5b19a2013c169819d1bee39ac10a8d9f0b4a357c6a4854b006208243b3925b2486097c15882169b4f0b4c0ce8df71b8a08546af8e6b073a1bbc36f839f0742399430385f5180a0ac45fd4b5b9b8a08546af839d07422d6c6ec824d1b4e2e826eccd4905a606746fb82cd1c21369e10a82d3033a37dc6e28d5f073e0e841588b9e96b70b4c0ce8df71a1e371410a8d5f1b3e0e741d08279049638bc1a18ba085a708546cf8e6b1b8a357c9df877d0ee60cf4aa58e4d042a367c7358dc51abe4efc92d882d0b4a533473283fd042a367c7358dc51abe4efc3c0873b2a4602cc66895292501085610a8d4904e6376471742159b8a0b4c6878b5b0202334410a83a1073a539c7298e6b0b460cf4aeb8e010ece) (q (ReplayFast.packedGroup 6 0x22641588af122f2110c8bd4885915a1c049fd81bf110a499c109947511c11e7644a88b508fe22b445c8bf327fa4fec44481d7037e22143ce9267101e084c3cf947297e722e445a93e7130f0d9c44a8bf3113111fe45884591142223436388ad116a1bfc27d8895072e172c329847f1036202c22e95bd110911fe29b8027079a0f3c33984c511521a0433c889911720b1423f49418d8e2232250c43509424b7c4a0494b929627ec3828a0292971bfc38089f692830f3c29b85290c92127a3aac0d505050e360f7838d26150a76912829c894310d4b6d947f09421d549f38940928727dc5018c4713c5250649a8943129625444a0836f26b11d5676a8277261912869f380b32c8e128409e88d48943551436381db2bd20dbc25084d3196a1d543ab87a5101a509428487011321128625089ad1b8a261c471831d2b9627bab23c13d11cd55161e6845b085d274622f846313a151fe22c890f11fa246c22f86c7120a4f2648d9395924e22fc987c3292b954c361e683cf279213140e386e30d893b561e683cf279213140dd8b378dae0ef2475c37311d526b61e683cf2a891286496813d11f111fe38683812c8e4c3221ac89d086a1b6c37185d708fe128448589b5079e0f3426289b102ce076c4dc84591356118438284d30a1220343ab96db016626b459b930f138926b64dc870509a6076c22c89ab08c2059c284880d0eae0deca3f44a1879e0f3421a86e308fe13144d885d71372227422c89ab08c2171406e8ed505ee265c4e283950d0205c437c89b503d213eca4084d12cda202c3fd881b094212f223fc47f09da242a23fc47f11b313ac4e248798e261ca403d447f8312227426784350bae26e423f89b525b220343ab81e9079a1a5c46c88790865236621688d88fc34e543f088508deb19444d64435886a0f3437a93e588ee10ba37ac4ed099e11644d5889d086a26d422f81e912165abc94d941b0dea27149f28508ad5f11dc21ac9b9113a11644d58461136a07a4240890b086a4d9c4e293e127cb20343ab88d989ae0f341e788d908654d9e1e68ce789d610ba21ac89d08fe26d4240890b13720f3443c8435089313ac21b4435879a0f3c059842d086a55144d844358e0a07a422c89ab0b96118406e84fb02ce134c65793770892204c1b393e5132e0e54340881f086a128625089ac90f326d448581e9137211644d58461079a0f3c4e284d727c220343ab887911b302cc0cd8997276a26c41bd8cb490f311644d589b908c203744da890b138a4f8440587df272a20343ab87fb0b96135c0f4966d0e0a0f3421b837b09c226c40b3867928de32d425e85f5020210041ff8ce7088a26b2240c0d5079a579a23fc9b908b226ac44e96af138226d438281e90b9611841e688d92b7a01c4039880b10224d9ca1d87df247220f42d18d3d283a17fc05980930abe14fc21b88d9138226d443c83c1135a0fa427089b1090211fab57c89d137211644d5846101ba26d4b55c1e902265a4691c88112dcd138e1e683cf09c511662f08458ad0f265c33c93b5136111661e583cd01ea1162b3bc0d5086d58c62ea845082f705ec9e4446f88de11429ded41d277a4fe2b10d471250a04cc2e153598e022384407880b109e1e9495382cf05b651aa3f9c651066251f43f9866a89174d6424556198bf2351281ed03d05c24672af9c2a5179557b681682ed23c15756aea82e90c35575616a82eb202d50ae275849e88d350ac23455c797520a7c5e55595aa762f929cec4d703be4e72ac2c0ad08492be6b778af8869b0d345f654d7a9ae2532a9dca4905462ea2a94d60f144d548e49c888b053e24ba04fc09f2c61543615c833aaa0b2aec1518a0e9d073a0c1de54f3a332547481054d792720a944455477ab422922475c6fb09ae23aaa36c5252a092f565ea845f17c951963449324a8b728e414f8b52a8b306fc36d86c4a49b4a2c9268120a8af099c063827ea72f139c2e14c3398660c849cb5423941e2b041528acaa8135754af6903b0a7e40e297dc38925f54f46ad795d5294a4f069e085fb2b8d4f068f785f923f54eb623195e8a72f0c7c5805381992e30ec64c8d5f18a14c7e1908bfc98930dec6245305a3025aba95acbad05462932619caeb065630ca93cc5430ac254b292fc2870b4a38140058260a4573aa486b51578b4a535a86cc2472965424e84991fb0696436260dc3d50072306a760d71b1a813afe1f8852d08493abeb2e85be9d4b041c0c980be978300e41ec8bc10072041ca774e9785aa404a53fc53314fd3a0e0df829a9ce3150cac24e41807237662a185612a9935de14180a304f902f601c8091017a1cd439e925b0f92098428783d89617117c58540cd819a4e0268ec4ed012d32be0ef84d30a1131960f4961896cb0e5c329881e961b0b5c87c4b039c82501257ccd0f20792ade65794c694ff09a4439448380a20f243e58713090653023e8c7d129811df63be8793055508662fa85610a7e0c04143877d0ee61c643c982190b0e0c9ca7f48ef805a4c12476c285277d1abe11b930300ca1b1230dc2d705ce45b22fec14b2a1a58320cdc16506e6066a21ac1df09a65bcca1184bc869b293c1528bd08697152c14385f92be50c0614393be835f2dbc5bd8b6482ef09d4764417587160ef208fc7b90fca11842e580dd2782037423087b90e8a0444059843481a3) (ReplayFast.packedGroup 6 0x4f42408697079e26e2257c3e901d2116c0bd4161834605840bc872501fa4c8444c417b85e21c0c197813d03c60e4c0a6865109f212041e685030bd2088425d87f328d657ec6238853109a215409f891b11aa1fdc40d87bb02f613bca4a96e913d6394c25b84af213912ee1e786330976246c277849e8bd30cbc09e81e3115a18cc4e284ef1206246c15085e8915b1c0ca358c4710aa2594694450383c60cbc4fb894309770bacad443e989024b7c1f444b1901e133cb2f43e9890235c425d813d1112246c09e84b107d2116c231845f136a247a258c3a3003204f448180db0732053419784f9079e140c24f89ad0c66245c28c8853102606e4258965e8a0704f434b88cc897707640f08888890312044ff85370a5219242408a0b0a06271426788f913ce13e445683a3003225f41cc89930e020794283880f10161fd445c947d027a24b40bd838903de27cc9fd84bb2daa281a456c65113cd140e2408a0b11f214dc2948649079e03a424f81e3065e133c4ff95a12cbe203c42782eb132113361bf88ac89032324266848111e2239c4e095c510a6204c42686f707320f2c1e684f52c8a22fc0bd88e30cf2134440d85030b8a173c22d88dc8903133429b85290c920f3c09e8481139a07944cb86f7079e244c24f95c5099e55524e6c13d123614dc294864909da27161e7849e89031204493496f81aa579a266c31d2d0a133447892fb027a249a266c31d0c7a0cbc47392fb117e0decb86867b0cf21332464c96f243e0064464832f12f125be4b788f112f2271400c496f8a6e14a432486f70c7a25bc1bb89cd0ca251ac76788550f761ffc47349cd8a6e14a429a853111be0ddc31e86f7079a3b3c09e81e30d96244c64084cf2ced25be1e78019119225bcb4b899712052716a3187b9102604f4493817b13f627bc2689328938314dc29485350a62194446f49b9919a127a4dac435121d26c6270849e82f713940bd44cd879a0f3c26649aba45205344f2416b82d64d5a4cbc4ed093d22e61cc872501b6038c45c4993829a279a4c8c51913cd244e3288912930f05847084967a5be03a245cc8b90042276a0bac70d02e9131e2e584c691bb114446e496592de0a844fb4955aa3a3fda4a0cff72a3a43f2485c28304fe0df413848d98e0e0a842ff48d58b9617344e6845912dd231615282a31189233627684eb1259231600c89668c37186c3df48b1a486043a3ebc43d29f61f5ca9748ad82f20d72454c5430bea4932450d27b098900262a485a30b7a20b441992610f8e00241ec489d8062152c94b8208912b1bec92548618202024c2a497168deb08fc11b461ba4b64b92250c54910b111c694983d888df15242de928310b1054625694d4821f15a408740e988de054407489c480430f2c1e6802088df26d40a889c5094226b44d884710166006423789b912ca22746b684d301aa242a250c471016611bc4dc889d003225942678d6d136911c6b6d815111b111be0a889c507030f3427593e482a3054448584ed02a20e04485443587960f34b18438181aa5b6a0a8c9b502a2270437b86f5003225941cc83cd079e13d40ef84d70a0e202c409881f295a5a1a0a8c01912ca0f2c1e685c50b9a173c4dc846f1355008623896a4803300641c08459135610d44da802108ba4d844dc4021803200840a8838112160f3c1e68435276a26c44e289b52d06504221ac019004205441c08997138a242c1e689b52bd2116c76b4381819e4d2a0a8c01901d30f342758479085d033611082c4804300640f680e90199006621a838100420064276815087830bb430d41518782054448f8459121e11849e4415187821164735890f1236117c9ca4019804210d41c0801902a10c3e187823682a3233436388c4803300640a886c725be23f20a8d2df120900669f38459099e0f0425086c7126a4f9c22c84cf0782128436389510a6e14a401393e7058e116426783c10942192400c86c70422054419784cf06e219ec37b863d25fa2184427889528d6244a44ac389111b186c81744a1920a264c4bf81ef071239ac1b883b71316274418e962f1321008621a8381094200820a8c9930d8e2552010c13d0782116401080dd11b900869f383c1099e054446686c7004223540b288f906e619ec0ed8537004e14a400c82c7042223c432486f70c7a3bb45c08101110b2c34805415188b222149f3815102ca2352442c4f509f627320a8d3e7072e076c47c88d502a206e43d596ec82a314dc29485350a62054446f465b8dd20a5a266c8e3276a2352250c4eb07010f0645684a11112077c1e088b10e1e133499b857f0cb622e46e2831d114a2e0c45a465b8e1e13349f395e91131133622d929a878322d42668899072a1c1426784a11112077c22c88a108ba142440688470eae204c40585cb09f60a141e0888d0d8e225432d86531172207c27386811151133638284cf094222240ef84591142117428488130b9613ec266888d0d8e2d9444a44cd879e0f349da88a90cf213ac45c44a188b2228427d84cf079a0f3c4a08895072e22d43808653094222c42e5845d0f3a202c40d8673099a22a433c84f111711e76380850289431c3c96f92312662261c45c447f83ca58b21c0c4350942250444a879d116a194c23f88ad0e02116445084fb0a6e009c1e583cd25be26b444488a909a622141b395a70702)))) (q (q (ReplayFast.packedGroup 6 0xa5437485c50db61b8c45780d7038e06fca1f8365112609ec1df831d1106572c459427b8e0a226c0f58897112613d413d82f705f60c0a17ac67b03d60e5c27a816527c2135c40593710f4a1c9417a834e85f70e3cb19888685ef0e5c10282010406459486782fb210d09ee1b3827b0a61047e08f8347086a0814100820329460a5436d86e3038e06fc1b282f7126624e41de81b1068b0e2c47d95e912a50bde21a8347023e0bdca5186e9287e080c1008295037e1b6c2e292a5068a26344c08705077e0c74465898f2b7a202ca1d87df1a7a0d244c28387ab7a203c42782db0a310d261028201040642fc9239076868b10d41a3811f29461ba4a1f8345067208040ff824f00de235ca3489bc868b528c1018201052a06fc36d83bd0a7208140ff852b071619246e842f7a9461ba4a1f820304020a540df86db097626a44c183bf063a236cae589d4823f0d1c0f480f909ea10d425d820104060e1c1a482a505ee14a49be811f29460a5437485c501ae50fc1a2898285ef10d41a3838706920a9431d429d8402080c27882f701aa0a7231dc205040643c41a190b0869307fc10185750692528c374943f131a56c419288e8870f10d41a38387040a080410194a3254a0a5437196671339183e25d820104064a944e7438783d212ec10282a50bd24dcc9be811f13320e4c4e484d309a224341c389d8823f133c152811e8bd307fc101834986ce09f21a3c4350976272c2ba89f50b9613ec1028201040619c4a518295115614dc37486db0dc6035c0e381bf287e0d944c4899b072e0d144d983bd06ce23944fc81e10dfe1eb415890bf069217f21a2c397040a080410182a50e0e079c87890b120de0bee1a282f9868e0be417d93108aeb080410192a48a6f10d425d853709df13bc4554537886a12ec29ac46308c2272a298c89b112e0dac4434529a7664dcc277c45d113d0d7e26b937285a70814101835d06be071c37182d2898f079c26344bb81ea17841694435925e4f3c277843509765b444804503840a080c1c29326886b140c3dc8813086a25844b887070a52223cb72896a8a535af449745038a0625ea13dc0d504f513be27785390a561922281c43512c2518c46344ef899a12ec48044e3816659fa266c38f08b112ee09e88c6886b10d44bd84af871611660ff820304f910d622c8959086a25746af897688b31164102820109030c5418986d92d691166199892e88830d740dd8b3706bd10d61028203099a240429c852b06fa4c9c4bd837b086a192410281ff111910d631e8976872706141c943e98e022b12122c571048a4c521e7c51325a10f362b085450b150ebe01e83ae879700f409583af8efe0f621d5c5692631037e06f8f8e83bb077c0ee81db15010e4e10282030d260d921c0c1dd03b6226a181c893113622dc44b94ab114507de1518f14836b1c24181413f887a411a074c0dd08be4d3cb2740cd8df6141a013c03319e9008631d86352b21006601089fb090200641c0894a80331204275801901d2008427189ef079a553c3448437134a02cc06a892706de4dd200cc021003222d4478848109c627bc1c98027075e27ec384813f13ae0374b2780cd12f2502c1d58926827f00844fd870911e2006445a81e108b225e4066850b2dce116c09f40cd8042006445a829f13f60e8c40b87bb2d0a4aa2013c02113f6006401080cd13ae22d4013845b08c604fe21a8a02819b008400c88b513f6117c013c3a32d0a56c200cc02113f606d44bc801903ee23c40f284810a6e009c4a8813f27960d9c1d78265264e0334ac643af80420da44d2413f827e12020dac285004212046b880e9036a0a844a88a0301861c2c67441b583ee12046b880e90e1206d440b87bb027e4aa20fbc1f709010eae0b384d313550c0e22081b480430c0c01084810a6e14a429a853111be0eac9b389e303ca116cade88112472116c1e684eb08f211b445289c7118a03749fa811087570e04240438d8a8654d42af9348860700844ef417b818611420b0c70111c104fe18e96850e1a567a010c481004204fc473816103ee05ec4b341f788b64d9a0bdc1eb188e18ccb684161863a0e34b4240cb83da032c2ba413f8042120409f83cf117e127c31988e7135a238c1e6870111c2203c427851927ea0b7c0fb413f89d61202010c32f0ca212041f480e90e06078c09e816102f61ed440783af027e008447e80e906ce0eac181940b12610eae1b4893480434f3c01043038e161a24360417b865e213c175866a82c3078c381832f079e0eac3da87b9109e204c3358633093e04fe26784ef2652246a010c3e901d2078c381832f0902008422d84af027e0eacad887b52b92262a09fc703027a0da42f4814d065e0bac16a946b0c1e0c0a010c13f07d203a4381832f027a078c0a6865109f212041e58503080e15fc0b996eb24de0d9c1b482eb05aa21343d4879b2c1a17a40bd8021093a12ea010c10902c20084a169493123e246c22e890e82c303a41c988910442212c0b088888bd314dc01382c5120a0e1c4bf450387d203a40f18703029a0cbc328806f2bf60bac9b2413f87d203a4381832f03c605343288339095e12ec319849d0fe651acafd885310aa04fc3fb87bb292a0ebc1d582e700a201bc178813d09021a5c1e583cd02f6101c0848243049201e4729872f1fbe3f7440389288977) (ReplayFast.packedGroup 6 0x173422c836703ea5b74a5396d90b6a02d405b87b90f621d143f292bf02762024971828b009e4bbc3c08721078a34f443e405988b2047c181805912ee05044cd891906fa140c0ed89b313fa0a7c18f86fc828311640f4829d05f60504257837d134e135c22c836713422344197962c828307a427a811f01b611641b3839910f626a44ca85cf0726140c4d789c309a64f8437d8519028251ba17dc45906ce047c14f870926e64df49d884cf09ae134c3dc80b30fca0bec4b2899885f70e4c28189f0853b11641b3811f120e235c1c9837d12562424298829f26e50506b369411101625442d1881b0c8218e446a840d028204ec2b2931884b70e4c45384d308b20d9c1be8503113622dc9b882e528210166181845906ce0a7402c888711560bec94f889a80b30a74181845906ce047c1cc81f501b60d4427a81e9074e12bcb3f80b302221cfc3a09239257e1f7c3ab88110a6e05949f08cb50e4a2764440814102764ffc9db93f900b2096c38d453787461f6a1d3c35103d213d408f80db053a0d04181845906ce0e640fa83a70a6e242443d89a92cfe02cc088875f277a1cfc3a0825b257e1f7c3ab85ed27fe32d402b814102761c6a1d3c11f08b20d9c38484e327610d4614e830308b20d9c4e5891902ca21d44d983a70ace0d421d3c11f03b627743dc94df029a239218fc11f01b611641b3831f074e1ee43a284e3022121d643f84af13fa0ace27182b2853b0c0c08f839903ea25dc14f87db053a272c43f89b30b9e12bc4fc88e513fa026c4ee47db823e0e640fa890d10ea24242e784af1256248c45e809b12210a7608f897701b60e6429c820503fe14ac0b287db095e57a4504864911ea1c046e8944b05391f6e4b587da92ef1f6c4b8d3cf11150bee25782fa8dfb11641b3811f1366272c37e93b12db21ee43d887450fca4afc40493b70bda00b44ee811f0b9e21fc1cc81f5021e1ddc4fc8731013654224b5d3cf0a69259e1c484588fb711643ed891d12ce0e242f4496788b2259c1c489b692cf27d44b0c45906ce4a7a3edc11f115e27d44e7845906ce25843ed8a05095e26dc384937d26e64ec43dc84cf01661f944b2d37927fd1f6e22c836709ae4dcc4db837d0fb5258622c85e907160df450287dbabd22672159c16503b613ec08f80db073207d4088875f0e7e1d0495f87a50fbe1d5c9fc85ed29164ffc0cd825b00ae0acc26a81410e371c6c3ed94d48a6b047c142952289df14d4277495d84264c4c2b8819092b340bc16d900c92a703cc014495182ce077c708494b88c607a49a8494388c2577a49cc459162223c449ac70b0d811df63be93be926708ecaa382109263044c0888051005a024c03d8c83018124be1c781a68b1f56d4087458d8c4a155ca3882c3002e088410845778b1e14342c645738ae615da496c4910c4a04da3adc32d0eb652ba00cc019279924a600c8a7e8d17006434541838032060a493c0192dc5247e00c93b892370064b6240c58032031248bc0192819245600c968c922700646b7490f803249c2482c0192539240e00c949e920300644cf40e78032039a47ec019293923ee00c92f091f30064a07486f803221ba2e9c0190ba521ce00c887291e3006495d48e7803248da014c019005114ee00c853a91c713b497f48e186e2509246fc5f92ab1237635085be91b7369c7fa48d9878618741c648d788b2140c1c7890691ab08140ff820105da3f52307c60f086522560ef88948ea30ca43a848cd8b9a23623ebc5490fad232e1b395d4919307ac95648c781465a723cdc5390f3523162a694fa917f1c3c94d48b983d634820f3c1e72dd122d611e96f08cdf138433748ad92423962452c92119bd22664908ea691232484751488f92423872446c9211aad22264908d1a9097248475547f792423a423f9c9211d411fc64908eac8f5b248473d47a980320a1408f932a8d571bdc35547a1864657223cdc65f24691ac637d86b0860b13e41824783866257923bfc54b0fe11cbe0fd87828ce70e5c3d0463b86d22dea192c3252951019e4d180668c1f10e427484248bd3047c2f4829f054626da2f4d6f5023d15d69be92c10515159e38189f88a6f26540b289088a6314dc26b85308a6f245426889188a6313544f445198ce619e433d966489770da425d4351a6fa5b64455425d869e09741a844bb863e0bfa21ac9211c710dae91d850885eb00e4a64427b83de501a12ec25d0acd047e08f82050406080421a8295038e528c371836513361ba4a1f898904f626cc17a838b13fa357c4fc427b8bd210d425d811f139619c4455857513ea138c717411f886a0804101958d023e09ea17ac2010406528c14a82d38db6505214ec47713c109ee21a82f504f624e41b382d312660db41b58953053a23ea17ac27b05ea047c49c4349852a0d1636d81bf077d047e21a827b023e116c100820329460a5436d81bf27ce06c41de834512650beeaf488b685eb1c2413d811f08b610d41008203254a0a5406b82fb05ea138c9bf42f5886a528c374943f0406080414a81c701ae047c37182f511250bee1d194d685eb08141018365112e116c17d88b705ea0d1e443830381aa59fa17dc20303fe0bec13e42f7900a0f4213dc11f03fe080420083ff04a5047e21a8347023e19c429b860f08be15d4457411f868e10d408f82050402080c33894a3254a)) (q (ReplayFast.packedGroup 6 0x440ff84cf0dd610e41f983390afa0bc429d859d0a5633546978cf28a57012c027802f288a1ddc39887c700f254d46e481011a2514a636e81c3077a14a419c4519899e1b9436e85188a53133c37281cf0dba1bac18d85198d820282271c4cf0dca073c36e86eb09c614642ab8211002e0cdc18d80a1290a51c228cc6eb039e146418d84e3066d14662678ab08a073314a028df889df39d476996631d3d138e26786e5039e1bac27e833b0636557caa780a1093d13362c9853a897b00440c8951b280907ae0f586510eb512d6aaf8dd68967013c04a44af83ca0cbc62344a79c120b6c769440b9d720bb46ad42998532382c16b8d6a875b013c0288094875315042a28d6a874f397caba8df887270cbc52c432583c60c94b66814b042615fc9ee8782871f23ec00c43818cba129a1b6c36d2b410d4617696ac868f0104a17425d87361c3c31340e38256122202cc5531621015e02c825d08e61754305834704ba015c10282010db21c3c29a969f01c50d1e02c825d08e64ea218fc73529910beea8182f985e20ce212ec25d11160be412e88af11661bfc0ff8201063e0bec44d834704a601bc18e845906ce228cb148882868f0974457831f05f20c7422c836711660bec44d83a90f6a213c37f857f2dd6228a17dc45905f60e2c45b42fb80ae08140ff82fa863f0be412e88b308b217a4199889307160df445b8d5f112d0be612e888b2ca21014aa9425d85f2015c12e42fb8c7a221217cc459023e17a41518a0107160e244748a05123a5a5c4fa40e3866e48b4071425d840a07fc0fac8db05da05c6a8e912c81c708140ff910b1fee0b64875405780ae038c2f484590a7214ac1c5864881c701642ea847301c5015e02b805903fe11b40a0d0012a3a448a074c1e90221015e22d805901d2116c02c84590a7214ac02b89f51402192438086bb085e10e420d80b30a0627b44ce817108b20d9c1c5838f136e24749c48e2a80af050410081ff05f2094c037863308b214e4102852b0c9243d435d805703ea17cc16b900880af047c2e6892108b6016422c8367073207fc06d846310fe27e447286ff03c210bc21c9409083602cc28189e9021a266c39f868102e24afc3d2881b0e4a0a2c02b825c85f318cc22c85390a5615fc32486bb03ea118c4fc838b13660cb4b6b41f5823e1734490845b00b20e6445588b30e0a10bc20d88a70a06225c34088a30ca23b320a0c141129a222c23189468283116c02c80e98baa038e29c852b18e2192202cc0e901c601640a089cf08be27d20a0c0e900b2050422f93cf127d05069e7894681d3038c4b888ae81c713bc02cc45906ce047c1cc80590b9a038c27a870502820bec15180db03d2044c07496dd294e4df42ba87b90f621edc3a292bf107a202497188cd005a013c2d2853f0ac217044168833105e496c92187310e761c64a63950300f653242c5816505f217f2089c1e901b60a8c38284f50b9a1f9c3ef878f0e8e20e4971828b0226044497985ff009e00b42d2853f0b8220b4419925b24861cc439d94c72a0601eca6481651c9903a602c814105f60c7c07181e9023e0a8c2e6936f1a7a0d1c958811f06a2102c20683c701b60a8c0fa80e925b2252c6b68cff101600b4028853f0abe1fec2e09291105a19f40b48483097903a608f835103d20a8c26984b3096a03a4a0e92391022582a074c3c703d2047c06d82a30e0a13d42e6845906ce0e64582960b01d214fc405802d00a24afc3d2881b156e09741454351881a07a406d82a30e0a173497193bd0f1a4afc4098745107232bc08992f30bfe00b429f93c2868f0bec02c8141063e4dbc071811f05461c142e682b30f1a210497192f30bfe14fc12d431f88b227641c589a885f7050422c88b705f60e2c44d42fb828222dc44f80e3023e01642e6845906ce0a84294937d03d6210c3dc87b10f6e1f9495f883d27fe4fe4466853f099a221c269825ba9aa4984928414180b2038c08f845906ce050412d82a1253d096e44d8967110e096caf488968283038c02c814103d2047c17d82a30607173495842fb85f6047c26b84e31ad90bee08f82a30b9a036c38282fb06064e2c08f82a301b617340f483030f1a0a2c97185b50b6e1c1427a81ff040215fc1a387e70e8e044c088806f009e0c7c1298876868f047c15180db0b9a0c0c3c6828b25c616d42db870509ea0e640fa936f1a7a0f1c04e805b068e0c7ca0e8d6d0e7e134434d881b2436195c32a858e868f047c3c692e326de02741e382a301b6173414585610b6a16dc38284f5073207d44a584d10d36535490d881f0fb21934412431f8f5611641b3811f073207d40168ab7299219ec39a881f02d20972181c5b503d2204c3a287e52902044c088802d26de024c93a42fb88b224341c489a88567204cb734141823e0164151896101c7047c02c845906ce0acc06d80e3028226ca071c0e308b20e2448c42b3868e038e07188aa853b194419795c481c71164071838b00b226cc08f80db08b20d9c0a040e380b2038c4e589fd023e0a8c4cd887f0565050627194a681c7038c28189fc81c7016437c83930682047c2e685e508b20d9c1cc837d0bd20e040a0889f114e226c27d80e302ce19e426a93d3075a1f842db87b90f621ebc3f292bf10364d5c9db93f90aca0a720a0c341028226ca14ec6170e5d050608f80db0df2) (q (ReplayFast.packedGroup 6 0x9e41398d311bda1b1476988ef116a33e20d1c18d00220b940d082df1c9609e41398d311b6637b410c8ed2831b06340d0c09b093a025a0c6c2e105ca35aa04dc1a1013619f40d1865503420e94b2b95750136057400885432a6a063416883fb097906860d1809b0642195404d8011034605740d083af2a6a12a21d7c65503221efc921810f08020fcc66d41a183420e9604d86550022068c02582e1065e0f4c6a541a18dba070c0d0864107761bac0e786550322084c18c8ae501370e940d08e13013654746a1409b834219540c881f90c66068c0088e132a6a1f0438c804b0a86162497c87c5100e1efc92187cb078632941d782790c82342c22d840107e606546638e192a6e013ca60952b095e1734a8f809b09bd0ebe0d08518834706841d781a30caa00442a2803b0e46384a1d7c2e103450e960d084cf0966127caba8df083470ebc1e58cd5034602cc2678ca68347068428183cb099e1b740e181cb1c26344c13c83bb034638c46e48197074a2aaa281cd4b079700f41e544b383420b3c16d8e2c87971954008854307b20ebc0d081cf0dd612cc0c682130632140c29485c10932162c1e58dff15ca3714050458b875e06540cb858b195a09e466745c18caa00442a183af034213f46638df12abe387c1e5858b8802189a294c6550022150c1ec87c90e9a06840948143059e0b540ca8e0f04f2342a281c6550022150c1d781a1099e127caba82d107f61bd425ec7c10e321efc921804b0b16199c70585291d1d0b460d08cc719f20b44662418d8caa06842678191093e063435e8cc6831b1954008818d2636100406785c089671954008854307b212cc0d08d43075e32c432a80110a860f643e087190f7e490c025858b07f63544191810e896706846a187c10e321954008804b032235ac33392f8875f1bf425e95750caa00440d084b31c2637c42a18129075e06540cb82d71a16383c13c8d4289671bf425e957500de195400884b30e661f241678502896700bc03d843f096512f60d086552cae387c25e8e5e8dfb19540d0847d2cae064437e94911c251bf632a801100de11f4b2b8191009e00bc03d8729248654dc37e84ad0e3655b425e8da3050e372238dc6550342386c25e8e568dfb068432a8191042613f412a8ac68cab133c32a849f2aea068435e86f59c5a0b6c6f846bdaaea0b941678e0a8cfb0b9473a46558caa101432bc03d005e335232ac6570cfa19546a5467d8cae06841708e128caf19542a981a10cae350c1678d3f16221a5c6b385490aca485a32bc5530342133c2a88d690f8649fc17082d71be22c4434b8e291aca3664ab683ff085d19560d086dd03860ffc32083bb0caa2b9428cc5191c1e0b546f846558aa6068426781cf0dd60c5c18c8571047e24e49914641899e185a313c4cf0dca1b7427e818916261b0430bc2790871125627f84948bdb15c437a45e991621efa294c2f3021d12562b783f0834312540d082130322090c2a9932307fe1bb436e860a892b133c24f847d03421254294840b099e1b740e1833f077a09e421b45298342133c24f847d0476102a24ad5750de21bb40e981cf0dd655b436285e9092a4954294449589fa13fc296852f092a10922f4c4fd09fe006c00e957308491706267843889c74a1c6f643d38a8634d20d0c4e303420f4c2f4951d0b8117a6008804b1a9634ec2a183d10f821c642c485f51acd173e2688b3a87a706842e780d509c606841e994090022362c23b804b0802094c19d971505e214dc1f983d10f7e490ca22810f19b5173e26784372ada09fa29bce6f0bea37221e9c3d309c606840088e5b0a8652946ac43d3899e116c217845b0a6e138c00881a12ada17a424c83d30a8a012c2e795350f821c642c48e870be637922f4c4cf0bd2029421c45e989c6068429b83fb09fa13fc2128ebf0a6651b400e8253039e1bac19f833b2b4e0c6a271c1a107fe17b42f484e28bdb0ffc267842e8bd355b429b81a109320fe41ff83d32a3a173e6bd8da31cde0d2c6e443d389fa13fc6998d4b1ab635446ac81f9007a0f0c095805b07a61efc3e187cb0e2649fc639808b1aa61094ab68d6728da34dc2a486971ac917061738e308b1f040cb8b45758a9a568a205c4fd0532557c20545679ad6547473a44f38c2618542798d5a8acb168c2d28d532ada34da29bc1a10a5114ae27e8e092abe3ada294c4cf093e55d414c44f3aaea34fa271ce5b2a3a35620d0c1d30386138c12482470022362c2798529009e14ac08c81a11cea37b469885432b45068600884cf093e55d40e581c3034214dc16d8e088a6f012c26786e50dba1af429b95350f821c649438ded05b636e2295c4f3099e1bac0e7849f2aea0c6c13c852a8a6337b474f8db30bea0a1c926452b8dba070cab5449580461252294c4cf093e55d467c82db198913ce27182491b16004412385290a62070c0e982790232155c0fc804b063a13cc66a8cad0a8654d43df87c724c21fb424c8cd50786338c0958ca90c923374308956d0ec232ec2d28cf289e7133c0e581c3034218cc0fc804b09e6013c01785370a8654d458194912a3e1efc3e0852b02b605649218719072e194ca9b858909320a8c06d86ff1bae3414335812f2aed14de27e8dc91a2606540808535947a28d42688a368a63070c0ba84e304921bb429486450d2e091c13c85571b16) (ReplayFast.packedGroup 6 0x64413c86ed0dba13f427f860b16b6219204bc09703a6070c0c8825f04f2047414c857f2c450a660c8825f04f20e9427e84ff048e010c9bd80890a4a006c43240978532150404b429983423b4c6f6804b034239d494394412a69025e04b804b0322097c0e78401074e54d43e0871904f214ac94384fd096a0f2a0c6c4fd198a557c6714097809615fc1d2825f0256184c2008657012e08ec6c581f900b6063414c805b03f204ac02583c509fa13fca9a838d0f7e366c2ce87ed0e2655fc045840f084a33720c6c12b078a13f427f8dc92a6a0e343df859d0fda1c4cabf808b081e10946e7409785ea0e9412f84010cae184c0c8812b0afe063404d809704f20ea433283ab2a6a1efc3e487c124c21fb439987192afe122421383cb07be34146e78ca31bca12dc25c82d12a5e362c2218445060e0c140c78b6307160cda1efc3df19e62b5ca838d2c87bf012c94343cb8342073c66284a71a0e23bc6dc43ab8322097c13c8cd51a2639bc4778dc887530bd420086570c26012c3218849108a1f1c38c93690a6e161217ac6130256012c31e82992a6a53f43e042d18f9607e405d840d07bd0a661e283a50322097c0e7809b012e10b42138df91a2639bc72b80350126168c1d58d7b04760c1c6a6828524d209cc6d1425f8342102c17a812b1ad613cc16883c9053213f427f83cb080a100412f80111a963564699804b075200f4a9a81f900b61efc38987650f96022c2ce8c73084a354a1e5c2f51a7632c41688051034235ac6a5854d0796547a0b7c16f0ce50f9eadc810e8797026c04b8109020235642168cfc85eb547417a42d1834213fc16883e7265a0fe41fd8d8b00220f2c02583a905da00ec17a94051b3637b2168c1a108160f246b584f31aa2158c1fc83fb002232c41d484950f7e0b4224ac04b03f21d942b28d6687cf06841768e8e879706841768cf885eb06841768e7484bf06441d286f103a60f9a0c8c1a104be06442b3425f85d638c417581912a3a351a0e5c2432a9106460e7809b012e097c0c8849b2aea382a0c8c25f074a073c0e58e0b1bfe37d486c8557198a0bd400881911bf2012c0e7802f0a8650146cd8db885eb0e940e7802f02560f2412482111bf2004c02284951a0e37ec0c9805105ea3654ab68dfd1c1221846dc41cb84be0e9437281cb079612a41b184b31b0e09242aa82110cae004c00b8045092a51c47478eb91a6236cc67c8e75078a0144095819305eb388439a82f4896712a41e5825f096600d40c984bd0022068475c8db319f239d41e4812b03f602441d6936b280912f61d290d91b6639d40298ed28967004437281cb09520d8c12f83a50136025c259824721b2010c9bd8d31126614f47698d8b085614c2259c6e5039612a41b1825f0022012c1d281a11d7234c46d98cf91cea0f24022940512663b4c3df8d8f248639a4a22861105e20b0a254c3cb04be0e9436e81c3039609d40cf84a90022012c25990d903220ef425e8d05195a00bc68985432aa112f60e983a50386436413a8119002255b425e8cdd0126398c39e87c92a6a335225ec1910426074c376829b002255b41d684e3097a373a271c1930dda1b740808a29145e0a843038a38897b024c1e3803503f2375c09587130e6a398a259d56d1da613bc2fa8dec89530e9436e81c304920ef419f83a487970f2c12fc2eb097a343413a8d9d03f613f4259955f09520bac7238e3b0c260f24008804b09c639a43df850304be333a281c4fd074a12ccaaf84a905d638ec30983c90022091c9bd8e310a460e34abc8e34897b13f4259955f09520bac71d8613079200442a0804b097a36740fd84e30eca1efc71883d51c8d138e2d28e46897b0bac71884fd0966557c25482eb2ada38dc008854107a21f0c93f8e47251a17d46e144b3839e0bac6fa44a98aaa0e941248211002612540228d870cae0bac71d8ccf1c62343471a83c90256153402883d90f7e1f2439e8e211b3a55b471b953d1b850e960c681a11c5a0e941758e0e874b06340d08e2d074a0bb46a143a584e606342548d87198e073c6f8802f09fa557c70f812b0aaa09e468583c90dda074c6cc8e291b7a1b140d18d75047e15c41d28210834702440fd804f034512a60c680110952350c13c8d0b04e63664714818d034238b402584fd039e37c4aaf8e1f0c260f2473487bf07aa384a254c18d03420bb471641cf85aa0b6c0e783cb8342392a12fd4051c61073e16d818d039e068471641cf855e026c04b825f039d0b46a028d4a84bf0b44008804b05b604a40fe86ed03a60f2c12390d904e64dec13c86c51b6639d42918d311bda22d404883c3007a55e46c78e8f050e016c12f43cb8136025c24e82db19f20b44008804b05b60abc73a84a7280a1f0438c84e285a30b6c15782d11b0e09cc13c81a11a62195c2538db31bda39d467c83bb8a92024461a42d1855e026c04b81cf893a0a620d1cc5d0601063636e81c3063a0efc0e786eb031a0c5c572418d85a206340d185550de21bb437281d30dba0eec4ae823f0422004c00b8235275651c21ddc1c3039e0c7436e83bf0dd64f121d7c6972ae10b460e181cf063a1bac168821306321b741df8ae485a30b9416843a5802608d2168c18d0346155437681d31b1e08fc2b8821105be004c7258c9f0469068e0c686ed03a6004417282df034606446c580951c96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e4a4c7d2b517d5026e523809b17a9250e5ee8bed17ca4cf4565409b948e250c04d498d9226115a4c5c0351f15262641c95a0930b43c416d9146930708bc29d49818de61b724bfc017262d25f623b894692f70b9c16b916892f3403c16a902692a3525c36e492989a62542089c46302250066a51801891fb149449440538072014a439c67111f918b6338887286af18b41ab48618dfe21824bbc1df258509be076826e92e311849b746718ce2015a4b5c0850102021c02b80288387084c0e1496780665c5a1c3c32f070d17f62d2846e8a3f0e5c2fe44838a3e120a0b4c1fb02d1259637f8e3c922f081448b49619fee0bb4885495d802a4bb24acc029057f05f415f494d8b4a228a30ac61524d11f5e7c3910321fa43fc88487d72201251e2028608887b40cc7ec9031206a10f47f5493f9ffa3ffc7e99001087a3f9249ccffb05ae43ba499cff705ae43aa1e5c533079524ae89682ed1ff512a625494a0924710cc212892189c210e243ac3172c7a239a100c87504020c4a48fc27f04e2247613f8353050524665e58be706622b22488d01f2a3a4652486cb3d119b04f4564487d95fe04f45ba46ddac7a247a2f8c2732cdd11ee5928af510fa2c9a23ac5f10db90afe22c82bf06c50ff609981a084bb033c23d88cd07fa11d412e96bf1b0e1906320827e9213013c2b08cec920f23a45ca48f597662fa45f38d5f177923a65cb8b5d1abe2da2472cc2717f230946af8c0291b72fa41bd8b3c91af191c2e948d5ad26006cb3542bf84da0afc1b0463b8c763122468d4db04a502ae055827088f711ecb3e48cd88f6182245ec1e310bb0ddc42e48b7a4da0b021abc357058522ce2ca853a888b111429d48b186ae0a62457c687034522ae37186c0914f385494548a38a9259742de41c3867a070a302c6d70dc6181244fcf3d02ba461a44dd0ab222641a4887843d222102c60e280b111cd225ea4a8bc691270e7c4738029034204cc18d488b8a862c1c1e84887a0020b84881432796822cc41938b348b4f544ca7d418395862f5c1988bc4815b02b40c1842488d311a496a443d8b4e027421e8d5518e52216028804f2109220e560832d15992206567832f17dd1afe38586be8ee31dc4087487f85da447243ecd5f15d121ee2a1853f225521de0f08a3690eb1bcc18b40118736004412f849e80d30734034829a90d31bcc18d4825904a0cbc98f4825904a2b7a432c1d5256d218638086f719311a462a68551252a416a1b2c3650d1a1a42424c55304be1922422c323154d210e147824e907331dc26b84d1171d20be346836490131b84404482586462b42404c5b30de51faeb808b228fcf1a4caec41d1883e1de208cc1c103a204623f0c4eb08711f6e1998256846f2cac5948af71abe2baa08bd4f50589045608b81150341019603282368fb3194c191816c8f630b5c8ba47839d6601ea36ecc310dba31a23afc1e5142d1d1e03384068e834ebc1b286918d2214ea397d2110cce483238dc43309d2559a37ec4c12acd1bd698e842e8de7198432f853a8de3194c57345ad8b5a068a376c401085d1bae323853a8dcb04dc3d441d383460d940e986628dbb0ca457f43a98752463a35ed6131f4d19f61db83b9037e4fc2339c04f021259e2332c15d2189195e21986558872190627095668af315e47d8462b8ac217ec29b4579820e04047a0430f8af20c3a1d4c3a923b918a6aa594eb0eed189e2a4846910b1177e22a95d28b83157c295458f809e56b22c5c2ed23210afe15f853a8b0b0bb48e945738e1a3a0a2b3c135093d15962af85368ac70a1c027803300f21ca439992430f92086c28688588a7b0a1c73845378a865532298c5432a5914ae2a19582823b07c408e4529860e536a28cc04f0ac2388a281c2e5205d13fe35086a7223913f60b38679170113ce02e961089df0b84172900a89c70b8480044c58a660b0a25ec4250973060c26444b78382074408e44b58d161312259c6d90dd2182a0c3c187034112a617082e520a1129e88281951f0d11ae2fc81072bae1fac2354495a91a539a244c3c5079244c2222d2af0849110ea778e210e69103e0e982c4881b16b4212440b8d4e16fa1efd1a723121a9c8d54181830205f401443d7805a4a021e0c3c112b10f2e98e843284df09bc0c093da8777117450f43ad826a18bca5d43ab8066163a1d4cf49239210fc39987c9238a50147a443a78a8248f207ac0f529c90e9633d83732e19097623d936c8023004412e434780220d1a182c0110ae50bd6008862a813f004404f42d18022177a14cc0111b01097e00893d683ab004497b41d3802218a20e7c01110d1070e00893128347004437941a1802207520c8c1650cf62e020c6c37926e1026e2318bd2812f15a43b240958ed21c64a00404b8a4e166a008c01101363472008c097074a097c37686dd0096091c6c383fb0022181c7458dcb0bea5c52025c0970386004404a804b0342195c0c68ed319e6379473785412aa1063612f8657012a06441398279039e063466a8dc9074e344c6d183c90256068a0c6c53f012a064412f8279031a372c6828cc107e60eb41eb951e831b0f0c29f804b0322097c13982790342073caa88cf9031a32b465d86131ac5070e0c8825f04e609e41fc8cdb1d16372c68b8da51ca2195c1dd4097812e00441ff825f074a09242aa8211002a) (ReplayFast.packedGroup 6 0x10404480d512fa017403080ab04ea0d1a055c31d0092061c1fd897f00be13cc4ae80d512fa01bc13e80ab076a226c14c93e703d90a661cf947105325a4c955945d01364f444a1489b8092010406a899703d913ce0c3897d00920104044805f0712018402e835984ee0d1e14a81ec86270b1cb21829880bf0cfc02f41878092033c1cf80490082015c4ae897f0112239c0308955030e0c4c36e86d90dd20ee41be8298830f10041a3937b0a4e012413a90d9008202244bf818712fa0d6427982c72ab62652279c05d00c657043748457013626121acc06100c613cc44d809b06b1269654f8c9908be31fa4cac42b2ac9249e88e82db21d90d661759146868f10040c3804901aa25f41a3808305ce401c80485f32e290d1e88982e7200102ae0248041011225fc4ae839f068e0ef436c86db2b82249c1ac82c70a6602aa0c3c95500920104044805d00ae2574473897f073e09dc1d8838906fa09e41d98347030e25f4200806100ba0a54031899500ba018cae086e908ae026c4da9000934354746874995858e361429785330192178a4aac04900820224030806305e20cfc441910721fa419c1f390fe87fb09e44aa413182620ff24c4c5f32211258604d911292a310bc22b958480bf0124020808900c2017c4ae831912a226524a7d28b215124ce4998ac880ff01fc7f94933954620fe55f95e9159d195613f89ab050517061c5828289df57341638359050113069c3928488a726cc89b404988020122221c321176d08c688582db21d50476173811c83e313bc4b0418787360ec41be81868363014c854411d85ae43b2041cff92a3a4432024c04903e2020a024c97d0866020c4ae80491b0e0fec4e48b5b12450396139867c809303941fd808312fa0124021937b0112017408e945d08ae1b6c0d881edae2a541409e8a2705462cba08ec52512ba248a024c0e5010601244be811d206a4f044dc411d87f654748268f6d2b5e170481f40e78b3a248a072c083009210cc7c69123007207b407c92e101ca4b2c41f90b1228a152464340e583da020c08e80e525c2504c07c804922460f0c7c680390866272c0ff804326f60fec45a80e70a4a44bc8378123137a016c1398443216107b602491231f1a00e41189103228a15240f683d900864d1c3e0914307f61c64229912e8463257402491231f1a00e421991450a920f643df87cb0fda0fec89781ed26f64c6c86c852520de451c05d843b084a10e425584c124ee44fa041c8830462010c9a3808307f6012419f919f1f4e46548d495db0b8108c64418230896f150ca5e8039298508c6024833f1221020e441808283db01240a0408380920cfc8814049880a07b40f8804901060fec4be809b28ba263c19780ebaa0a2b2a024c083009207b44be92fb1341020e02481ed12fa12dc07583fb28ba08c404180430112371402f805d08ae1b6c6a483b92bc229b41be846311e9020e0f684b701d6020a118d45d01d610ec87e8f87220e43fc01c854307b21efc3e580bb20ce4c6c9cf8231129e148c2968457037e07341df82010e1a2c444b044b783da10cc4d292e1023a03944d341ed809225f449984b72826592c32a89891afe07b444189a1a44e5c524cdc27f05060e14a7349898caa220c0249227086625f421c9627124213acab3828106ce1fac4c489a116ed1956441893301f201241fd8654926701241fd89a5087625f44cd897f110643f47c3910721fe00e42a183d90f7e1f2c05d9067263624ca4d3c9c5139524ce4418961134e24ca4e5c27f0b62242a457c70d115d266e1fd945d175520fe1be94e68c83590c12f45ad8b5216b2024c33f009207c61cd964b282607c46bf811d01ca2714219839b2c96504c0f88d7f0c8210e2024c40500911f561c4827a809325f402483fb134a0cfc4bf833b0106010c9bd90d90112149c02e84570dd21b6cae081b1058e0df4b8a963905d64c12041c43307f6517420e895d12150126202833f01060124075c0eb0239012619f83fb010625fc4ae843b06760bc421989c900864dec98d90d90112149c024805d08ae1ba4ae082c706fa27044cd883f0faa1f2c3938823021e4a3c83949c9883a517448549c785d6454a041c33b067e10cc4be809b023a03944e2809b0106570c04d92e103ea081407382b929ce09fa4e2d37b0a4a248a4e1c2bd0635268609e89a0938344dc175910e931700f44c549bd85024b5c13886d72a1a0d824dcd71505ce54741c491be936f47cca8e905088a70b84800937b0aae53b48a3434588a60d1422849b585ae43c24d9c2ed1ff926be175900a879b145c1e649ad8136440a441c88306560cbc5e749ab84ca0e4243fc87f1ff10eee51083bb1431029e229845128ba06fc0e680a68ea31d444c749a9923a0b1a4d3c91d28e126964be809a933f547480049958dd226523a8c09b0ea2267a4c1cd4517711f5e1348982879714b429283ca8cab44247c390fd2206441c3eb803925aa17cc3e1846924fe455c21d86552151268655a96b3160105e60bc80aa93332664a73499f976a2f94a348aca933b194c0a596b681cf039c08e499ba2a60bac88c4999ae26559a37ec4330dfa10e24cbc97f12ba022449386e92b81012e297804a896b123425a499592ba25fc4938baa932709ac01441c18382067a3a8d5052a761d4452082a3173d26465bf8a3908be)) (q (ReplayFast.packedGroup 6 0x18b49d78ab6912724544494a138212041c76f42d3852a0b4c14b49df94262b1454c45798af2277a578c93f2a3a24aa053d4e7014d2bae55e86e4940b2814540495988b2539c057895895cf33ec10a4ad780264d1a45bd4f705ea0a4c45b4ac594762a84af48a7695872ae4534d30f16c5284e5098a69261e28acb4b8a6e93a327445074abd8c5a124455bc7a9052928c690e8a2293e728c48e982db22c91d463a88b9d06e22db231fc9f306de18fa558cf4f2a3a3bda4d6c9ad19352a9e3d0880e9527077c28548d186662342539ca9914d32a6c5348d5f14e5284e5098a23142a357c5124a8b8e0219aa53fc1a903e916ae78c951d1dd506ce2d581b294f7002c4b34a5985aa04747fa4a4d86d22cca523d51d223d05c60b8900a946b08ec9194a3185aa0bac8be4a1986720cfc505c22104a5270e66595028dcb0a540e381cd0dc9196e32d89c29413094c19f4a07ac12094a501d0052a3a449a4e1c62d052a07344e187a88c770dec50141af835e2dbc31d4a0588ba118c53d4a0386e22cca4f8c9f1093d28062308c5887770eec5848461164527fe231883887fb0ff431e945e92a72b3c56384d11591218643086fb0e0a3272077c0ef12a505f6993948702fa5a9a174c2e923e527f636d857c93f7117451848e7987230fc32e8c888637239c18d49f983263f2a227c2c105ea0b0c098844f2c8527dea8e917693eb498c08749f3972e0dc45b449f183520d1a4f7c0391ed927b64c88a3708c22df2279c4f305ce0bac82849eb98260cbc56a49a5809e15844d249e98b4a168c86649e7820243e24f2d0fb1e5a04047d049e385ca0b3c8b649e1a0d6043c88f45798af2041c0848edc93bf3e2488981031e2d2776adb85be935726ac30549db8ba6182a07bc01d01ee04c24eccbcb06ee2fa24ebd1b323721a948d849d1827a289a44ad11d22361a8488b44438b9e2252066c1e901990d2e9a6859913a20d2c2cc870f08860ffc25996c893ab3c0c1438f1093a3220c1a5436d94922914527836d1485265614395d086970d2c9a64695948a56c45244673948a2924a948a4e86970ffc2cc867306ce1a5412e834b0ad610e4267947714890d2e1ff834b0ce70ffc4ca856b05021a54339825d087210cc05789d109da06ca4e8c70b18e2139c4d5d26b1cfd26561ff8599132906ce5a681b3145d26562f28995232a3ccc8d5854910b254743e1901f24fe09d494590c6932b17944ca8f2f1e72152445183d10b4a1f24783876f04ea36c477749958bca0fe44ca80d50d2a04244ea842b13a21c2c4d549d18212035412e89d713a2463a4ebc10904ba17944eb9187232e1a9c52749d7aa3a152401995570b1e16947eb827520bd275612e842f09d619cc4e8ca45144e0de45274995a1fa3c54833910921f6440c87f803325aa1efc3e187cb24fe31cc2df91010d4e10ac8824695a69a37dc2cc837d0e1e0ffc30585d1077e06fc9359267069610cca73827f268e0054491434b8bca09e413b89950d2a406c8cd907d218a0d2c8ca46958d2a547481149cf8072555a4e6c03913971694aab40b1839a02c24e4c15d292127164e489c515fd2726197832b18d11c6e38d8438938b0cb459243cf87b20f3c29b49bd97720dc45e849b981aa589a4dac1db143d26ce0f481df141926b626a8c8e912b033440587a5112a2cec9538b32912b2eec44a45cf89ae173a4d5c25d00ae246ca1349a7838a071c03649a5a60e1622375c6450dd526264c48a0e932f0bb479d4995a21243f44a690a8905f20bc13b83608ce7462483d8f2d21f6461c339918e93132b0414f8aba92ff034c0234961808a4d1a4a1d4cf04111a56a8e8943114516be2d7869485b30b648ad495d88da10ca2f1c1a303aa178a4aac45701e64e6a2b5d2eb0ad6440a4a1c5a51fd124a65078a4d06622912357c5710d5d0c56379831491eb055498148db8a8615248da48cb83c64d4a221c443159a0c8c55e4443865e110a16cd1ad05b2407a44dc4d51525162e2c59018901304c4163475186de0dec62b474192261142261c2d722c501fe03f82d705da4302206c4390866130c206458598da134463144f38b0a40a225dc2690de50ff64d283fd1536118463d43fd88ba118c54543c1a3e60b648b743b58b9a172c5a543598cf224a21a3c8cb0781061e4bd902a821b1784b5840ab87d65812044c989220d018e343954e8083101402040618776118c585405f82fa1d02024c6e91011010602480cf0081017629193388083017c19d8049008201bc044806100ba061c4be80ab00c611b4086867d0ea1043613b82950ea1018e0558049008202240c3805f06764bec4be805d00c2018c0378359077219f436d84570ea102ae20080490082017c19d818712fa371497d808900ba018403180b300de02ac1db83b90cfa075c36d845712c226b453695e1104a036c086923910225b9c46d40ab80920cec6e2827901560df453695e111ea118c271418780be0cec441818708020124020808900c201744bf894717560a5413282770582576c5da8bcd09762efa0c3c4011106017c19d80490082022403090fd015643ec883854320ce018c87f910307a21efc3e187cb24fe31cc880842b220a44242f9840a81570ff487e405f8092033c0c3804900822574044806100be13cc14c840101550a6636e81ed8db20ee2055c049030e) (q (ReplayFast.packedGroup 6 0x133c354440f8db20c2c207485fa82e217a63fc0b3050502c605880490631145e28b8e8693ef042443849e7868252da04ac545012a57ba476c05118fd20d641a89f7202d20d6676827904e646147cf90f9218216944768f2b005a0404a7787350e7a496c41a8301277e533483c828515ae460a476cced230a09cc86085a504f23e7c87c89e722c2361c8c18219299a41e441688b524b623b2676d16d13ce0b7c8b04ce382025a6a56bc23f15ae4e6a641cc8329dd31a60818c6893cf3374795918513ce45b413c8f9f04e6430487c917701222e3e0808b8e93cf279c0228ce92306338c8bb4ce984924d1a671d18519ba3cac0178cdf21f1279e66e8f2b230a3e7c0c991770a9221643e4873d13ce02fa66fc5f516b314fc5ac85132a65337612380408e73144ca8540c18122490439c927f298e03041b98d6499b714fc92c4cd5a41e17d49084ccf8b4a5332665c37b06ee2cd24d7c70f067d21fe43f82e7135d331e33d83732739331611d833e998310dc2369566997715242f98eae99630bacb454cad8d0a4eea4f5c9eb065a0cac56f4aff943e2bfc56d9451164524be06a84f1125d32a62368438994f58ecade42c998d62a3c6a084af14f907260148227059107060e481c08d7f5a8435f4b4d85ce2d32640c2491901250e2a58942900b20141ec41b1a2123e1c0d890fc84a309440204ca5806e5344aa0460d8c1a3f9a332c6651e1504e629385230271122e2f995328007184c007800309160f623ccc1a9291a1e62054c25d0151328e0f2865102d9327e0f186510662357264dd3a70237010408d45e38b5a178a131c5a504c53256061894091571b6c4554573871615ca648c40912e1323e23b8baa991309040204c8783460c2c17a4c81847e092c1a54c7f806248fa077c1c701dd260e59a898317a131ee328932e98ef0e241414c73a41e0bb48264b4d969a409a08bc5230a4e045a09fc13f208131b609584ac98d317cc28c4c63825212b227fc6a509fe455262bd14d0d46453a38bc1931f7912b61e280510e2d096e256825a987b151c29f9152843b158410e4bf1821e3c6a5ecc5a52b1d2e8698296a2971f15244b34b8da24e47dc2fa91f895e316944bd435186a2461416b905a8d231a449674a818c4a29c2533c2db23bd15065f8854123fa151c8fd45418a7e15048ff49b585d63d920bec17d25ce19224d8c2eb23fd25ee2a38d008987130c813418792f63a5c0c344c5923a131448f474f8e9e1fd49cc962529291d7e45c875e923722e45c681e1150124168aa82db21ed18163298a6681df073409b80ee8b2b2e3c8088ac8891b07644da4443977e2e841518a42821709b413e40a988ee042c054430992361812085c70b2b32182a054c4770c12166419f8e6b091a11dc3048599067e1c3c93596a109660cd40d180a9087210bc0528e7e815311dc304859906760cfc38796a109660cd40d180570b2a241418483070ba60aec15788bf24d612342e883f9015202cc4b0842b29e209f41b389b115e22744486810b08be110c5ec49b1936e315c49940a9987a10cc49183b12b0a02a40d0448d80ae11dc30485950b320cfc38796a109660cd40d185d3091a26c262ed1c705b6458a62cc0450421315e09e8b410c7a2d0a5c6c8b90ebe2bfa5c2cb8d09a22e12378c6510de1312686d80911f7930fe45191c0987b195c1404c3984424e3253fca7f093d30d62688c90940b3e5416d8f8494032814ae7846314012cee36586a88ebf07a43af411d823a3fe2207cb3b081d30c683a82db20c930be78c81031f150b4633082d097e70f0c1e291e2955735f45554b6181a20c845b08c3d185e57a46214bd79eba3f24080914697ab43ac16a90fa857f008c15f8270849f0944201824e93fb1b644fe46a98dee1aa25cfc5432ad12e7614f8b9e91631bfc37c8b9c88ff0cbc23f482f8d1a20ba02fc6d711610096012805e81e703cca14437f86fe4fda457c39b115d23f633888fc978f021cb5446998dee1a620e9c39d03a500861e18020978315345e049098bea2422008c70f002113f626a84fc871b0f141c648b18dc622c25acc0330a6d074623683ed03a126b64d68b95173a13445c843ed87da2d625b4c3b928b20eda4fdc3b9076e1b6ca4d49ed945a2dac2318b68932326444f68463132227ec4f6454f8a9e093a5e1c32f162526b64d684d709a63252412c8252bc20a8c5364bbd805e10fc9649368936707944d94a71858a0b0c09993008cbf199c1d341558a5e197c0aa458b854629c2281c58b05c20b7c281458b8b160b9c17590248c7718ec5e1836f16852eee991804b0c592ede06d851e97672edc5d949e393c65a225dbc2e505be44725dad6fd18d52ece87d82eb221504c609882c0972f1e7c9a04b8fa02226ca5c0ca3d027a28925bfc79f2c1911461f585dd08a12df615296f896f703bc3bcc9130ef1240611189008473240411c4b6f849a01025b3c01716cb52ec2979510948f291c7fe4b5d8c7e0dc41bd84d116cd2d660778456969b0bb48e343c1878240d259dc39d05812cde1338ab683a300a407781d0940b28145414b3183de238a58fd129161b54748034b0b9f1606548934b0985ae45ca26fc80709bd267e0209123048e267a043c08700812c1e1d9871095872b0c1b88aa9261e2d62581c63d16032ebc5f682a3149d049e58f8126958b) (ReplayFast.packedGroup 6 0x3ef4080934d005a436c05e8189190603d49e0971481eb44ac080802d01ea01e20d3c2791f7a016489591fb009e00b486d81012b0e558a05ec0bd04f23ef208dc121085247b205ec0bd2256091c7a8823b212a01648fd8273017300b408080b321b63124ab19593017102f602082731ea202f48ba812903fa09e47de803500b247ec86d8c492256040405c87350e6e490c3c99563212a046c14294530959046e89590db24b6040401a8261055614749e08e2101eb01441f991e8817b09e47de805904e644ac86d8c49008207ec01a91fb1ea2040405c87352486558c84a83ad246647d463691e880b3361c1248ce912c2004c00b802b0be202f47a88fbd00b209cc89590db1892040405c8735248603d48ba8b65212a2edc67640f5817a03d416d91fe81eb09244b080bd00b2085424e80f52676180421c40f587160cfa02cc24912c202f410a85f119d2005c2aa91c5023603d4895805905aa45d208dc9b1238903d61248961050102f66c3824912c202f477385f119d200ac0098f2101ea09cc78880912992015439a850f24b60984142939b13a903d66c380bd1e9226d41248961050202f46c38f210be233a400b811a80b31adca388059034e03d208dcf49093a069c16a8f2928e2016407ac26506b6519449a968e817b33a400b82490aaa03d4a5a80bd0d6e51c402c9465067d02f66748013002e092407a8b6507f200ac4b08d87081a09cc05e854d02363df47c9858f0ae9046e6c3824912c233a4009802b07f2103413980bd0a9a03d400b805f0be2046ca8090b6823709242aa896104e60ffc08d8b02881b0fe46748013002e092407a8b6528c2258420691e11f6a2fccad1911a881b09244b08ce90026005c07a8b6507f217c4015840c8aeb0ffc7e3440d85d651847e8915502020c3ea8780be81eb03d41248ce9002a25841ff830f0fc24cea187c9af24d6182c2e8892281eb0fe41248ce90056004c4b085551b0e1b8c07a8273017a0c3ca30857512090c3e054932281eb09244b083f90dc633a400985550502180c2f6830f27364c8c07a87d707fe1032371cf9d05b63f42301c3f928c2241408093ef106a0b548f045f183120924674802b002e004c4b085551b0e0fe4371860304e602f424e8865121e4e6c99185d726be0ffc42b8c71038e5a842f8490f92c2361c4878ee71f263e0c7be8fc31eee2edc3bb873100f20ffc690490f832a3d7c90190e3229a45fc0fd80910202318a05ecf651fa247fc90390e922aa040402880bd214a561c5db460387fe361c12489610c0634b448746e3849215543718d2926451b8e5e0824912c21b8c139890f07fe34b608d8d212bd534a631980a88dc72f0412489610dc644ac7c990b70a9a02441d583ff22891b8e1248961050218cc2aa83ff02361b8c581c0a91605348608081091f8d2c0e2cd8bbb17560e6c1d981d48dc71b8cb508297067e263c1c58b02978309244b08d871ea23b9c30182731e423c441ff8bc11eb5243e88d81931f25180e99a8f48817b4e6c14280bc8c03180c300884890cb51c41c280588d6f103c31280592d4e51c435b86b30346243c43244ad895a47a2676c3f923d12ede02885692ac127e613a90e087a750143e487330f7e490c2b0804f2a6e540c1e99491176e01e237ec6fd032e06547d946fd93f2475a318c03519d9103621980af0dfa10343184ced805e00f476f4cc1998210e25f9c5470a9a471252cc46d28b9259e0c98dc09063040c01687330e7a01dc0058830923717e4aab4097878a025a360c03b005e3bd2145c5cd0515124e47886c083171b8c21584931cfd0496048854907560f0c2d2818f031600b4ab8955710b2259c37c87bf01f6496c9df85cd0bfe21040dc8125009a388246ac45919d9000e2a6800287db1524946401f803e0fb225ac52f0969103e374840e8ebf0a3c46a46e78ebe246a246c1df0919017e373805e92a30f1c5f948d1838e25421e7c53f079d13be4688256826704cc27743ed80260fb225ac527096922dea7c88b693eb0d9c52c47d784061f5a3eac9f5017513a627480d50fa934767b4951d1f45346e9f68026899b165c2664ccb99962f441ba8b429a2f0c6c19c4d139e3e040c8a14d0f9a1e41342a190349a1f15142a891ee9a1b00d41ec87c90e9a015400781429a1704042a18c8c9a0f002ca8f4c8d94f6547a453c549114d315e0288870989f15142f9925d1c010b36166883496bb040ca924065839a0c5c0324995a7360d2a41cc8391919226e26b889a912b41a40278f1689ff225427f8c5690eb17d429f8994859721d488282cb21e521d64d68b5d1626313c1978e6483db0ccc0f688748687445c879834321650bee3df924305f532b62a480268bb7176c6564d05a2d61a848b34d0188c64c3a66fc03319bd33fe5bb8b7d145d2b9e13c8ae699fb0e7c1d0839b1c1a3b046e04cfb867a0e741cf83a10736299467d82871b5a364c6d485f50562311414f951699f70e7c1cd83a114ca0cf466b82b11986381c701853f0bea574266bc39d07420e6c60292211801275e66b8ec293771694abd484393ae46448c586a1231d19fe9299502856f19fc15b89ba8dbb099c14786e91086082c36e4cf9a0e641747b9805320d533d687782db2259183e06a860e99e733cc77790212036367c7eb4cf399a254747978c9320f933b60c093008d53)))) (q (q (ReplayFast.packedGroup 6 0x1e4c45647798a0212844258779092e1fca3bcc8ad00725c3a280c50107fe0fcc2008e6d1c9e399c66988ef1b8d14063de83f3094200e428087791d1114062a6850100724b543df87c50f96201ca6c8e77084e5c4474047bd87e600e41ff84011d0a3b1467592d525261c5a3d9c7bf0cb20f923c9c4f709ea58ac4624779a6d21d5e94994d889433b446f584a10fe21d5c1fb8cf68eaf1fc42508e7319be1d5a250ce8d1ce6128467b87f10ef21efc3e594d908063b2a3bcc03d25a9128627d84f900a20f943e587bf094239ca3abc3f51d951c5e27d84f92e0d1bbe377856b1282067c1fc87168e6f152453d96788e2f1c5ca8e919b232646542a5872b80a227da377c3f5128234740cf81010dde1c5e80d901d2b36408a377d51d2336464c2a58c56833f3cbca8e8eee82f305e40cf41e783ce595469e44fd83b613f2371c3f9074210141a5440f89ae103a36fc31d25f51ade2a5938f04111a36a01857d092519fe11794828c8304044364607940e095a301c6892a9d178e01e9038823304642f146018232321a098c1190261113e08c844e8be3046440445ad823216b22d8c1190c8115d608c8848822b046408a430582320c1217ac11905e9027e08c809e84bf046412f41d5823207520d1c1190345068608c81a0839f046412e80572532073c375451da68e004c4ca41df87e610ba0cdc4d703be4f8495e819a8a1f01440134313859e20d207bc1190626008c07b44f194e24c9a26ac01509a9103e406875710161e94207819a89ab008c59b4019920200620c6c4d7031912b61998dc48897388418f440fa7424f62187c30f035d10360558778875f357c5cc43ad832a3432101c203132504e611d8139042109b648b822704d90e862ea945d12a90e7e62793f32bad0e765e3931a87371524a8c812086bb496c921925e857f116429d82710d1a0afa1adc23f26450cf61328ac4866b0a949f1432789aa19e43d9884725f909b6136826b13010c3e132835d038e217a179c5610cfd09461118ab6842b440c17291468383152c2a29150834f0a8c06d80e8833b024c2d187bc82ef07745298aaa82330464a62840c823353140d3811901663b240ce81770afe1bbc36f839f07420e6c13c860714ca103c19e8e0d05e637ca0d3c11901663b240ce817704ba09e420781c08233531408c8087034d07061cf839b1c1a390c2fa8c32834f0e841ce81a729ce070437786df02ee15fc30394c5073e0e6c13984371d8233f471385f52cea17642788126838353140e041a7834e09fa0e0c1770afe0cf410982510231069e0d38119010e069c0e0839b02ee0cf42b0839f07423b047138d970bea336a0e0c1770afe1bbc36f8606823305dc2bf833d04260e841cd8255069604645d541a782ee085466e81a7196e337c6d641a799ba1bbc36f81770afe181c19e82870ac208542a183c3073a0e7c1d0839b0232335c53282b1034e32ac6778cc32a6249a20d3c6ef0dbe05dc2bf8607042a0cf4ac48101033a33ea0bbc215034e0d6c0e0830f1b5205dc69180391d86275c1d781a706b60704187839d1c7e0e6c0d78215034e0d6c0e0830f1b523b0c2a483a1073a539c74c81771a46024c0c48054861f0c9c1878177816605da187c44b061e0a0c19a8e0d075a37cca9082e51c91112e1d0839d29ce0c3c1ce83a1073610cc23b844b125e049c1b883770bb2162c600444b873a0e6c22481ae864f0a04059819d1d92033c22541c186b6069c6ee8d91095a07042568dbb197a057419344ad866a31fc7644327867a32f40278215195a378a0e0c32701aa0702193c32712ce05dc68143279b760e841ce94e71b9a08541938ec91a7215446524327873e0e6c125832686b709640d3827d04b2069c25683351c7e0d6c059819d05aa380a256c259034e0d6c059819d081e38341678df2881f0b7c16a8dee881b0e7c1cd94e086b70a040d3c215067a084c0d3835b081a155419a8279061e09cc2078c8126f60d2a225c3351b260eb46cb440f866a0e7c1d0839b1a823b046848d971c4e04f4029440d9d9202cc1ce83a104fe539c1ff8432875b0cf41cf83a107360bcc5328c8117622e74520435b834e0d6ca908de905da0b9469c83351b750d6e6db835b05ae34e21adcdb7066a0b3c6dd433584920cd2187c0870231069e10a8ddd034e0c3ca8e8d60861f00e419e839d073609cc7618da90a920c043c0925b0e7620b4a6494b91ac9069e5738d22826715c447a40bd86f602fa05ccf930206451203cc079017202f48e282d5136245d408dd4b1002e51c203cc0bd238a0bac03c80b9017a47fcb0f92e7067e192424e946481eb3164140407980f247b42d880af017209d405e91c500b207fc17582d51362587c8ba94b10c4a127429d8013002e2c4424c813316ca103c45585c3089615f203cc0b904ea3ef40208f51005a0164895810101ea1cdc395879300f2013c028909523d2514c14282ab07e64f0207acfbd01260f5a05cc0b921b603d41238f51005e08ec84a804f017a471413a8fbd0e2e0c3a05cc0f5048e3d4402c91fb047642542b0804f225602f48e28259050e558ca1087752782490409091ed084e47e40cb80b908523ef207ac05923f608ec84a82471ea244ac08081091f7a47c413a90db050e558c3ba9241023502f613980bd19ba3d4205ec059034e4254895823b04f2) (ReplayFast.packedGroup 6 0x54248974601859e43c210ac2472206091c10a80a100920b7c88940cf819e326a2f6d30f18811776965867d1049176e016853f18d10eee32686750c6a1bdc209956e848b00742f682450776170c7fb8eef20360fe41ff901d12220144084948e877700742f68245033e547487e83f907fe464c488872b0a96466a030c0610775174e092805287a70f4c36245c3807a00ecad545b9832a3e32271c2e509c60b3c8a380a121e1142e430850a859b0b8c16640a7a8ba029a207ca49144e293c521840f12ed16b63788aed0cba2c5a1afc37906bd16a647791b8890b1e3c24245878bea5334289888a8a9f21fca65811c889b0efc1dc81bf089914d629a82e1132d14d69628eee8a3f571c524450f83d2076c559450d8bf617e47e64479a67e154c38589da889b09cc14a43e59ed60b5c7cc431191fa2602185c92d0c9102e669080b8860b14d444d8a9509a62a6a0e1cffb1dd6143c7fe411996fa5c0a08acbab04ca09f207cc0f9166a0dbc5dc40f986ea293207bc9731411031601182b904e1027e3b8928e8093012407b86252b9a081404f80f9018a045207cc6b901ee012404f827904ba03e408c841106160c44330959f0a9e021c95b888319e5046635c86bb00921ad407b809f04f2191c0438625040a244c47d81c3060e04641298407067e0c1495941198dd2097408c842e8387021cb2686e904ba0c640e192b8813f027c35d843881ef0e14a65409f88f2012635d8049086e1894ae686b90d6a32a404f94cb058a1e641a98023089a109429681d2813f012435d843908ee32a421b86252b9a1ae44978499013e170c1c282c7004610941c581f311fa03da168c41d0e8108d6a2f832d140101261c2804882a700c435b409f8d721ad410281c306220f92024c09f0c4a0b1c286842904ee0b0c0a9801d0d721ad4102851f05a208d418c864700910b46286862508520b0c35c86b5040a176c16886ea8a3f14344978625058e11b41c582c302a60074ae686b90d6a081430089030a3d08d60e18234813f14344978625058e0e2c16181530d7609e4ae685870b52088400e81f308da027a2d4c4290dda094a2c3c92f0c4a0b1c2868429071609dc1618153003a573435c86b5040a154c0ea80490a7610442ed89130a3f07cc04f450d8c4a0b1c1c5827700461aecb1082c304f21ae435a842f13561434208860106220a5c2a78bab0a23220c4a0450d8c4a0b1c35d842f2c42008c10285a91cfe17743754501aa3a402227dd04f05c246aa27cc25d00ae174a1e9c285023e23ea002c00507a50496002812489ef001434c44f5800a147a26dc0051c991366002885a837300140dc44a1800a1c9224dc0050eb9121e00286d4890b00144334471800a208221ac005103d104e002881a88231ae435a81a287cb16b437543e3807600f47fd411d93ea047217bc2ed200108ce0fa830703e105562eb815504660d2a0dbc55f20d906b67e285f51f8d019603286c5026500362a9825f0a75001600683f9000a126c3d68e4f1d1206b46a782791c660f8c1f241ad800a0bdc0db80051c9e5c2c6b9400d800a003472781ad000a00342088d4e836f126473e400d801a0fcc456400d836e0fcc44c81ad001a22320d6c1ad093609e4209888f05be10d2209c1ad093609e400283f31c660b7c70b43e38d4e14020dbc005036e33641f988a4836f00141fd84010f5906b617b849b04f2011431986d3035a06dc364831d21b216e413a83e319d632fc6668413196632e467884990ac21d243c88823105a14fc2d285f519c2334ca7f85870b7604ac01e95fb06f2050a1f1c47109360bdc02285b909320f8c6c484851b050f8e01784871d8a3ac4b84871f07c5121e2428b9f1ba91216b85940488e3126c17b8275008a16e47338d791b8e368443a8e6c883314fcae8441389360bdc02285b904ea32cc65f8cb906ba33c2208d55d1d090f962168e8087c71f1496a400d8a8600cc1ec87c90ede0f82002c00507c6003424d83e508523a4a1f2c00507c6397475a84fb09f21524208841324c21eca1f1c49905ed0036456800d080a106444c400d915a229401987170f961efc1ec854910950016b8487ef0f9a001445694d909b2399a002c4fb09ee13e41f18487090a001400643e389f613e43f7871f0f9a1f141f183e50a1a1962006c00d0a2211c41f2449b8f9e11b417b87790fe6126c2508757007213dc27a8891032a136c40388ba8ef312843ab97090e3e1f141ea884a8eaf22b423687ce8d4b49cca6944d98e2e100c66944a191121364250450189ee13d401e85492cb1136626c8d150832344226cc3f3111112861ff8d2488331d5ca9a42f78f26140417b80330fee1de421484191d7a1ef474a4419894215341ec87c5100e1efc93084f709ea1fc426c8e9d0d4a106472282771b5d14063c987790a02200c25042f78f261de428084a105ee200e6888e6d1cc2200c2148e5485ef0bdc40487931d7a1de401e87bd10092026250803d0fe233c4200877885ef12842a687930a0234ac68f82f72e2120162148e948fe315343f847f7894215342808d2b1a3e1fc640297108f7b55f420847938ef21404250842d084e34ac6888d19082249843df927c8ef322b428088890ef21284425927d0f7e4984208842b0fed1de6250884b112222b4b8888070f8a49f2280c4a10a02212c3bc88910d42)) (q (ReplayFast.packedGroup 6 0x502032cbab028100461ff849d080a2f1c02b85530c6615fc208852f0a661894322804b0bca10bc21c8699077a10240528445084a06143118065063a0cfc00885c501961654336840f10a6204c3f284790eba03f4084844718ca2f4a3aec5c70eba3bcc3d6c2d71e4d1d7601e951d13963ba223cc3e3127254743ae40658a5e0d2c0aa80648823154c208864880cb12cc0324411893a10e44b0855308f24adcb1b856d082209f223ccbc700ae11e237ac3ff0b261bd2058c34b254a09dc058479382ba3d323c7c4ab19811de61e5827e827704ec392436b83d20daa3b8d1eb2456423a3aed0091fca272c7fd475985da56fa381ca271492135c527448d891a26cc43b46dd88c24b6a366c57f063a090c0a088fd18d629f45c18a8e8cfb07bca1a42a185420bd2315c703065a507a300cacb17ca18ac5f686010cf9033626880cc8cfb2cfc33e80cb179a18ac5f68bc7149657f45ee467d83de19f44718bbe8cfb032c3158bed0c7a2f945e38a4b03d219ec1b8941909a213a45f0466f8eb21ebc65a86cd272518ae49797148c035a5c06545dd927a3c7a2e8cf59020206b208cc11919fd15d62e587052875046608c945a89f3488c602829f14e905eea2e817a8977486425d8974878f1b744ba43bd8b321b8c4d7926a85430b041e38130821711dc150827d1aee0a0c0ff825d00ae166419f833b0e1e0ef442b81bb2d26042c46342a183fe1664674855512c2005423b85990541113629982bb04e10a86b508281067e0cec38783bd10ae06ec2e8969309f20aecb3d41ff815202c605885d70aea16644d740b184ba015c150408794e623941519380810301040408279048e08f41db83b9037a1b64b5c8087080207fa043c08104f2091c1db81bd07721b64b5c823d010e09d46c380b10c5507fe8d685dd028102c63009081221646dc8ce922724f102060438d87008618ac20083fb0082091c040823d041a02c40ff827306fa1dc43bc8601089a19bc061875d2bc119be17a83128c031b6c14b95e1104a1d720ffc67d07720a0436b89fd12b210ca058c62b1b0e1004020824725f6083411e8087008602c41db83b9037a1b6430040b1890207fc139837d01621dc49428409093e133c3bc878f065e04f4490866e8f1f0184362841d13011de6907814121421c5c86f4771a36e46747d790c9235a17cc4e6475d8be6454a188c97504ce0c42315c75d20b60e748528405080247fc90a9211007a18ac8aa475daa3a47fa3abc321144104e609c801316cd1036206898c85b34d54a3342cd85b20b34add45398a72278a3a4c7490cce05747b0474982ba3d9208fc285023e240c2084743865e032a13dc0d504f51d0622d874108b626e423189d08e8326e44864335866a57c49c947258c32511c144471f88da050238bc5a5299a0d744164601ad720102085c2bb02161802068c0d115bd1bc61218d168dd30b5449346c98d9245a436ac2eb10691b2616a8a668d8b107c4ae403f806600fc7754329865226720d3c463034d0e862cc83a08d7f152c94542518026094235cc0331bb1025e0fc80968ce300e4453453985be32c21adc55506b5007e00e801e896b14e425a43c784ba0f1a337cb9914762e5496c880b0ff62db49d18b90891716c429d42cb86ce0b2a102c5430915072610281c88c17284c617438f8ce20e3a2f8cb15054a2bf2218c41b091e19bc5bd80d3086107360de81cd0be1032e5f380cb0d890a8623b870b0d7e182c32288d681974e145e780cb0da624bc364929e81971ae49c28beb179e5b841508bad0082032a364c6c9179d1b4e22d89b88d732b3423b89b90d711b261bb8bee8d8b2b3435cc13d16811ad61c489328d332584304465da11e043c8f24659829e4b6231ad5dd06560cb459441c38c6a54740e146359ff63c64895911f0a9623b230bcc5f054a3212300c59111650b3616682d8806f180401f80371f7118064f79034806b00f401d80351ed507562aa81d50b350f1e2eb85d52c2d0eee1dd876482df0f1c0b745c79df654747a8434f8cf60ac41b8834e8b731b6cb6742f78ea218fc561813d06de0dec57d42158e860b84167900c833b123c450416f805a14fc0ce414182820bdc10a8f1d224605bc8a1823f049241bc4e4910285ef085478e85b902ba440c17b81410c2e0cfc8a382db21e20bac2e392848b73050417b8499042a3c7401791470b721f24399816f22860fe430045b9a6d2448a271c55718b10bde10a8f1d227e0bdc8a3849d22464504017812b0282155c31a910302ba138c557814318b216e2271c2151e3a18d4881815d028205bc8a19123047e138a31ac21505ee451c0a0816f2286092430b42f785ee18cc10a816f0cba450a30bc55718b2570a300c6351e3908564cf91030c02221c32c9147042a52ca26cc55d09b1138ea48906e82df448c78e857f080e501427187c324fe185c3198985280a1f2439987bf0fda490c18e803307860abc51a869920de44fc0fc8661009e54dc095927729c65984389807b01b607840b74699835228d4178950320dd185e8918543228e127434c861722251a668a095c304ea45144dd90b089c7440c30082e505be451c889804909c519864e194048cbb451c89f865905ee04ac2028f1d224600f41e1855504920fe462c912f1f1a49f402887bf1c4242c417582732225196617291028c6b) (q (ReplayFast.packedGroup 6 0x50438b908e819f01d404ad03505c2465203ac141278247c403a91ef019e02541d180fd048e08ec1998f4d211e04e486b82751f7204045108a9d14d64c3c54b4139a9fe0d743c840fd8282465409c80fd1e9a04042088fb881fb46540678141116a0cf41dc83b701fa209209cd2fb1b8a46540678a9f14722a5c16f95e9237e0df453a409580ea05049e091f123de033c04a91bf04f209cc7dc90d70272465419e8f4d02022a0c1958d408273091c11d8f4d061e423a04ac075028247bc8f8853f27820b7c8ca824704763d34847802f012a09d486b835d0b4a0a1c4168c1106ee16ea04acf4d23de47c429f93c11f72040428c4075862a0502009c141012a103404a8013019e01d40a0898f05ba00348f98f4d175618f4580838b1b8a04e427942dd812a0102009c013026700340544013880a465400691f3002615541a44013801a4b341a5809500ea4e6c00d8013096604cc9818571232a3d348f285e523e2033c02b82dd0a7616742de830110650b768f8809500ea113486b93470b4a227481a4095a752025416e919505d20be412583a120690be604a814105ba46549e0863485bb0ba48f28141048e093412093c123de343ca00882324860be432e409585d247940a082dd232a091c12693c1206a02548f742dd85d201d416e833d07810b7618e82e900ea033c0a091bf07720edc41286d9037a5ae416e9034867b050445a824b04f209cc84791f123de3ee410c90d686031cc421f42e9880e0ba41249195001a0b948f942e9a3e247947a68051028240d42a582e9020221c2174d1f1206a152c0a08f4d006208243b39243080e47947dc82e904ee435c5db908f001a090c1c7919485d340d420391bf001a0ba203ac141050a0cf403a91f106020924123823b23de4f047a68419211d0c0618080411e990c060a0840d067a01d409cc00d23e625847dc91f105b60bac8b791bf027209cc18090d680eb0cf4067814100ea10c47dc84471e9a04048ca8793141d111e03a833d0282010c9a3840c88634654208c279081f0b7c8df440d8c120c5203ad195067a517414291e50282082c106840d047e092c84784d51e9a013caa587770eea1cc4920879500ea09d455b82950c5a0a5c3b881c7031501d60a08fb9258e040403a832b054d10368f28285067a47bc2af8141080e08f4847954b2486208c94391f0867b0cf481a828523ca05048f8854b078246542068c89049a423c8f793c12bf110368f28f4d080e50f412187672bee423a1e0c2e120690cf681a833d232a010420383a1801a0e3e17191f286930b8c81a433d867e0a148f28141206a01047a691f10a9650f43b392432a961da438c969927ce22fc8f7800d211e4c8caa383c0862b4f04300430f82022422180d08f009e00b40a08101060257fc3c042cb92e21f8c96c42c9835e0cf40d9423581b60a8c4a5423185ca08c210acf8b1f7617d47de41c591b601520bfc4f91802162c27c8c4482ef09943f3415598ba0b5436a40f581ea09f208ac349052d03f636c96c681df11b420640c984920cfa052c033123500465478c6b188e29f2006c553001a02941248bc700ae0fe41ff801100da14cc312823f062a296424c820b019212742188439137203bc13a827908ae4b9c36d80c305960ee4a1940c9978e015c00683ff00220fe42a9864500d902961ff89b9014902c63df85a5012d029600680a50486154c5e380570b320fe41ff801100da187c312853326122964202849912fe03bc378831b0192115c24e890b018616e43228a0302820df44d68b13060a20e423180ad827a23a2052c553178e015c00683f907fe0044036862514b2101424c80a512fe03bc6e280c908ae12740618a0312822f0c4d640a58aa62f1c02b800d07f20ffc008806d0c4a4c2452c8405093225fc077879b08ae2b9464a406d85a21332008c40507fe00342cc8bc700ae18cc2bf806d016203540bb801101fa133499f859d0d2e02b436086cd014a13ea07ec0110162035406980c700da0ffc0068599178e015c312861f0de21e6c57280a31221004605880d3018e10141ff8499001a0fe45e38057047e0044299862101fa12742178425134e1322008c00d047e02c406a806d00220ffc2cc8bc70aa618cc31680a30592050207ec5330c42127425e842e81630ffcae140ad846a517c50089910cda59c462d406d80220034036838b1b8a092413e406d801a00442c9840507fe12642cc83f9178e015c2a98649093a51b43108439085e26e406380d3084a111425c81c5038e05fc036891504a2090c1ad80a3122220940a040a58d6e55c481a40a3932204f40304011893a10141ff8499001a0fe45e380570aa61bd421c842f0a66188431280a304ee266421284c901a607140e396350159003624c83f907fe00445e38553001a127495b963700964c8c5ad856d085e10e4057827504ee02c406980fd014a10941c7817f272d03f60539465022a0cfc28840b1a67600362c883ff002210145e3805701fa14cc312861f01620d2c0aa86e30266003445f870b093a10bc21c80af04ea09dc307830f042902c624e83f907fe02c41d080fd0c4a0044217843904ee07fc4cc40b181fa14cc31283f907fe0044202849d085e10e4058841b014e1754468882e816309dc058899881fb16441ff80110aa64c7424e842e814b10944578bab0136) (ReplayFast.packedGroup 6 0x204491c82d886bb20749ef43538bce0d4a04ac0950e6905be0fc816e86a716d41dd4337a00e3f4c8048ffb05c717cc6ec42cd86ba0b8c8c68cdd1e8e47741c78120850f1e3c26e4121866e3ecc21491c306a6434488c82e3231a477401e92d50f8649fc3df925b0a92472c19b82cd0242477c14390892a3a1a7c81542e3878247748e182e30dfa3ecc17291df074e128c1d043a7866e05741d343c1a3860b8c7d991dd2b2e1cf41718fb3066e109c8e5809322320f5c1d3c4011e8d0b8e1d38337085a475c8ee91c3007a4b543df92610852472c05982e323be09d48688151074312648ea438fa232040439b91c2866f470c19b8043a3ba0e840208ba12386152402190d12cba4a2a021d1190c122e841d0823d041a010c1c7918d239e2f1c22c82751f6610cc1e58107015e26043ab8a6a8743473c8e18549071e46347a388590f921e5c88c8ba102120ab41959498871f47741d08fb3238600f41c743a1a3ba0e848ef90d91e8e470c2a494fb0f921cf48e78831027a54fa1d0d1c305da40ac1d082e5231a091c3048ba10c010e861d082e523190e861e0807723aa3d1c2a683a10166125c21c43c185da40aa1d3c2e120550e3e13a8ba11396434203bc38f00ee3d1c1728cdd23190e3e2a691c280ef470c172918d00ee0e841c7810122310e868e182e3239e0b6c8b487532112163c88c438fa4fa1f2439e813d017d01de09591c305ca463493e87bf0f921ccc3a6802f079218cc0a186c90ea642240fc804f0e2601dc05a82e3239e042488c435da05654748e1435384ea0cdea8e902a85c73ecc2a6927d0f8649fc166c42d0852475c8e5952723b9085e8158531204d00de0228ce88057001ca8e8609275200ac10b904e8057182400680070bca0b3401586a3007a2772015c0370c121794814802b04ea00f44e590ce859b18242f29051005609d401e89cb21bd085e34c802a835b1a9c4ee40378c1217941718037042e251c00681ad209e412c77a9051249e237441987c726d2001a10bc0072a3a001c13b82e30bca413c4a68fec806f06b41718609042e00dc006827f0866539c1a980a90599085e1718007209e251c13b842b042e3fb2171c60904f200aa10bc5a50bca10cc13c846f1de906b6a8e8006806f00dc0158608806f506c30483f90ef209fc13388bf28ba183c32a402b806e361c00081ad15ae0164674802b000e1794aab85a50282042c139906319c63c320d6c03701cf361c2cc851c806f00dc00a802b000e22fc2cc85e50192220c8d586e301ce555a01bc599268d00067dc80011eda154401b87228003000477082171f8a3ee40a08cdf1f8d000617182471f4e08f40a0821700024ea40d686352bc22ca46e2848101421af2171c2e3042f085c1ae800d1f9233a400b824905d60b6c7d88f9b05820df419b42178aaa0d741ee8ee1071e3de4027800d1f9233a4015800105e20bac7d8827302823e041438783042d0e3e1ae800d1f921d4c16d8f9a86bb0d740068fc886bb0d746c38ee086bb3ee47d38bbd07f23efa000c439071e12741ae800107423e9c35e815d04963b821d0cfb9048e092411d8ee11f8a05045cf8f78871f0d747dc80411dc205747d3833b05e212747e4838f1f361d4c7bc86611f8a0fe47df85e924f90e3e16d8fc885c7050430481ad0c0100061d08001001a0b8c86c838e85c700040068fc507423ee47d382e3073a3de42b092f91046490c1fd8fbf0642043a171c001001a3f147b68fb9006e150c1d082091f7200347e287690e3252f41d34001874210141d0800119ba0e3a000cfc51f723f242a683a11f4e0b8c7b6839d1ef2197c411882924861f1c1ec832100020872171c2e31f910e9e1fd8fbe87430d741d08fc907820f347e28fb924fa0b6c3e08f9b0e320e9c3a98f78879b0f0412480ca87833b840ae8fa687433ee40068fc50a863b8401983d90f821c640a08fc5035a15da1c7c0371eda3f1464483cd1ef10d767b6951d1f710d262af856121190cf62b2903e84d753a41c84149898a09fc1359514828f051c0a48720865358644754311841608341108310862b05940dc430fab7a2034423880f109e0cbc1b8863d0d5617d46534301a61e042419442f98ca610d2174c52f0ae251e216ec13d16690aae56a813d1691086638885b082d70b947a9413987aa216476d40fd89565a042e784d31685031606289a8819f46bc88285f5236102562d1855f078a14fc3b28051078a4984389848302d6105a03ac68b097100c62fa8600802756bc0a0400780260fe430481412782001c7dc807523de00c48f7853f23e100c63008285028200c481a80cf232a025413991f121ae1df410c8101211e08f47a64095881e4652018c28518ea59043b5876907461e5438c82ab2b021624080908f0ab23d341108ebb18664652003c075050a47bc0a091f12782025430080fd04ea40d40188241211e158494388231056490c3b78007102900c607e8277237e09d481a807504ca47bc0a093c123e214fc1428f4d006250f476387690e3216241d185130bb2250a07ed1ef028201d49e08601012a47c429f828521ae033c81a877f0d7d033e123823b1e9a57448474095a32a104404a407580ea033c8df82e72069033e03a9035019e10cc13f94e7123a04e2067c075206a47c400980cf01fa14a409cc2d722dd03f613b90d723de))))) (q (q (q (ReplayFast.packedGroup 6 0xb0c00e954288eb04c414882f4882f57cc25e43bd8b160a9459a43a1925e2eba126c6230c02032c12682a507420d3449782dd827a162a126c883067e188c02086010b0e09341de85f9082e46a479b82dd020203547d5441787fe15ac4b08910877b3ce48da810907fe46aa126c58711060cfc0658623008218042bf85f52bb63ce416e8101049a24bc7d69023069a316431e855723710e860f183930bea217216ec45b11060b74152858b06ea1a52126c6010bea0cfc441951d2335077606a84770c020774151858b027a12ca0eec4770c02077421483ff171a00cc126921324164154a0282750f7e5694871424d8bea4824829839b13f10776a8e83ff1719071e30986fd005505ce04984d10d4a105a070cd77018e038413f40b18b3216ec058824309aa268c14b85970c5a0a540e3824904fe09f406987a90316196c06a8367049a0c74142857f07fe170c1d086f30b36198461b81dd02e50e860038245aa3a413c7f6839b208902c600683f9080a0ffc2cc85bb12ea268c2cb8475048a23f426a862d0c220e8479991952356431c8cf92cd20fe02c442c43a18c1e028a122c5990b7625d423a840506b6088c37780c701a60914014438f8732036c24d4381877a18221a9c35310aa1fe440b84570e6e111c26e83a10e02194c33583a103ca597c2678633093e11f41c0838e86a7115c39b83670f7615c41a987ff074115c63d18457088e15c4b0684dc8ae30df415885708e6f0c8c2234735851a21ca346c8ab0d1907060e095ee875f1404895431196be2e6c1d78b6a80cb2f1c032405780ae0c4203ac05700e901b602b806c82ff2f1c0bf4011978e0042164cbc70591028e5e380a2891b2f1c2464703978e1c0a043cbc7010d122e02b848a8e472f1c3a044bb80ae12ea168c05705a10c165e383048a3f2f1c28f468d80ae1a32136c05704d903be02b80ee899b015c266449380ae124a390c05710d1060602b818082332f1c08c434d978e0d32385cbc715fd0c6e02b831a8dfb2f1c64746e7978e1b9a221cbc7088518165e386048deb2f1c4f6436d978e0db2379cbc71401074602b81d08973015c25c46f1978e2e02375cbc710491b8e5e38a308db32f1c5da4127978e049a366cbc713bd1b0602b889281d72f1c07546bd978e2c0235bcbc72b2901865e3806087fb2f1c1fe41b3978e06ca339cbc70ce51aae5e389b28157015c05546a1978e262234acbc70d291a7602b86ea86cb015c1b2468b978e24a2330cbc71321197e02b8980888b015c222465d80ae1bca04dcbc7013507765e381dc8cab2f1cb704623978e508a310cbc71171184e5e38baa8bd32f1c53245d9978e5bda2eacbc71509173e5e38a7c8b7b2f1c6a045bb978e2a3a2dccbc718d516c65e38a6c8b372f1ca2f459580ae23c20f9cbc703e516465e38a208053015c014458f978e28fa2c5cbc7144d161e5e38a448af32f1c53b4571978e29e22accbc71485154e5e38a148a77015c29d4551978e296a2a5cbc7145114be5e38a508a3b2f1c5314511978e295227dcbc714b913e65e38a8889cb2f1c52b44dd978e2892264cbc7153113165e38a8c897f2f1c54144bd978e2922259cbc7141d12965e38a1089472f1c5304483978e287a23ccbc7143511be5e38a2288b32f1c5274457978e29ba223cbc7154110fe5e38a2e886b2f1c51c4431978e28b220ccbc7141910465e38a2a881f2f1c51d440d978e28da1eecbc715390f365e38a9e87932f1c52f43c1978e285a1ddcbc714650e9e5e38a3c87432f1c54d438f978e2a421a9cbc7150d0c565e38a1c80af2f1c02b427b89ca09ea07ec0fd17c6173c5ef42878aaa166a0a1c395062904160fe88d881c700f40a1874b0f8a54d496a915080073cf41c78edd1e920f543e1927f00060e8416685871e2d014e1ea87bf0072150c1e181fb13962bc42c0835280070e3c76e8f4907aa1f1c029849d092e3d2c7a18613074e3d24a8e8ef107420b342a183c300060b6c79287531e0207e42b087610b460eea029c38f1dba3d247a280e309323b8c7a580530d420a1c78440e39e8a0e3c76e8f4907aa1f0c93f83a1059a3d0c0718f4b1e2e17d446e40e39e8a0e3c76e83a71e920f5418e83a1059a18cc77184a31e2e1f0c93f87c90e7a1efc3f685f5299a21b42df851b020a1bdc0af80e2874f0e3c76e803907420b3479683c10cce3d2c24e83a709323b8c3e48f4302561d3465043c1871e3b7401c83a1059a150c78b83c11e920f54aab87390f810f061d082cd0bea3d221ddc4271e7d0e9e1d082cd0a860e3ca7d8edc871f0e3c7788f4907420b3413a8f171e1217d44a68f3c87430ffc001418f8a2614da001c003059a3d2479e803d1e824b543e1927f0be614dc28994cd1e2d000e0068f3d007a0e9c1d0842b1e7a00f47a58f491e8249f41d084090f921cf41d384cf19923b7478b85790bf2306c05f9557011e02340c785a10776126c40088510006125c7a143bb9e923d2c7a08f3d24fa1f0c93f83a7007a1efc1d08f170bf216fc34e95570b42167c76e85791836023c20487ed099e332424b8f4329c649dc25284bf0ffa11c21d0cf491e823cf41d08f3e874f3cf47a48f41071e3bc401e84391e2e17e44e582751e110e8646f8f16871f547479e43098be6272a12ec3c31b55073e275847704ba015c184934d0b2212cc0e742d9ab7a) (ReplayFast.packedGroup 6 0x10411e824b20fa1c5c8cc40bd800e09d41ce90fd233617e47d1810720fa09cc8c38041049646642b092871052209c39d927f017a16fa023c40100633ce40cf81ad008e07dc018819f1e5e152476d83d503261f243e180551e2a1cf493f80931d4a0adc7988f33081605e2018c34b05de3cec006803085df067c1758003035a09cc02341ad833e06b4177800d05f106b60cf81ad05f33cec1758279000506b60cf8f2f007a0be413c8f351e2a000c15b81ac85f33cbc21582f9085a3cca17cc00d1e6e17ccb318f3085df0d2c018cf371e2a095401841f784e6000a023cf2f1db63c1c2a48047277e1e043e38138808f0bbc79d800d1e6e3b6c7838f2f03ee011c33841f79e0e3b6c79785a5007207dcaab42ef9db63c1c04885a51e5e49f44e78c1b0f7e496c0fb93be856f17942fa835b1e6d05e62138f3482d317d44e540478bea3c5200cc0190416011a0b1c5cd01b60e640f4960b02f20c0c58280e91016205c0388073257e4b8c30c85a50122051c0b48163063d051e26d84a12a06051c3bb416381b605940b1872484c71694048802d00f621e4394872d24b61d9406082b704c50b76204857485a310fc5ba845f08c62dc41c08b7683170bac791414f829e1422011c023031501260248a8080cb00ac03242618a4a0982128c01d04a1030e06180ea85870de419342bf8dde095a002c033000906461b98190854f008c15f42a18542113a14fc5f108f109ae30b84c484c314cc168414984fe11d40a4422f903a1e72116c39705f103a6231969101d108564ff83048423049c31e85b883ff0b7cb8241dd993a30d464b41cb865e16420bcc4632d5504867b390071ff612dc7fe40e185ca40f204dc0eb0136099407080b304ee05e4300863b03964cec5d08121085a10a42fa80fd23b1072e075809b04ca18ec0bc860101c209d413b95ed0bea17e416683ff09e505e69a6809b01c209d413b80eb03fe042e006850281c303ac04d826901c2042c0bc8381124505e608580eb0136099430081cb03ba4cec02582c7002e4d1c0bc84050eb22f5a0eec09b0c02072c07581dd08fa17e42fd810907f63d820eec09b0396042c02085d082170ffc08541cb81d6099412c84bd0b16116419485588217026c22d934d01d609943008933019604f45a18b3d061e2cca078c2cd000617d40808fb4813703ac04d935f254a03c413f875308ee06fca748609080a220c2b5867281e303ac04d935f01e206fc95285d701c2077430486990d5e072c13e80d30215077623b809a821723e4135409b8c02042c13f809b085a10a407e81dd041e100c558420f971a547482a85f520a503f607e819d8982067204dc0eb1346026c3008007041e4ceca8e95ae841f03ac4d1809b000e032c966820f2a3a413c7f683d10f8649fc31e8d64841f026c4db410b81d6268c04d86010196042c14080f512c2149c0af83bd069a332c20b961502d717d4166415fa7ce0b4c74d8b68821709e405080eb1346026c15780cb02160a5414b81bf0db64d0c0af83bf02d618f4107416b81d64f9c1038601041e05ac59e813d1265083e3078b4282d70c7407593e706ce032c0b58b33061e24ca0b5d3e105de203a0afc0eb1346026c30080cb077a0d3420b95e902bd042e05080eb1346026c30080cb0ea60d6c08582c327ce0ef41a68417245a585431e85f5236d042e07589a30136042c49993e70c45042e020875301d608b411780a106b6150413c86011346083c9f39285093e0fc42038427021605aa107c60101960ef41a69697082d042e02080cb01d60a141d1810a82d703ac14282150cca024497a82610f021cec1eb816b1e5d042e1e887bf0f92496c3cb82a70216083c1088ee51e1e4efc7b0421182ba04047d5420f8bea199c79c8d0b1f59042e629815d0e9217d47b140ed91f20aec10783d281c3032c0758015004603b426a826713464d7c04d860101c2042c1ad82110a4e0b1c1a093e704de0ef41a6841704f2057eb0a863d0bea47f487387151f9d042ea2b80ea81c3008c05080e081d7042c9a686130d6e03ac0af86d3088505e639186008217042c0bc815f8936180407582a305b9042e0e3815f021505e60e3815f0216071c0af861316b607bc14f803702f20a0214fc15f0ea9071e24d84b3053e057c15186011bee0e045e281c708be147a259c15f019612cc1d18df725f61a542cc44b38c2612cc0e786610196161c0af800d2b1512ce065867d09664d342c392fb0d2b1adc2c5969701d519f6259859988b237142c344b387464d34309449b81962ea424d84b30b1e180423180eb0ae2110e06595bd101a211c407884f065e18040af892f0d7a18f418795c50cda110c36585f50d5219f22b8c13d165d12ce0e78e6b15762ebcb4b8b2e89372ea42c78613038e117c1c08ba488e719bc431415f88e6057c30986010712126a0afc47302be15c44978383096515c65978b35053e162a259c15f07221bf44dc415f88e6032c0e78e6b16862a8c31e832f1cd6162c0f080cb039e2d0c37b8b3d1672328c084815e88e70d9c2b88473039e0df430788cd019618f42cc87012d2e135c2598abf107e041c0c84473827a1a821c0c473070119865e88baf053e1162307c13d159d16660ec81db096515c6309838b06fa1af4065863d08860e9435b449b965e0a8c2c5447d88b6517404d42c38582)) (q (ReplayFast.packedGroup 6 0xea2073c2cd04aa039c20091d081cf17d407390cb24f24182073c5f50b4a1c5c451908280ef009403d8275008a09e4674823b048e01dc00182cd01ce337c8658717210501de015807b0476011404380d5004a0834164833301da1fac03b837b156a2d7c9878b9881db00ac012804500f6083406a808704760b2419982eb05ee00ac012807b0476083402280d505920ccc13c8ce9010e09d4220817d035259a466a408780560354012807b041a09d4022827901de08ec07682c900fa0ccc051802b08b624940618247047633a418e840703a2007c1f580b9010e1aac43082150a0e203c42780fb0bf217ec23193c11eb243942b190a281f700ac47382eb15161d42077c02b01aa009403d820d04ea011413c80fb047a361c07782c9230218d48c3918f129a430a077c02b00f603ec063896b08b603541068279076e028c0dd81bd037e03bc4fd40fb81aa031c012807b041a09d4022827901f600ac22d80450146268c0d980c3076e27ec0e881bb037a06fc077c42b061603bc248849e81f7000c07d802b0006057408485b10baa164414c823f230103ee8c3918f218603ce2d280a481db33a411d8247059a460400180e7030600bc084853f0a31039e03c8b9f211502761cb8653261e104c57d868116410266151845680ef00ac59585ed19390096013807b041a09d40228279018e035404c842d0856050424b849d004a42ac886911113d2445488e81fb078600f496a809d040a04ac03b87bf049608fc44a8712804b12740128ce917650096073849d00560504051845101e600a45d98025066602e4188813d046d02e60c080b8804b06bc19c82b90049039e0a080270be644a485a913b0a9200f41e885a52ae21efc92d837125c90266013827504f20264855910d222e169401e92d52aae55c43df84ff24c200345d0842922220544b60911481330354063807b041a09d40228279013210a40a080e7093e02a409a862f250a556c9ea40e78056009c00680e70d4e065c5cd82d5162243d2073d1272166452c01e83088133009c217845b01ce02843c2809925ce12d435381af03da065c4d6863f14d22c4a073c49f015204d4317819d27a902e69d793e90a7501ee03d80eb09c609d40228279017231644b0852301da127c075842d01cd03b609a928503522adc437826f01d9039e0208746817302e413a807b09c609e44b0883502aa1b2416a803d23c205a486940b980f6138c13a8279017200ac16d815501d6268c1fe89f3085a10a4175803d22d627a46829570817300ac03d80eb04ea09e462c852702be195431e834c80f700ac27180b901ce09e44b0860100f6050405980d5085a10a427f819d17d22d0c07e8be305d6059c28240e7805609e45d98cdd12c2180403d8141004e09d488e90b9225a16940c5842d09fe56ca05cc4e304f202a649386e90da9026689390b3068644e401e861b25a9023e015863480fb0b4c11d8b6880f7009c2f989c7230101c68f3853f08764a3c411882b0f961dbc92b80bb041242441ce9036804f01f4013915100b2402400682ed22a9009e07d887b01ce44ac1e1807d1e4200bc1e887bf248601c48aa82ed201201ec87b875320e607e4027959d2a0654dc013949105e2036c7c9815b015209d427a8713013242da03dc07105b64552038c63310f6039c89583d10f921ccc3df924301f60f0c03e831d1e4200bc6f08103201201c483981f9009e567435c95032a6e009c03d86ff05e2194c06d8f9302b2056c054866b04ea1c4c42990b7013206e2038c07d0206402443d80e722560f4407d8f210ea61a7c87b8f93017207f40948071075a03fa038c7bf0f9603ec89583c301ce3c8401780710e260fcc0474103aa3a44aa07dd12b0a0201f407d875321ee040c7c9827905aa446a081c0e71e4221ec646912a81f721ec073912b1e42549483940a9825604a48a481a921ed01f607d80e71e4244240ae802f01521f24399950900fa44d41f980b904f20b7c88d40ff893a4532073c4050082039c05490090f921dbc0e040fba0120b8488440e7a25610148a8887b048e08f4884907307f644d407387770f8e02a2073c561007a043c1ec87c10e320c8c97c40a9a25600f493e9155001a454443d83d8811f024c89e91352256023c43d9405298254ac3e08719084e4534054814d075902a689a855f10f603ec07f81031bc2119c2e58588804f158407d80ff020600b402781f91bc221ec89583c3288621646ec80270dfe1efc92195030436052c979883b10821e7c0dc960d025a54e2015c4770c120034054802b279e11dc45f80eb01ce07c2015d3cf067e073c645857f08ee0e0401593cf086610e426781f70fc22484ab38041050215ac1b386e30de258b443e8393090507de9e78882839f11dc0159626836f0b84172905a826751145f8402b92fa00ac099934c830741842fe908280574d340e78381036e4f3c00683ff0056060c38783b904f207c20c1c68b1232117c0c141cf836e442487e85490062179442c87c324fe073c13a894e839f4d340db800d03e106de9a681b7279e03ac1ff88bf110506de9e780eb269a073c01883ff0056042445f80d50ce506b62b081b6833f0fbc2be4179873e47a205ec247163d011e018804721fa466480d919b0802001c66885f5007657bc28b876b0a261c72023c031008e466c87e80bd218a) (q (ReplayFast.packedGroup 6 0x7760fd835f097a2f4c2368065278e11545ef8409066900ae01581dc843300ac18841cb8056072a108c02b04210856015824c840b00ac14341ff805608620bfc02b02fd00460158010814700ac05141fb805618020fbc02b091507b6015829e83bf00ac28541d7805608da0eac02b160d0746015835a823300ac08c41cf80560d320e4c02b10710706015870a837300ac5dd41b380561baa0d7c02b0db1049e015812680c300ac030419f80560ff20cec02b10c1065e0158584809700ac02541958056188a0c9c02b16b5062e0159342830700ac2f4417d805617620b8c02b0b9d05a601585bc82bf00ac2dd4159805616e20aac02b2bc1054e015859a82a300ac388414d805616420a5c02b15ed04de0158c54826b00ac608412d80562b72095c02b18f904a60158c18824b00ac5c9410380562c8a07fc02b183903f601584be81f700ac21a40f580562ad2077c02b185103b601583dc81cf00ac1e640e380560f22067c02b184503060158b52812f00ac58e408d80562fea043c02b192d02060158b8880fb00ac5cd407b80562e6203bc02b165501ae0158c2a80bf00ac64e40598056307a02ac6e10c3e4c9402e8662809300ac1358c9918a230eca558c66806f17cc013401585d6002a007c57f1b0e003c5d9827904e6009c0058015072a0b9401890fd1f0e42a409281b0802b0b949a2400f8056003c2aa8ce90492005c00a80f500be012c0ea82c707660e14388401580160bac6748017002a003c3a98059006e092412c8273221a41a493e87bf0f96012427f80551146598c2ce911107f2270405d843b084e248a02ac00b0c7201642a385b5012e0fe44e040498056002c93e87c324fe1f1441b87bf24861f2c6c382eb000636fc2a3897b0b7e144c28d85a10b3e190c37f804b050e0b142b782f11382087c05d92a127f21944242400f9b0e15fc00580a919ea08c413c827300b2281416d8f131b6a174c853400b82e201240358bb3015244743a982af20ea00740139153225a00f42b085431f2a0f540c9852b2b3a1efc3e180550bce490c060800b001e0234702821d05121e245bf80e280d7009c03d82af00d60d9c0b8912d0092454c2a1801d21721694896803d1f2a01dc04895712aae015433d8195291648bc974407b80d642e40fd8171225a01248a98543007a20d401385a5003a3e5403b80912ae2555c15a80550df2179c12e819509b101de89687151f2901ae1398170809305c401385551b0e012462c8f951e4615fc8968de707aa174c3e490b90e7a09cc88e819307fe54fc0a040499b0e3c8c8968249047e442c83a815d009e32b40134025805600941c5824d004a0e2c4418041067e00c413b8697003a009c8548ff70b4a054a022c01d04f90096015801d004a0cfc441824d1281009627588ab2d861914323801d04fa371496e954f28ca0cec0df868529e21f5c14d401d804a09e4022801d09d652c4361401d804a09e4b61801d001a09e40228025009213acb618645018e00a403d9403041a09d403b8e7909e20b040354077805613aca0188ab2d861914497823b033e01dc34e8429083a028c0a0407b841a37143868ce90476124c1f7868c803b09e413a802509d622acb618045003a235403d8dc525ba1c3419981bb037a0bd424c813680f7009413c804504ea007446a86970092009c03d84eb125e020489390ad032e01f40a0842922420b7c16a90fd21de33a409a9129224a14fc12d407d805601f2040c02b007a55c42d285a3216642bc0cb8429028201f616883690de901ee855910d0b4a34ba035cae517a90126012804919ce009413c84eb115609d406396c3009201ac14b804500f613aca0188ab2d8600342be852d0c8a155c24c80ab07de109434384b880f75b0c3228557125e165429d954f083a00ac2dc802b0b7618cc2e785bd014612ba035c045296219142ab823d047e339c203806b0af614ec210841d1d7d0126015802504f213ac45580452d8652c43228557125e09d4214807700f608ac114823b044a235402496ff02fe046457285e906de0bfa03dd6c30aae191427588ab00ee500ca5885930afa13ac0ef40778b2a16cc29d4025805609d4022827900f6083401280c701aa021c03b80e701da01f40d98081076e0ee4214842d03761b5c2658363019e1bb412a40cf805606cc31f83b703ae142c407884f0ea203f437580fb019e0bac0cb80b9988e2e1203ec02b041a01f412882c9035e00a411280b8810300ac07680e700ee021c06a80c7004a01ec1068275008a09e40d983b7077206ec0de86d706c603bc07f825512d60c2c175808081ff00ac0d980fd29ee07fa07ec79b03da19242b381c881df00ac0d983b703760ee436b8363018610ac2d982f70f360a64114853a81db00ac0738077010e0354063802500f6083413a804504f2092c11f82c900fa0a643758031005e0ffc00391ab20fe431c96a85a50f7e55c492d83df1d5210ac8d240e780ee021c012807b04ea09e4073824b047e000c07691c5231e272484540ed84f201ec13a8025010e01dc073824b000608fc07680072312272484340ed8496000c11f8429085a27a41fa888501da32b48659083237a58048dd40ed800600bc44f815d001a210cab840e7859a039c11e8003005e03b42fa853f19be227c00390cb251620cc398950907e646ea076d1d107e6) (ReplayFast.packedGroup 6 0x54c20c93e72bd2154a0b7c15308320e8c2ea818c82a7054c0b784e9062905be49784dd09060534382867909a205bc43184ed2cee26e4204845b035505be241892f09ba134433c846f09da054c0f7863d029a4ba41b892ff0aa5054e237892f09ba120c1e081eb08f104fe19688c882370b7421b411588da2492087c04504b2041e97182b30f19039e000825481cb00741068445086d036634e811b0cfd02f6323864510e502ee1c592dd037e553cb6186830c8e21ca04fc5b500e21c143b187610e661f7404f944d06d6036420a409fa5b2204491c880b0fbe07a405b94dd1a7a542436e408987060212037c04500de0a0a042c265008901c62c085c926c501be105820280630004018405b818e1b12027d537009e1e0a022c0450501011e5b081b2807b0cbc23d403b84e60d9c969911f215a0f1402d844a8073039408a403782b2015c57240138462002a004c5f5028d00061fd8401080a000400e80372a3a004c01c800927a217cc8034009880a10041fd8001003a00dca8e80130072502401d803d20a610ac09f8009208d00f6a8e801d11460f4428985a50f863fbc93f82770816085a01dc40508020fec000801d006e00f401cd51d075e415c82193d10abe14c201bc4050802001c01b803b080210140378047000e000406a83fb010a1bb40478dc50072106c0e491f700e247e2042c42b008e023c1a2803980c20cbc0a940018082021401d83fb0802101403780010072011c044823d041a00dc047815525f6028c98482610cbd00de9e08036811300ec200840500de00e4023800107f602249e88037806e44a2044c089013e40ec8188f6b251e20ac3cb80bb1ff5027ea04809f0ed21c64a0081791f6d027e01a82088113502481c8fbb2a821dac3ca80bb225100e6000803b07f61014a8e80390112027ca7990571ede0f543e48797200e02ee08380ed029a0cc4156409faa3a00d42b28147208502260008037080a100401c93d1161900e600084010082021401d83fb080a08f401c8089006e14347c84089847a02247d58fc11ef6023c04f8154811300f493c8f7c807300e404480bb1bb215940a3909a817700e410684330176009c88389cb2aae42d42ce80af0cbe055205dc439099e041c076814d0396236c3f091b50b4e127407391b70d4611fa044c0370112489c2fc81070baa16c490290a3013f4bec17887d50876028a044c0370072009c044913320e24b543df87cb248602ec087846105e216c201bc5fb006d0006200843308720104042803b07f6101400380010072050404f823d041a02f4aed816f213217d4a21849d0e5d05be9069201213e0f543df9243021e552c17880bf850a06ca05ec0bd241a46a44e5955702aa43742ce80af0cbd02f684c8536813f001ca8e93d1067a4132009c01d002500ee0208401048e00ec003951d002500ee123824107f6101401d8027148e02f4947882b0ede0f8c0b7403b880a10041fd809f048e09049e8803b017e09dc0c7903b1fb240e438b8fea831f063c01e8ff10a7a3f8a0c7c5e320ae272c7f740bfa81202fc0c785e320ae0b341ec95570f86168c93f9047081610ac829418f817e00f493c8fe2807b00f40a340bfa81240ec7ec90312072409c99995810b46209c819927f0856102c81b403baa3a02fc13b803b05ce0b3205fd09300770d2401d8516813f091c12084390866063ca04831d006a027ca8e820927821db43b587690e761e5493f8719046e47ec7dd85bf020e11ac156960f017d08de1a48588813f00d4a0495af04fe0a0c3bc80af06ce127404f87c910560f647ec95812071027e01a87270f2e027c7f0904120b2552c16d8285123e404a04fc09f20863f6c1719030813f15947b5903b1fb2041c04f80ed055a0c940a6418f848e09040138a47017a4a3c415876f006a05bea048209066d010e19792448027001c1fd803d207e004c006904d028256bc2b24013880a004c0039051209e05bc01e804324fa1f0c93f82ed07da23748259045085600040c789ce82df05bc90882e519ba46aa0b7c03d0086051e0c79556808710146398405241e49f43e1927f241a1534944928b008609cc86e403387aa0f640198ed8819b10ec31340c59e320334835842702de4482048c0c504fd01362318705195e204441e923910161e9495f881702ce134c0f483990b9a036c1c7828b25c6069c11a92f318de01342b08091016e14fc0a382628457327c6ef947c84530e8c06a801d27a2101ca0485c3045610ac0fd825309de4cb414289251d8e072481b90531dee08a482a422b83f6094c2ef84ee819b087c12a81fb0282007401b81fb019a44a210fc21f1e3208ac10f803f003a009c0a085f303f608ec83585db1f1508ae894821f807e009c2a48141003a03340fd823b043e08a477f8e411db108a60198b58843f3c7c7c88b5d20e103360138549028217cc2ee8f911a26341c1d5403f804e0504203821f1dd63fec803803f0be61ae47e99007019a3fea10fc21f2812547401381410be63c641cf83e105ce3e2c3b5910d04ee49fc94590ac819b009c2f9831d25aa0f3c29b87bf0f8214542ae855b0fda1c643f485770c7a1bdc335800b10a621344098499265a10ec234846503d2597c066869b082655fc6e9421faa3a44a210ec1fb0df211b403293c708aa2f242048358843707ec59e84630b15)))) (q (q (ReplayFast.packedGroup 6 0x58422d8237048101c6021892f0a39010e02184a301c601c4288809106ee22f41c985f32b5101c604886fb048e01c4b4b854a80e308740f292fb01220ccc2978aa72cbd010e10e81e900e2010c077846300e607bc97d838906662ff413d8c212902202c3d288e111c6301a039c04315be304c077832b1191010e0218073011a04b409a860d01fd02360398463011a2b54ade880f109e0a74605408d80e627ac4644073808601c40f4807308c618f404695bd065e12bc9878ca702da202c16c85830b021b4432687df256216d410e92fb02820ccc4ad89570ec211b43e98bf5297e34f2046c1ef043a4bec1998ad11abe238c5694073825a087497d8333011a01cc987404380e20874021809325f604b4199863d06020232049c04300e21a5c09a807303720cb4ad84073813604a2021c463054a5b9c407880d109e211c03985f5012605a434b815101860844187809f008605fc268864b25463032049c0712dce203c427807303d2118c3ec85f5101a211c10e92fb07120ccc13d8ad117ee134404f407380e21bec34b8073042201cc334865102e101ce31e86df0cd901c60388b5500e603040a6880f101a213c42380930bea0254552809f8c7a2cec021409580e6030404985ef0afe027c0a6880b0fbe204c37d821d099e13445a78115169625c42048437270e123c00e80c7168e25ac33d87db045a2d12049c0c108c618f4552832f194d01ce06088ff029a204441e81732472202c3fd87df08c607a406e802702821a9c552846d16961b74a0e8d3d12e201cc049809482e7118c37d85ff0e3e0ed206ec0dd029b030423195bd15490376060846303d2202c40887df2472009c0a0846d1696037436e941d1a7a25c4016893102e611fa04fc697169203045be84632ce6050411e846d169501c6125823f00e204d41af845b046204a2038c23f04965bec609846312c6135c03892d910161e944068847033630044af81e906f65a5c31e961506ba05342db8675013e0b2c2908c088337135c37d867b06e6066c6a28cc729161ab44b28614847f092c126943908c60dec26b96970c7a504411f8ad906fa138488b424b8496093607796970259092e1bd84d70df6118c96c880f10162034427884704961ac435685eb0bea1b2c36784f72871092e31e9438829b04d40a68c0c8253118c094424789ae13442a584e90aa1090622e846309c904a622f8128847f02449d68ad283cb07a40f28090847b4df49d98e2f0f72133c05987e5192210da11bc9250aa108c69f183790f7219bc4928058843b2ea455d85711576163c0fd8463019656f4407884f0e860e840659649174d085e2e5924883e3003c0f84203878e12ea0f5c65d0635076e14294e683b30b6c7cb41cd8ada073417441cba18a54747f441b980d60ddc09a41b792e22f4a0d9c437092a33020bbc2a503f500de000803706460cbc048817711022bbc03b805705462b820bbcdc5110605dc0d7403780be371401b888280bf017c2238b2d05460c843a18c2d00ae310a0d5c0e7042906568d191b70b523eba0c7d1a1235e3ea447791b0831b3e8c7d68fab1f4a22a47bf4177863a2b94110825481f306e42aa827e8047268c1288597048600a414b80230c59010644180d5067e010422d80650c420624a5783770f72204c06580f92b7a105c0fd40f981f243ea020c091032a0104441818900ca035419f837713ca03e60d882731281025604a94d2813711b44dc40659796026c03280f917a2135c2688b351792063c4de40f980ca06344978b3480cb07ec2c392d9101e1fd423180cb01f210241658bc5158206ac03240f981f225bc59a40f9813606240bb80f883570f6c44b417781360d9c0bb80448137026c0d584ed26b906ae04d804502ee2ee412c81fb0b0e118c59a898302ca063496c937710161e949d280011792000c2738101222d06362c381fb09a62f24012944f031a11220bbc2590b0e07ec13281071745026e0fd858708c607a40658937127606ac1c18385166a2f4431e961509ae5a5ca0885b706ba2f2433a821d178a0b2c04f80eb013605da0d5cbb903f6161c23181e9019606cc4978bd10cf60d7426780d5035659da0d9c1fb0b0e0e442758025086e06ae654818c831f2f2c349858703f64e44b0e818d85ba2f12032ca5908da01920c2c57d0a7505be6458b7516f2311c5b9416b83b60764048416785ca0c4a0a9c1b720460bb48dc414d88c65042048c14d02d60f04383816f02a61064048831502ce11bc2ea83750c56594c05982c309ba13ac2418ce526e105ae0b5816f81220c540a9841909a6120a0b5c16b0c0613742418153029a05ac9f384a50b9a0e640488315083205bc22d846f02f319e41bd847325f905be04883150cf2054c0a68705083232bc405841308de194423c416b8906154c0a9841902d613741b98091062a1a04af4845b0cde218c97e846e82d7054c20c814d071613acb61836f23b2445c006816a8123024408a80608123120c0a9841902f213741bd816f031a57a42a9818506fa50c4349836109ae11bc31e84e12cb652349c391cd23b61e64b608429012106360a98419078205a41af417989061a1c0b784e7264a0f040b481790baa06d20bcd44f00c105be9e3806102de1374241868702a61064273932507821754b03416f890605bc9e3806082df05e40b783c082f3) (ReplayFast.packedGroup 6 0x1c00087ac80cb001c4d04061aa3a2be2003c02500c2003403280070002081c5058085299501860038060810717d40fd4065804a001c032800d00c1019610380010b8601940038253281214a410487692a3a1c641738207059a020c8e29699237501de0be868e80cb009410380070002042c12b4007800e00340328077004a1894000820704a60df474d4077801a02ca032c007001a0232003c077012a09dc10386910002170c104951d0ed6024c495927f000e025c05a83070135001e1ff83f9000e027c395806523d102d603b80b392e6025a04fc0011e161cac86a4095aa3a02cc103807701261a44000809f07fe0254003860b192502ce03b8097013f0c1c4b9809b87620ecc1be88b6812f081c0008253004902561769096812700041768f5280ef547403b408d8002081c12b802480ef081c176903c808354740204061aa3a0182032c5f90d7d0106103804080c3081c5a6404185ce130a007c00d001d0096020938500ee018403280250196086c31e84af167101de0208065270a2cf2012c025008201949c28b4280e34f9c0214065827a0182020c06100ca078c01281fb008208540388be9097a25244a28b3d27c60de43da87b90f6e1fd43a287e5107a032c39181dd098e38bc69e86dd042e16d42db80b5016e157c028822b17b501c6032832b00ca078c0fd93530f72204c464806503f6078c38387030e461422020c065004a01c407581cf02ee0104441808906da133ca1b4071804a01c44ec806100ee116c032832b036901de0a0807100ca00940fd846306ee1162038c6d303f6019403081e327061ee43f2929f12de026c20481fb036e12f2031c57300850096030892f137e01840128065065624bc0fd813d1192162a030c1fb01222b242318061009a01c455193e7157e57a4567802587160114031802509d63302038c061009a24bc56793e7157e19ec06581fb01222b2423181e509d2254c1b8835c80c3032c0328ac9012204fc0fd405986a6103c2088d5f08610136021805901d62b2403088c3118207ec0488063158e01344978aa280c301640fd80911592118c030837d0d69018602c8043159e07ec0488ac908c61c140f2806100e207bc27480d512de0dfc0d28ac712a62bcc204898680e32b3c0fd80911592118c38281e511862304551893309ae053a030c1fb01222b2423188c31182133c32c84ed12650166048804300b201c4151806100ee0114141825925c61e1c423808d164e2c9437c863d0126133c27684e11566318458d409389fe028421b8ca913310236021810f012101de021805900e2018404882a3004e0d9c1be838900e601dc231814108da023455c8aad155216dc33d8093099e046a049c4630546173406d8d6d18de08d4b36835d1a4d023604882a3011a23cc47b8b0f022601344b88b210812138421b408d8122118c15185cd01b616d49f084d72bd2202c6b68235119e234c95f80b5016e04ea03bc07301220a8c2e680db07322c9c5598af50df219ec0b280770516084c04687ab0f4e050c23881450c960bf45748333063102361a7948915d20abc199848080ef059433d878d0f0e1e2c0a187a7090e05141a794890c962ba41578333062d01ce287809080c3024400e80d500e60df428780b301220a8c06d80610222050439f92bf0516084c127833301d211ea030c0270122116c23180610bee2c9c5598af5124a2c4c712819080e7035405980910546036c022825925c61e343c387450f4e069c5938b2515661be431e816b06f64f6408884fd15ea01842908b1a80e3016403b8103061a01ac1be807100e62cc407a40738c7a079426b837b282258541ae80970cee138461f407180ee040c22d80610da6249407a8b1302f2025a035c103061a01dc31e814b03ae0ccc97d83a501e901661c580450c06018caa784eb0d0a53c4660404380b2010c607807300e2238c03540718086303c0f7806b96a204f456d4043874601640af809300d60cac02188cb0f721d1402c81e316a2023403887b4811b13ec36e809480e301c403580590086023427d896912da213c19581e3053a1d6c1c9885d0c9a193c2c185b50ec21f4ca6081e7012b026c60b4093827a01aa046c059184901c64978071184d01ae56d805980b201c2021c04300d6016406740438086033a039c09300e501c6046807080e701cc56d4093812a01cc61380730126087461284ad07162fe4497804505622d4412c960d06de51ec211407380e6016403840958d2e027c021809525f5027e09e804316a1025610e833311c9024e6038093011a300a049c059180501c60218c2c80b301640388073125e0aaa02cc05900e324bca1c8b5480b301c402c8093027e04b2049c7092b7a0cc44648817125e1eecb2980c080b301c422d8463025203bc039944f026a0164a2a80c109a6580a046c07300e2010c60a813f00d501ce021807315c201c4021807300d6118c380821d2b7a203c04683330f422ffa046c04300e64bec09e8b5680e71c04038838b008a24bc12c8073025a2a94231806315b232bc40587a5011a180c569408d86de4e92039c21d125e12b4038813d018234045a240718086087407184a30a3a1bfc038892f0a9601cc40784ad0a5e1e84048407381c61bfc0b08a930aa2513c12040718946038c37f8511065a01c42a583752ca61ee440980e32b62)) (q (ReplayFast.packedGroup 6 0x83c4d68b1303c204f405c88e8806b009c07f8b1f01d2027c5238bd90209002600481f4805b17d404b82d5019d001ea048011050609fc2e08c7706fa0ecc01a802d0002127424c80250666094c02a875f04be068c2d784ab195210e4996845b0d9a001c04180850bea015a042c0e3020203d2003c45b163e03a42d581c303de027c0038a4711d218741c387d08107032c08085c680af01ac029c13d043100d614183b307620df40a48333004900b601a81f4802300b4008831d0056084c2ea808f034e036c145878d10265b9c4e2404985ca002a016c011063a00ac44180ab15c900ae07380248023014c041801d000200c4016802b02b2052c09e815b02320574008892f0ca2489c97581270eb603f2015c05301060124015804500a600b4041801d008606ac088810300020094106820b0226045400c82090922015c29c849d00ea330202bc13105ea07cc49781508057014c041802b0093015c012402b80a600040418273028600b40d5932d003a101c22d86e706ce00c4012820d0416078c08980870c66126424e818f086e01d4046946d010a10940c480890116024c01580490bea466c0e28fac809346d47d58b8f233100ae01580492b52065a049c6e701a211ec62381ec811b1914331811e810f0094089932d032a0b6c043808509da127c0d4915d217645648af85f50bf902160f98084810f065416d942b09d606a40c790bb1f2e4564435915e810b05441c8818106ca055c1ab81a1025a074a029c33f00a6082c1068cc5003a000419c802d010a0114373808702b2004422d813d2c4e0462043c10f0382042c32e81eb0cae58fc1f981f30d8205c409482bd0309021619f805304160834662801d067200b4139818302b2052c0ae86e7029e004422d84390e9e12c2008c011040e04f4497811880a700b402980d5000207a4032c159027a0462029c02d04fe014c0008499093a06cc0f44053806a000407b4035806a00266c68af900120d4201fc01d0002376c1668273011900b6013803f0d2e014c01880011282441c00e853f1f0e00b487e81392ae21f142d28807215209cc87d84eb19824414255819880a700fc497833900a618cc0438001003a019410f849d08b6037c0424065807e24bc19c833f00a6021c00e898b0416331400086470c661a5c01382730d76060c1cc808d0a7e1f8422d8085027a2c2cab885a51e0a019482e40878c8e1a5c0138b1f01fe0f8ca0483d919761f0c0a0927f24ca02dcab884290b3a0a0c0be865d023d00fe01f8941003a024c050808717a9024e4a0801d1766021e13981b113ce4d1201fc33f007e082c1068cc500020ce4029946d01421e140f581dd043e11b40ff4053867e00fc105820d198a00740008339004e002c61e8015043e0fcc4c5805304e64434834808726d1014e4c582f103060e6404681ad01264da43df87c124861c64099905d25f2014c7b94093835a3c6488f906b13c242b41e281f905e61dcc2d28637103102368948f911e3e174c85a403f804e2c7c19c82f1007e322406e80ff07c60b8c1f3814107ee291a01fc339067e009c58f853f011a079c07b85ab01d200bc0fe803f093212741f9809f01fe280c52381c30c3a5014028838d0aca04f43e2951f0b4a16d408384de811b08cc0008252809f000c166802f009e3dd46859082810700044a080ef29e6095c0414085812602340b74065850a0192021c08500850226044804281f303e4021404d850a0132011c023008506ce14281b2838f080c02140d981b2010a05ec0bd008502ee05d8042807300e402140eb850a03aa090c285038d001e003812084131cd40214207850a084200cc0190085015e02b804283ff0a140ff4011850a00420fbc28503ed047e08f804283f70a1422641ef800e586a0f4ca190085079e303804283cb0a149f541e384a2010a0eec4d50085073e14282a682330a1408c4117850a045a0e0cc39008506e6003843c836f1b9402141b5957a010a0d7caeb0085069e14281ae824f0a1409341a5956e010a0cdc28509dd064600390488307196c021417f850a0a82086c10d008505f6142899a82f3001c4bc4177800e24fa034c069008505ce2c6804282e31ea4021416b91fa010a0b4c28529ed05969c6804282c3001cafa415f850a060a061c28501850576142817082b30a140b4414f850a057a0a6c28529e1052e1428158828b1b1c021406780ce010a0a1c9a3008504fe316804282770a540214135852e010a096c293008504a614880428237001c80d41158446010a089c225008504461468042821f09a4021410b84ce010a081c28f008503fe0038ffa81eb001c7b740ef800e408a074c0071fe9038e0038ef881bb001c7e940cf800e4052065c0071ee103060039054816f001c7ff40b5850a09c2059c5e1008502ae1108042813f001c8014097800e40b204ac15d0005024e0da816e811b10345ca935b170d021e16682fb0005019602181c1134a041c04840618156107c3cd4041abd2021a003c007040e018402080072a3a2c22030c00d00c10106032800700810196032849d040e00042e188150ed649fc3b687c7011a09dc16b82070002170c2a283d9000e081c49c87b1199e42f2046c2d7040e00042e188150eda1f1c2a2809307b20232049c2070002170c40a876d0e765474003820712720f943209170811b) (q (ReplayFast.packedGroup 6 0x57a007c1650cad002e00080030096081409080430399002657281a7038d00160038005003a09cc00081d100020ffc21c84cf001215fc058800b029605640d38c7b02b9002e0b5816503ba248a004c0010006048407c40078002003400085c3000a000c2bf81530a6a0ffc25481090bf2175404880fd01da046c1c989dc800b0004001800d03e1000e0008b6f0006000400282490aaa4d1c0c581d1001e064c02580eb002e01a403882c70e420cea002c00300020034002828310fe0ffc1fc84f3004a0ccc4f880d5085605ec05140058002170c006869100060df41c583b307fe0fe40028277018e25fc012833304860024003835505ea030c059802303720f643df925b0322067c122400994fe10ac0bb40079dda0d4457c8dd101e601fa002c27f014e195a001c001080a000406480050eaa000a002c0010192000c1c180d5000209fc1ff83f9014e1c6a001c001001a0cfc1248243000a0fe40018001001a0ffc12484f3068e0fe46bb80450b2e164c1218339014605940bd81fb26390016000833f06720034124824307fe0fe400185970b2600140328001001a05ac29d8c4b057650ac1c840058d223bb457c8dd102c256b2001c5c30d2203fc06e845307b215a43df924306720bc409940018022000c97d8001000600ac00180111b8a009412b801d041a082c0028007008a0edc1dc805d28da02843c281bb037a1b5c36d820106c224b400c8239003602d2003c00300220094003804d04ae09cc1be8367000a082c106801d1b8a0174b608021065e002c02f8009044e127403a89ad189a00a2005c32f093a32a410980a3265a122421b84092d2a274c63c84f902c604aa003c003004a095c1398143000a00441be8173028a00746e280a30d9a001c0aa800b008e0cbc1918845007a2bbc9d68ae28017009c1678f85214e1dec8774007800600440a28dc504ae0df4139814301461b3400e80310ad600bc02b80070202578c7d640078362001c21384a6800b004401280050026013400582df0129002e0088013009a000c09e83b90db614e45d9804504ae082c106801d1b8a0054005826d003d004e0018bb30022095c00e814500260b7c2d880f102a9004e008814500e2000c5d98257003a371402b92270d9a27941758c52800b009400180111b8a095c1be8005009a004c139820b041a00740108049065e00dc019846d080e01842194033814600b4264840f2bd215e2016c2a300f6010409b4029865e1234172813d28322e52010c13d0362007c975922701f5007e01682a30dc61034218830f074d004e0b480090025001600180111b8a009412b801d06fa0514139814301461b341b3932d000a059c942849f099e13840248047006e0cbc01e8af3045d001620380310c620014942849f084e001c080818c800f009c87e90a907364402002c013032a04040ec400380224e14003801d0022000c1c58045000a5b0caa786890d66076c21b40058022000c1c592dd037a01140038071021e001419d80d92d85001611d80348007001c00e8001063a00440108025066608340268003018600140058015808a116c051840708660f2c00f83eb03b6073c037400b891a015415186e30c0a002c987816d0131002e09e840c800b0df40044003800e00740108025041a000410f8003093a126400281d503660112002d46d00ba11b40fb4003800e000410f83f3003a262c013801100420094026848d066608ec2a08015001600fc01480a9138241a40018f89221a0b6c0d4803300a207e40029115025e1efa014c45b003a262c1be83b10766014c366817f19ea30c41e181f92b3a058c0564021800e0074000802100ba51b424e84990aae2c44012823b041607740b281b7198210e4072807507e6269a010c01100e2001c00e8001063a009411d833302ca008405186cd005200ec02982f701e100ee23d80d100e616b402781df02da0b544078b19172e2bba014c541043e0054834910d07e6000c31489c08043004400380250476082c106833300e20074000831d06ce09cc0d7813b034a04d40f181b5027e0abc06b81230b8a043424f8611080e133c21384e108b61b34010803b00a601642fa8079005204045cf8f7c80b3123409e88b1120e1424407880d0f3e213c4238b8b07d23bf45b1403b88f60344039819d0a1258b4405809d15dd00864a8800704e60d9c00883330476150400e80271316002c5ec803f00b206b40138273003a04f467c81f900765124010929080b3009c000840708b6133c008847b00d606741b5894b1a36031202ac13d005900d60ba81bf017a4aac031402d80fa020403d8ca302490026004813d05460162014cf031e223d5cb008f548013014c0eb4007800200449c28025000e0044063800901760e2caa7860303ca0112004c02504a600441998007001206a401480710336045c2038b112cd100a600880250666001c129809b2996153c4f8842d045100262e180110012127424c8029291a0df4038811d02f2061c01682a3060a083a016c1c9028e0302014c0250b86002424c801128da0ccc003802903360534203845b08521b3401a82a300ad00a62e1801128120e8c014811d02f2061c1ec87c90f2e00b41544029800e034c063802504a6045401485c300121264008849d00ba18cc199831d04ee019c203845b08521b342478057006a) (ReplayFast.packedGroup 3 0x42028001001a00140008003004a37140f8800705be00240e88039009a02fc197805f012a000c002800103a200e40f8804d0416165c97d837d07fe0fe400580a300b61e6c036400b805a04f42074009800e000c000800503e24bec29a815301c20ffc25480a3021217e406640078006000400292fb0afe001c00e81d10072013409e83ff0ad610e4371840d099e4cbc32883ba800f000c0188001004a07c4281815302360afc13b81cb0b4a0ffc0528910800b00042028001001a0004001800703a2155400e8005008a07c429c800b0416002429c82af03e215fc1ff856b079610cc04884cd015e1e6c007814b00ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35071 : (runProg 6 (evenMask 217) (s35071,get4 s35071 0) p35071).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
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
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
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
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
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
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4505 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4641 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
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
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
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
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6349 := (m.poolC false [23, 24] [30] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6377 := (m.poolC false [23, 40] [30] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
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
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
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
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h10 h20 h26 h86 h88 h90 h100 h102 h106 h108 h118
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35071 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3741,(R Z7208 u88 88),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4722 u124 124),Z7779,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z5443,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2891,Z6436,Z2891,Z2891⟩⟩,⟨⟨(R u100 Z177 100),Z3971,Z7342,(R u100 Z177 100)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z4855 u112 112),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2096,(R (R Z5853 u107 107) u112 112),Z2096,Z2096⟩,⟨(R u63 Z3140 63),Z6587,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z365,Z4130,(R Z7504 u88 88),Z365⟩,⟨Z1363,(R Z5009 u76 76),Z1363,Z1363⟩,⟨Z2468,Z6042,Z2468,Z2468⟩,⟨(R u63 Z3270 63),Z6768,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4426,(R Z7630 u118 118),(R u79 Z658 79)⟩,⟨Z1530,(R Z5170 u124 124),Z1530,Z1530⟩,⟨Z2652,Z6268,Z2652,Z2652⟩,⟨Z3524,Z6939,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3774,Z7235,(R u65 Z27 65)⟩,⟨Z948,(R Z4748 u76 76),Z948,Z948⟩,⟨(R u102 Z1905 102),(R Z5501 u124 124),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2943 113),Z6480,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4020,Z7382,(R u65 Z225 65)⟩,⟨Z1191,(R Z4903 u124 124),Z1191,Z1191⟩,⟨Z2203,Z5890,Z2203,Z2203⟩,⟨Z3194,Z6631,Z3194,Z3194⟩⟩,⟨⟨(R Z405 u88 88),(R Z4181 u124 124),(R (R Z7523 u88 88) u98 98),(R Z405 u88 88)⟩,⟨(R u26 Z1397 26),(R Z5050 u76 76),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u49 Z2524 49),Z6088,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3325,(R (R Z6804 u88 88) u118 118),Z3325,Z3325⟩⟩,⟨⟨(R Z719 u74 74),(R Z4506 u124 124),Z7656,(R Z719 u74 74)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5210 u20 20),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2705 49),(R Z6311 u98 98),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3578,Z6971,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3831,Z7262,(R u65 Z62 65)⟩,⟨Z1004,(R Z4771 u20 20),Z1004,Z1004⟩,⟨Z1983,Z5651,Z1983,Z1983⟩,⟨(R u26 Z2983 26),Z6524,(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4053 u20 20) u76 76),Z7422,(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1282 u90 90),(R (R Z4926 u20 20) u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2326,(R Z5976 u88 88),Z2326,Z2326⟩,⟨(R Z3227 u118 118),Z6700,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u26 (R u10 Z476 10) 26),(R (R Z4232 u20 20) u107 107),(R Z7548 u88 88),(R u26 (R u10 Z476 10) 26)⟩,⟨Z1447,(R (R Z5071 u20 20) u124 124),Z1447,Z1447⟩,⟨(R u49 Z2543 49),Z6186,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3393,Z6832,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z745 79),(R Z4548 u124 124),(R Z7693 u98 98),(R u79 Z745 79)⟩,⟨Z1659,(R (R Z5256 u20 20) u124 124),Z1659,Z1659⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6358 u88 88),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3633,Z7006,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3876,Z7296,(R u65 Z117 65)⟩,⟨(R Z1046 u22 22),(R Z4811 u124 124),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2040,(R Z5740 u107 107),Z2040,Z2040⟩,⟨(R u127 Z3062 127),(R Z6555 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4100 u76 76) u107 107),Z7483,(R u15 Z318 15)⟩,⟨(R u26 (R u10 Z1302 10) 26),(R Z4965 u76 76),(R u26 (R u10 Z1302 10) 26),(R u26 (R u10 Z1302 10) 26)⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6007,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u127 Z3253 127),Z6724,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z618,Z4326,Z7577,Z618⟩,⟨Z1496,(R Z5125 u124 124),Z1496,Z1496⟩,⟨(R u49 Z2598 49),Z6222,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3464,(R Z6881 u118 118),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z763 15),(R Z4682 u107 107),(R Z7732 u118 118),(R u15 Z763 15)⟩,⟨Z1785,(R Z5304 u20 20),Z1785,Z1785⟩,⟨(R u127 Z2852 127),(R (R Z6393 u88 88) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3682,Z7185,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3756,(R (R Z7213 u88 88) u118 118),(R u1 Z7 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4730 u124 124),Z7812,(R (R Z887 u20 20) u22 22)⟩,⟨Z1871,Z5456,Z1871,Z1871⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z6444 u118 118),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R Z188 u76 76),Z3980,Z7350,(R Z188 u76 76)⟩,⟨Z1153,(R Z4881 u124 124),Z1153,Z1153⟩,⟨(R Z2107 u42 42),(R (R Z5860 u107 107) u124 124),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3154 127),(R Z6595 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z372,Z4146,(R (R Z7510 u88 88) u118 118),Z372⟩,⟨Z1370,(R (R Z5032 u76 76) u112 112),Z1370,Z1370⟩,⟨Z2478,Z6054,Z2478,Z2478⟩,⟨(R u63 Z3274 63),Z6782,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z671,(R Z4454 u112 112),Z7636,Z671⟩,⟨(R u86 Z1540 86),(R Z5180 u107 107),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6283,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3539,(R Z6948 u88 88),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,Z7241,(R u65 Z34 65)⟩,⟨Z952,Z4753,Z952,Z952⟩,⟨(R u102 Z1954 102),(R Z5506 u124 124),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u113 Z2953 113),(R Z6488 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4032,(R Z7399 u88 88),(R u65 Z233 65)⟩,⟨(R (R Z1204 u20 20) u22 22),(R Z4909 u76 76),(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨(R Z2214 u44 44),Z5942,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3198,Z6644,Z3198,Z3198⟩⟩,⟨⟨(R u10 (R u1 Z414 1) 10),Z4185,(R (R Z7528 u88 88) u98 98),(R u10 (R u1 Z414 1) 10)⟩,⟨Z1404,(R (R Z5054 u76 76) u124 124),Z1404,Z1404⟩,⟨(R u113 Z2528 113),(R Z6094 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3351,(R Z6816 u118 118),Z3351,Z3351⟩⟩,⟨⟨(R Z723 u74 74),Z4522,Z7670,(R Z723 u74 74)⟩,⟨Z1628,(R (R Z5218 u20 20) u112 112),Z1628,Z1628⟩,⟨(R u113 Z2738 113),Z6338,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3593,Z6978,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z88,Z3848,Z7271,Z88⟩,⟨Z1011,(R (R Z4780 u20 20) u112 112),Z1011,Z1011⟩,⟨Z2002,Z5662,Z2002,Z2002⟩,⟨(R (R Z3013 u90 90) u124 124),Z6530,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4064 u76 76),Z7433,(R u102 Z286 102)⟩,⟨Z1287,(R (R (R Z4933 u20 20) u76 76) u112 112),Z1287,Z1287⟩,⟨Z2344,Z5985,Z2344,Z2344⟩,⟨(R u63 Z3235 63),Z6706,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4239 u20 20) u112 112),(R (R Z7555 u88 88) u118 118),(R u15 Z517 15)⟩,⟨Z1467,Z5091,Z1467,Z1467⟩,⟨(R u49 Z2547 49),(R Z6194 u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3412,(R Z6837 u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z749 79),Z4630,(R Z7703 u118 118),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5263 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2811 63),(R (R Z6364 u88 88) u98 98),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3641,Z7021,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3881,(R Z7309 u88 88),(R u65 Z128 65)⟩,⟨(R u86 Z1053 86),(R Z4834 u112 112),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5748 u112 112) u124 124),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R Z3092 u44 44),(R Z6560 u98 98),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4110 u76 76),(R Z7488 u118 118),(R u79 Z334 79)⟩,⟨(R u26 Z1306 26),(R (R Z4987 u76 76) u112 112),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u102 Z2383 102),Z6018,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3257 127),Z6749,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4353 u112 112),Z7585,(R u15 Z630 15)⟩,⟨(R u26 Z1501 26),(R Z5134 u112 112),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2610 49),Z6230,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3489,Z6905,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z767 15),(R Z4694 u112 112),(R (R Z7739 u98 98) u118 118),(R u15 Z767 15)⟩,⟨(R Z1789 u36 36),(R (R Z5309 u20 20) u112 112),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2862,(R Z6398 u88 88),Z2862,Z2862⟩,⟨Z3690,Z7190,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3761,Z7220,(R u1 Z18 1)⟩,⟨(R Z914 u90 90),(R Z4736 u76 76),(R Z7832 u118 118),(R Z914 u90 90)⟩,⟨(R Z1892 u38 38),Z5461,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2912,(R Z6454 u98 98),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z200 1),Z3992,(R Z7358 u98 98),(R u1 Z200 1)⟩,⟨Z1171,(R Z4893 u107 107),Z1171,Z1171⟩,⟨(R u106 Z2119 106),(R Z5866 u124 124),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3165 127),Z6603,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z377,(R Z4166 u107 107),(R Z7514 u88 88),Z377⟩,⟨Z1382,(R (R Z5042 u76 76) u107 107),Z1382,Z1382⟩,⟨(R u49 Z2511 49),(R Z6063 u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R (R Z3316 u112 112) u124 124),(R Z6791 u118 118),(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨(R u10 Z684 10),(R Z4464 u124 124),Z7642,(R u10 Z684 10)⟩,⟨(R Z1549 u90 90),(R Z5185 u124 124),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u100 Z2679 100),(R Z6294 u88 88),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3545,(R Z6956 u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3813,(R Z7248 u98 98),(R u1 Z38 1)⟩,⟨Z964,Z4760,Z964,Z964⟩,⟨(R u102 (R Z1972 u98 98) 102),(R Z5604 u112 112),(R u102 (R Z1972 u98 98) 102),(R u102 (R Z1972 u98 98) 102)⟩,⟨Z2961,(R Z6496 u98 98),Z2961,Z2961⟩⟩,⟨⟨Z244,Z4040,(R Z7404 u88 88),Z244⟩,⟨(R u26 Z1236 26),(R Z4916 u76 76),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2302,Z5964,Z2302,Z2302⟩,⟨Z3203,Z6663,Z3203,Z3203⟩⟩,⟨⟨(R u65 Z446 65),(R Z4196 u20 20),(R Z7533 u88 88),(R u65 Z446 65)⟩,⟨Z1413,(R Z5060 u20 20),Z1413,Z1413⟩,⟨(R u113 Z2532 113),Z6100,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3357,Z6821,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z732 15),Z4536,(R Z7683 u118 118),(R u15 Z732 15)⟩,⟨Z1644,(R Z5236 u20 20),Z1644,Z1644⟩,⟨(R u113 Z2745 113),Z6346,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3614,Z6985,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3861,Z7277,(R u1 Z92 1)⟩,⟨(R Z1018 u88 88),Z4800,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2024,(R Z5702 u112 112),Z2024,Z2024⟩,⟨(R u63 Z3024 63),(R Z6536 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4074 u76 76),Z7441,(R u102 Z291 102)⟩,⟨(R u26 Z1292 26),(R Z4953 u76 76),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2351,(R Z5990 u98 98),Z2351,Z2351⟩,⟨(R u63 Z3241 63),(R Z6711 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4248 u20 20) u124 124),(R (R Z7564 u88 88) u118 118),(R u15 Z531 15)⟩,⟨Z1471,(R Z5098 u112 112),Z1471,Z1471⟩,⟨(R u49 Z2551 49),Z6200,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3437,(R (R Z6846 u98 98) u118 118),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z754 79),Z4640,(R Z7716 u118 118),(R u79 Z754 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5267 u20 20),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u127 Z2834 127),(R Z6376 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3647,(R Z7036 u118 118),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z146,Z3885,(R Z7317 u88 88),Z146⟩,⟨Z1075,Z4838,Z1075,Z1075⟩,⟨(R u102 Z2060 102),(R (R Z5824 u107 107) u112 112),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R Z3097 u44 44),(R Z6566 u98 98),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4116 u76 76) u124 124),(R Z7494 u88 88),(R u79 Z343 79)⟩,⟨Z1341,(R (R Z4996 u76 76) u107 107),Z1341,Z1341⟩,⟨(R u102 Z2394 102),(R Z6023 u118 118),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3262 127),Z6753,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4358,(R Z7593 u98 98),(R u15 Z634 15)⟩,⟨(R u26 Z1507 26),Z5140,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2624 113),Z6244,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3498,(R Z6915 u118 118),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z792 79),Z4706,(R (R Z7752 u98 98) u118 118),(R u79 Z792 79)⟩,⟨(R Z1817 u107 107),Z5431,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2870,Z6404,Z2870,Z2870⟩,⟨Z3703,(R Z7200 u118 118),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3765,Z7227,(R u65 Z23 65)⟩,⟨(R Z939 u20 20),(R Z4743 u76 76),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1897,Z5485,Z1897,Z1897⟩,⟨(R u49 Z2927 49),Z6460,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z211 1),Z4004,Z7363,(R u1 Z211 1)⟩,⟨(R Z1179 u88 88),(R (R Z4899 u112 112) u124 124),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z5870 u112 112),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3182,Z6618,Z3182,Z3182⟩⟩,⟨⟨(R Z400 u88 88),(R Z4174 u112 112),(R Z7519 u88 88),(R Z400 u88 88)⟩,⟨Z1392,(R (R Z5046 u76 76) u107 107),Z1392,Z1392⟩,⟨(R u49 Z2517 49),Z6071,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3320,(R (R Z6796 u88 88) u98 98),Z3320,Z3320⟩⟩,⟨⟨Z691,Z4482,(R Z7649 u98 98),Z691⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5190 u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u100 Z2692 100),Z6304,(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3566,(R Z6961 u98 98),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3826,(R Z7254 u98 98),(R u1 Z42 1)⟩,⟨Z969,Z4765,Z969,Z969⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u118 118),(R Z5640 u107 107),(R (R u102 (R Z1976 u98 98) 102) u118 118),(R (R u102 (R Z1976 u98 98) 102) u118 118)⟩,⟨(R u26 Z2972 26),Z6507,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R Z268 u22 22),Z4048,(R Z7410 u88 88),(R Z268 u22 22)⟩,⟨Z1273,(R Z4920 u76 76),Z1273,Z1273⟩,⟨Z2313,Z5971,Z2313,Z2313⟩,⟨Z3216,Z6672,Z3216,Z3216⟩⟩,⟨⟨(R u26 (R u10 Z462 10) 26),(R Z4210 u20 20),(R Z7542 u88 88),(R u26 (R u10 Z462 10) 26)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R Z5067 u20 20) u107 107),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u113 Z2538 113),(R Z6178 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3375,(R Z6827 u118 118),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z741 15),Z4544,(R Z7687 u118 118),(R u15 Z741 15)⟩,⟨(R Z1654 u88 88),(R Z5247 u20 20),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2774 u38 38),(R Z6352 u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3618,(R Z6994 u98 98),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3868,Z7291,(R u1 Z103 1)⟩,⟨Z1023,(R Z4807 u107 107),Z1023,Z1023⟩,⟨Z2029,(R Z5728 u112 112),Z2029,Z2029⟩,⟨(R u63 Z3035 63),(R Z6543 u98 98),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4080 u76 76),(R Z7450 u98 98),(R u15 Z302 15)⟩,⟨(R u26 Z1297 26),(R Z4961 u76 76),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R (R Z2369 u38 38) u42 42),Z5995,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3249 127),(R Z6717 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u10 Z567 10),Z4318,(R Z7568 u98 98),(R u10 Z567 10)⟩,⟨Z1490,Z5115,Z1490,Z1490⟩,⟨Z2594,Z6208,Z2594,Z2594⟩,⟨Z3456,Z6866,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z759 15),Z4646,(R Z7728 u118 118),(R u15 Z759 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5291 u20 20),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u127 Z2846 127),(R Z6388 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3663,(R Z7178 u98 98),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3930,Z7331,(R (R Z164 u20 20) u36 36)⟩,⟨(R u86 Z1119 86),Z4848,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u102 (R u100 Z2069 100) 102),(R (R Z5833 u112 112) u124 124),(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,⟨(R u63 Z3127 63),Z6572,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z353,(R Z4120 u76 76),(R Z7500 u88 88),Z353⟩,⟨Z1355,(R (R Z5000 u76 76) u124 124),Z1355,Z1355⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6028,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3266 63),Z6761,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4364 u124 124),Z7601,(R u79 Z647 79)⟩,⟨Z1516,(R Z5146 u124 124),Z1516,Z1516⟩,⟨(R u113 Z2635 113),(R Z6255 u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3506,Z6925,Z3506,Z3506⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4714 u112 112) u124 124),(R (R Z7764 u98 98) u118 118),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5439 u112 112),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2875,(R Z6412 u98 98),Z2875,Z2875⟩,⟨Z3724,(R Z7204 u88 88),Z3724,Z3724⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3742,(R Z7209 u88 88),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4724 u124 124),(R Z7792 u118 118),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1863 100),(R Z5450 u112 112),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2902,Z6438,Z2902,Z2902⟩⟩,⟨⟨(R u100 Z180 100),(R Z3974 u76 76),(R Z7343 u98 98),(R u100 Z180 100)⟩,⟨(R (R (R u86 Z1128 86) u88 88) u118 118),Z4856,(R (R (R u86 Z1128 86) u88 88) u118 118),(R (R (R u86 Z1128 86) u88 88) u118 118)⟩,⟨Z2099,(R Z5854 u107 107),Z2099,Z2099⟩,⟨(R u127 Z3151 127),Z6588,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z366,Z4132,(R Z7505 u88 88),Z366⟩,⟨Z1364,(R (R Z5010 u76 76) u124 124),Z1364,Z1364⟩,⟨(R Z2475 u44 44),(R Z6046 u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3271 63),(R Z6777 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4438,Z7631,(R u79 Z659 79)⟩,⟨(R u86 Z1534 86),Z5171,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2658,Z6271,Z2658,Z2658⟩,⟨Z3525,(R Z6944 u118 118),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3793,(R Z7236 u118 118),(R u65 Z28 65)⟩,⟨Z949,(R (R Z4749 u76 76) u124 124),Z949,Z949⟩,⟨(R u102 Z1906 102),(R Z5503 u112 112),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2946 113),Z6482,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4026 u107 107),(R Z7395 u118 118),(R u65 Z226 65)⟩,⟨Z1192,(R (R Z4904 u20 20) u76 76),Z1192,Z1192⟩,⟨Z2204,(R Z5898 u88 88),Z2204,Z2204⟩,⟨Z3195,Z6639,Z3195,Z3195⟩⟩,⟨⟨Z406,(R Z4182 u124 124),(R (R Z7524 u88 88) u98 98),Z406⟩,⟨(R u26 Z1398 26),(R (R Z5051 u76 76) u112 112),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2525 113),Z6090,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3326,(R Z6805 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R Z720 u74 74),(R Z4507 u124 124),Z7659,(R Z720 u74 74)⟩,⟨Z1606,(R Z5211 u20 20),Z1606,Z1606⟩,⟨(R u49 Z2706 49),(R Z6312 u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3579,(R Z6972 u98 98),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3832,(R Z7263 u118 118),(R u65 Z64 65)⟩,⟨Z1005,(R Z4772 u20 20),Z1005,Z1005⟩,⟨Z1989,(R Z5652 u124 124),Z1989,Z1989⟩,⟨(R Z2986 u42 42),(R Z6526 u118 118),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4055 u20 20) u76 76),Z7423,(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1283 u90 90),(R (R Z4929 u20 20) u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2329,Z5978,Z2329,Z2329⟩,⟨(R Z3228 u118 118),(R Z6702 u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R (R u10 Z481 10) u42 42),(R Z4236 u20 20),(R Z7549 u88 88),(R (R u10 Z481 10) u42 42)⟩,⟨Z1452,(R Z5072 u20 20),Z1452,Z1452⟩,⟨(R u49 Z2544 49),Z6188,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3395,Z6833,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z746 79),Z4550,(R Z7694 u98 98),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5257 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6360 u88 88),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3635,(R Z7007 u118 118),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3878,Z7300,(R u65 Z118 65)⟩,⟨(R Z1048 u22 22),Z4812,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2050,Z5744,Z2050,Z2050⟩,⟨(R (R Z3068 u107 107) u124 124),(R Z6556 u98 98),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4104 u76 76),(R Z7484 u118 118),(R u15 Z320 15)⟩,⟨(R u26 Z1303 26),(R Z4979 u76 76),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u106 Z2380 106),Z6008,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3254 127),Z6727,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4327,(R Z7578 u98 98),(R u15 Z619 15)⟩,⟨Z1497,Z5126,Z1497,Z1497⟩,⟨(R u49 Z2606 49),Z6224,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3465,Z6882,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z764 15),(R Z4684 u107 107),(R Z7733 u98 98),(R u15 Z764 15)⟩,⟨(R Z1786 u36 36),(R Z5306 u20 20),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2855,(R (R Z6394 u88 88) u118 118),Z2855,Z2855⟩,⟨Z3684,(R Z7186 u118 118),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3758,(R Z7214 u88 88),(R u1 Z8 1)⟩,⟨(R u86 Z902 86),(R Z4732 u124 124),(R Z7813 u118 118),(R u86 Z902 86)⟩,⟨Z1885,(R Z5458 u107 107),Z1885,Z1885⟩,⟨(R (R Z2909 u88 88) u118 118),Z6448,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨Z194,(R Z3982 u20 20),(R Z7351 u118 118),Z194⟩,⟨Z1154,Z4882,Z1154,Z1154⟩,⟨(R Z2108 u42 42),(R Z5861 u107 107),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3162 127),(R Z6596 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z373,Z4148,(R Z7511 u88 88),Z373⟩,⟨Z1371,(R Z5033 u76 76),Z1371,Z1371⟩,⟨(R Z2479 u44 44),Z6056,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3292 127),(R Z6783 u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u10 Z676 10),(R Z4456 u112 112),Z7639,(R u10 Z676 10)⟩,⟨(R u86 Z1541 86),(R (R Z5181 u107 107) u124 124),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6284,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3540,(R (R Z6949 u88 88) u98 98),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z35,Z3800,Z7245,Z35⟩,⟨Z953,Z4755,Z953,Z953⟩,⟨(R u102 Z1959 102),Z5507,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2955 113),Z6490,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4034 u112 112),(R Z7400 u88 88),(R u65 Z237 65)⟩,⟨(R (R Z1205 u20 20) u22 22),(R Z4910 u76 76),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2295,Z5954,Z2295,Z2295⟩,⟨Z3199,(R Z6647 u118 118),Z3199,Z3199⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4186,(R (R (R Z7529 u88 88) u98 98) u118 118),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u26 Z1406 26),(R Z5055 u76 76),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u113 Z2529 113),(R Z6095 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3352,Z6817,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z726 15),Z4524,(R Z7671 u118 118),(R u15 Z726 15)⟩,⟨Z1629,(R Z5219 u20 20),Z1629,Z1629⟩,⟨(R u113 Z2739 113),Z6340,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3595,Z6979,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3854,Z7274,(R u1 Z89 1)⟩,⟨Z1012,(R Z4781 u20 20),Z1012,Z1012⟩,⟨Z2004,(R Z5685 u124 124),Z2004,Z2004⟩,⟨Z3018,Z6532,Z3018,Z3018⟩⟩,⟨⟨(R u86 Z287 86),(R Z4070 u76 76),(R Z7434 u98 98),(R u86 Z287 86)⟩,⟨(R u26 Z1289 26),(R (R Z4934 u20 20) u76 76),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2345,Z5986,Z2345,Z2345⟩,⟨(R u63 Z3237 63),Z6707,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4240 u20 20) u112 112),(R Z7561 u88 88),(R u15 Z518 15)⟩,⟨Z1468,Z5094,Z1468,Z1468⟩,⟨(R u49 Z2548 49),(R Z6196 u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3417,Z6838,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z750 79),(R Z4634 u112 112),Z7709,(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5264 u20 20) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2814 63),(R Z6368 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3642,Z7031,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3882,(R (R Z7310 u88 88) u98 98),(R u65 Z130 65)⟩,⟨(R u86 Z1057 86),Z4835,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z5750 u124 124),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R Z3094 u44 44),(R (R Z6562 u98 98) u118 118),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4112 u76 76),(R Z7489 u88 88),(R u79 Z335 79)⟩,⟨(R u26 (R u10 Z1307 10) 26),(R Z4988 u76 76),(R u26 (R u10 Z1307 10) 26),(R u26 (R u10 Z1307 10) 26)⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6019,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u127 Z3258 127),(R Z6750 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4354 u112 112),(R Z7586 u118 118),(R u15 Z631 15)⟩,⟨Z1503,Z5135,Z1503,Z1503⟩,⟨(R u113 Z2621 113),Z6232,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3491,(R Z6907 u98 98),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z768 15),(R Z4696 u112 112),(R Z7741 u98 98),(R u15 Z768 15)⟩,⟨(R u100 Z1797 100),(R (R Z5310 u20 20) u124 124),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2863,(R Z6399 u88 88),Z2863,Z2863⟩,⟨Z3691,(R Z7192 u98 98),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,Z7224,(R u65 Z19 65)⟩,⟨Z917,(R Z4738 u76 76),(R Z7849 u118 118),Z917⟩,⟨(R Z1893 u38 38),(R Z5462 u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2920 49),(R Z6456 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3998,(R Z7359 u98 98),(R u1 Z201 1)⟩,⟨Z1174,(R Z4894 u112 112),Z1174,Z1174⟩,⟨Z2128,Z5867,Z2128,Z2128⟩,⟨(R u127 Z3166 127),Z6607,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z378,(R Z4168 u107 107),(R Z7515 u88 88),Z378⟩,⟨Z1388,(R (R (R Z5043 u76 76) u107 107) u112 112),Z1388,Z1388⟩,⟨(R u49 Z2514 49),(R Z6064 u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3317,(R Z6793 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u10 Z688 10),Z4468,(R Z7643 u98 98),(R u10 Z688 10)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5187 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u100 Z2683 100),Z6298,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3546,(R (R Z6957 u88 88) u118 118),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3816,(R Z7249 u98 98),(R u1 Z39 1)⟩,⟨Z965,(R Z4762 u107 107),Z965,Z965⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u118 118),Z5605,(R (R u102 (R Z1973 u98 98) 102) u118 118),(R (R u102 (R Z1973 u98 98) 102) u118 118)⟩,⟨Z2965,Z6499,Z2965,Z2965⟩⟩,⟨⟨Z247,(R Z4042 u124 124),(R Z7407 u88 88),Z247⟩,⟨(R u26 Z1241 26),(R (R Z4917 u76 76) u112 112),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2303,Z5967,Z2303,Z2303⟩,⟨Z3209,Z6664,Z3209,Z3209⟩⟩,⟨⟨(R u65 Z449 65),(R Z4206 u20 20),(R Z7536 u88 88),(R u65 Z449 65)⟩,⟨Z1425,(R Z5061 u20 20),Z1425,Z1425⟩,⟨(R u113 Z2534 113),Z6172,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3359,Z6822,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z734 15),(R Z4538 u112 112),Z7684,(R u15 Z734 15)⟩,⟨Z1645,(R (R Z5243 u20 20) u112 112),Z1645,Z1645⟩,⟨(R Z2750 u118 118),Z6348,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3615,Z6989,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3863,Z7287,(R u1 Z100 1)⟩,⟨(R Z1019 u88 88),Z4801,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2025,(R Z5704 u112 112),Z2025,Z2025⟩,⟨(R u63 Z3025 63),(R Z6538 u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R Z4075 u76 76),Z7443,(R u102 (R u86 Z292 86) 102)⟩,⟨(R u26 Z1293 26),(R Z4954 u76 76),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2352,(R Z5991 u98 98),Z2352,Z2352⟩,⟨(R u63 Z3242 63),(R Z6712 u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4250 u20 20),(R Z7565 u88 88),(R u79 Z550 79)⟩,⟨Z1478,Z5099,Z1478,Z1478⟩,⟨(R u113 Z2569 113),Z6204,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3445,(R Z6847 u98 98),Z3445,Z3445⟩⟩,⟨⟨(R u79 Z755 79),(R Z4641 u124 124),Z7717,(R u79 Z755 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5288 u20 20) u112 112),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u127 Z2837 127),(R Z6377 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3649,(R Z7174 u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z152,Z3886,(R (R Z7318 u88 88) u118 118),Z152⟩,⟨(R u86 Z1107 86),(R Z4845 u112 112),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u100 Z2062 100),(R Z5828 u112 112),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z3124,(R Z6567 u98 98),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z344 79),(R Z4117 u76 76),(R Z7497 u88 88),(R u79 Z344 79)⟩,⟨Z1343,(R Z4997 u76 76),Z1343,Z1343⟩,⟨Z2401,(R Z6024 u118 118),Z2401,Z2401⟩,⟨(R u127 Z3263 127),(R Z6754 u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z643,Z4360,(R Z7594 u98 98),Z643⟩,⟨Z1510,(R Z5142 u107 107),Z1510,Z1510⟩,⟨(R u113 Z2632 113),Z6246,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3500,(R Z6918 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z4708,(R Z7753 u98 98),(R (R Z810 u76 76) u112 112)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z5432,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨Z2871,Z6406,Z2871,Z2871⟩,⟨Z3716,Z7201,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3767,(R Z7228 u98 98),(R u65 Z24 65)⟩,⟨(R Z940 u20 20),(R (R Z4745 u76 76) u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1899 102),(R Z5486 u124 124),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2929 49),Z6464,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z212 1),Z4006,(R Z7368 u118 118),(R u1 Z212 1)⟩,⟨(R Z1180 u88 88),(R Z4900 u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u106 Z2168 106),(R (R Z5871 u112 112) u124 124),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3185,Z6620,Z3185,Z3185⟩⟩,⟨⟨(R Z402 u88 88),(R Z4176 u112 112),(R (R Z7520 u88 88) u118 118),(R Z402 u88 88)⟩,⟨Z1393,(R (R Z5047 u76 76) u112 112),Z1393,Z1393⟩,⟨(R u49 Z2518 49),Z6075,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3321,(R Z6797 u88 88),Z3321,Z3321⟩⟩,⟨⟨Z695,(R Z4498 u112 112),(R (R Z7650 u98 98) u118 118),Z695⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5191,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2695 u124 124),Z6306,(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3572,Z6964,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3828,(R (R Z7255 u98 98) u118 118),(R u10 (R u1 Z43 1) 10)⟩,⟨Z998,(R Z4766 u124 124),Z998,Z998⟩,⟨Z1977,(R Z5647 u112 112),Z1977,Z1977⟩,⟨Z2976,Z6512,Z2976,Z2976⟩⟩,⟨⟨(R Z269 u38 38),(R Z4049 u76 76),Z7411,(R Z269 u38 38)⟩,⟨Z1274,(R (R Z4922 u20 20) u76 76),Z1274,Z1274⟩,⟨Z2314,Z5972,Z2314,Z2314⟩,⟨Z3222,Z6692,Z3222,Z3222⟩⟩,⟨⟨(R u26 (R u10 Z465 10) 26),(R Z4211 u20 20),(R Z7543 u88 88),(R u26 (R u10 Z465 10) 26)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z5068 u20 20),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u113 Z2540 113),(R Z6180 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3378,Z6828,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z742 79),(R Z4545 u124 124),(R Z7688 u98 98),(R u79 Z742 79)⟩,⟨Z1655,(R Z5253 u20 20),Z1655,Z1655⟩,⟨(R Z2775 u22 22),(R Z6354 u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3619,(R Z6998 u98 98),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3873,(R Z7292 u118 118),(R u1 Z104 1)⟩,⟨Z1037,Z4808,Z1037,Z1037⟩,⟨Z2030,Z5729,Z2030,Z2030⟩,⟨(R u63 Z3036 63),(R Z6544 u98 98),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4090 u76 76),(R (R Z7451 u98 98) u118 118),(R u15 Z308 15)⟩,⟨(R u26 (R u10 Z1298 10) 26),(R (R Z4962 u76 76) u112 112),(R u26 (R u10 Z1298 10) 26),(R u26 (R u10 Z1298 10) 26)⟩,⟨(R (R Z2370 u38 38) u42 42),Z5996,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3250 127),Z6719,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u10 Z576 10),Z4319,Z7571,(R u10 Z576 10)⟩,⟨Z1491,Z5116,Z1491,Z1491⟩,⟨(R u49 Z2595 49),Z6212,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3458,(R Z6867 u118 118),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z760 15),Z4648,Z7729,(R u15 Z760 15)⟩,⟨Z1765,(R (R (R Z5299 u20 20) u107 107) u112 112),Z1765,Z1765⟩,⟨(R u127 Z2847 127),(R Z6389 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3665,Z7179,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3931,Z7332,(R (R Z165 u20 20) u36 36)⟩,⟨(R (R u86 Z1123 86) u88 88),Z4851,(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨(R u102 Z2072 102),(R Z5834 u112 112),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u63 Z3128 63),Z6575,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z354,(R Z4122 u20 20),(R Z7501 u88 88),Z354⟩,⟨Z1356,(R Z5001 u76 76),Z1356,Z1356⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6034,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3267 63),(R Z6762 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4366,Z7608,(R u79 Z648 79)⟩,⟨(R u26 Z1519 26),Z5147,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2636 113),(R Z6256 u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3517,Z6929,Z3517,Z3517⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4716 u112 112) u124 124),(R (R Z7766 u98 98) u118 118),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5440,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2878,Z6416,Z2878,Z2878⟩,⟨Z3733,(R (R Z7205 u88 88) u98 98),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3745,(R Z7211 u88 88),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4726,(R Z7794 u118 118),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5451,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R Z2906 u118 118),Z6440,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u100 Z183 100),(R Z3976 u76 76),Z7344,(R u100 Z183 100)⟩,⟨Z1129,(R Z4857 u124 124),Z1129,Z1129⟩,⟨(R Z2104 u42 42),(R (R Z5857 u107 107) u112 112),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3152 127),Z6591,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z367,Z4140,(R Z7508 u88 88),Z367⟩,⟨Z1366,(R (R Z5030 u76 76) u107 107),Z1366,Z1366⟩,⟨(R Z2476 u44 44),(R Z6048 u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3272 63),(R Z6779 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4446 u107 107),(R Z7632 u118 118),(R u79 Z660 79)⟩,⟨(R u86 Z1535 86),(R Z5178 u107 107),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2668 u36 36),Z6272,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3536,(R Z6946 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3794,Z7237,(R u65 Z31 65)⟩,⟨Z950,(R Z4750 u76 76),Z950,Z950⟩,⟨Z1923,(R (R Z5504 u112 112) u124 124),Z1923,Z1923⟩,⟨(R u113 Z2947 113),Z6484,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4028 u107 107),(R Z7397 u118 118),(R u65 Z227 65)⟩,⟨Z1202,(R Z4906 u76 76),Z1202,Z1202⟩,⟨Z2205,Z5906,Z2205,Z2205⟩,⟨Z3196,Z6640,Z3196,Z3196⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R Z4183 u124 124),(R (R Z7525 u88 88) u98 98),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1400,(R (R (R Z5052 u76 76) u112 112) u124 124),Z1400,Z1400⟩,⟨(R u113 Z2526 113),Z6091,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3327,Z6807,Z3327,Z3327⟩⟩,⟨⟨Z721,(R Z4508 u124 124),Z7660,Z721⟩,⟨Z1617,(R Z5214 u20 20),Z1617,Z1617⟩,⟨(R u49 Z2707 49),Z6316,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3589,Z6974,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3843,Z7265,(R u65 Z67 65)⟩,⟨Z1006,(R Z4773 u20 20),Z1006,Z1006⟩,⟨Z1990,Z5660,Z1990,Z1990⟩,⟨(R u106 Z2997 106),(R Z6527 u118 118),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z4056 u20 20) u76 76),(R Z7424 u98 98),(R u102 Z277 102)⟩,⟨(R Z1285 u90 90),(R (R (R Z4931 u20 20) u76 76) u107 107),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2342,Z5980,Z2342,Z2342⟩,⟨(R Z3229 u118 118),(R Z6703 u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z512,(R (R Z4237 u20 20) u112 112),(R (R Z7550 u88 88) u118 118),Z512⟩,⟨Z1464,Z5089,Z1464,Z1464⟩,⟨(R u49 Z2545 49),Z6190,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3397,Z6835,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z747 79),Z4552,(R (R Z7695 u98 98) u118 118),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5260 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2806,(R (R Z6362 u88 88) u98 98),Z2806,Z2806⟩,⟨Z3637,Z7019,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3879,(R Z7307 u88 88),(R u65 Z126 65)⟩,⟨(R u86 Z1051 86),Z4827,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5745 u124 124),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z3082,(R Z6558 u98 98),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4106 u76 76) u112 112),(R Z7486 u118 118),(R u79 Z328 79)⟩,⟨(R u26 (R u10 Z1304 10) 26),(R Z4980 u76 76),(R u26 (R u10 Z1304 10) 26),(R u26 (R u10 Z1304 10) 26)⟩,⟨(R u106 Z2381 106),Z6016,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3255 127),Z6728,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4328,Z7581,(R u15 Z621 15)⟩,⟨Z1499,Z5127,Z1499,Z1499⟩,⟨(R u49 Z2608 49),(R Z6226 u118 118),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3467,(R Z6883 u118 118),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4688 u107 107) u124 124),(R Z7734 u98 98),(R u15 Z765 15)⟩,⟨(R Z1787 u36 36),(R (R Z5307 u20 20) u112 112),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2859,(R (R Z6396 u88 88) u118 118),Z2859,Z2859⟩,⟨Z3686,(R Z7188 u88 88),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3759,Z7216,(R u1 Z9 1)⟩,⟨(R u86 Z903 86),(R Z4733 u76 76),(R Z7830 u118 118),(R u86 Z903 86)⟩,⟨Z1886,Z5459,Z1886,Z1886⟩,⟨(R Z2910 u88 88),Z6450,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u1 Z195 1),(R Z3984 u20 20),(R Z7353 u98 98),(R u1 Z195 1)⟩,⟨Z1167,(R (R Z4890 u107 107) u112 112),Z1167,Z1167⟩,⟨(R u106 Z2115 106),(R Z5863 u112 112),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3163 127),Z6599,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z374,Z4158,(R (R Z7512 u88 88) u98 98),Z374⟩,⟨Z1375,(R (R Z5034 u76 76) u124 124),Z1375,Z1375⟩,⟨(R u49 Z2509 49),Z6060,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3294 127),Z6786,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u10 Z678 10),Z4458,Z7640,(R u10 Z678 10)⟩,⟨Z1542,(R Z5182 u107 107),Z1542,Z1542⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6288 u118 118),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3542,(R Z6952 u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3810,(R Z7246 u118 118),(R u1 Z36 1)⟩,⟨Z960,Z4756,Z960,Z960⟩,⟨(R u102 Z1965 102),(R Z5508 u124 124),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u113 Z2956 113),Z6492,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4036 u112 112),(R (R Z7401 u88 88) u98 98),(R u65 Z238 65)⟩,⟨(R (R Z1208 u20 20) u22 22),(R Z4913 u76 76),(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨Z2300,Z5956,Z2300,Z2300⟩,⟨Z3200,Z6651,Z3200,Z3200⟩⟩,⟨⟨(R u1 Z423 1),Z4188,(R (R Z7530 u88 88) u98 98),(R u1 Z423 1)⟩,⟨(R u26 Z1407 26),(R (R Z5056 u76 76) u124 124),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u113 Z2530 113),(R Z6096 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3353,Z6818,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z730 15),(R Z4532 u107 107),Z7672,(R u15 Z730 15)⟩,⟨Z1630,(R (R Z5220 u20 20) u124 124),Z1630,Z1630⟩,⟨(R u113 Z2743 113),(R Z6342 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3596,(R Z6980 u118 118),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3858,Z7275,(R u1 Z90 1)⟩,⟨Z1016,(R (R Z4782 u20 20) u124 124),Z1016,Z1016⟩,⟨Z2006,(R Z5700 u124 124),Z2006,Z2006⟩,⟨(R u63 Z3019 63),(R Z6534 u98 98),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4072 u76 76),Z7436,(R u102 Z288 102)⟩,⟨(R u26 Z1290 26),(R (R (R Z4935 u20 20) u76 76) u124 124),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2347,Z5987,Z2347,Z2347⟩,⟨(R u63 Z3238 63),Z6708,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4242 u20 20),(R (R Z7562 u88 88) u118 118),(R u15 Z519 15)⟩,⟨Z1469,(R Z5096 u107 107),Z1469,Z1469⟩,⟨(R u49 Z2549 49),Z6198,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3420,(R Z6841 u98 98),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z751 79),(R Z4636 u112 112),Z7714,(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5265 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2815 63),(R Z6370 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3644,(R Z7034 u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z139,Z3883,(R Z7311 u88 88),Z139⟩,⟨(R u86 Z1058 86),(R Z4836 u124 124),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u102 (R u100 Z2057 100) 102),Z5751,(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨(R Z3095 u44 44),(R (R Z6563 u98 98) u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4114 u76 76) u124 124),(R Z7490 u88 88),(R u79 Z340 79)⟩,⟨(R u26 (R u10 Z1308 10) 26),(R (R Z4989 u76 76) u124 124),(R u26 (R u10 Z1308 10) 26),(R u26 (R u10 Z1308 10) 26)⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6020,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u127 Z3260 127),Z6751,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4355 u112 112),Z7587,(R u15 Z632 15)⟩,⟨Z1504,(R Z5136 u124 124),Z1504,Z1504⟩,⟨(R u113 Z2622 113),Z6236,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3495,Z6910,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z786 79),Z4698,(R (R Z7746 u98 98) u118 118),(R u79 Z786 79)⟩,⟨(R u100 Z1798 100),(R Z5311 u20 20),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2865,(R Z6400 u88 88),Z2865,Z2865⟩,⟨Z3697,Z7195,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R Z7225 u118 118),(R u65 Z20 65)⟩,⟨Z934,(R Z4739 u76 76),(R Z7852 u118 118),Z934⟩,⟨(R Z1894 u38 38),Z5463,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2921 49),Z6458,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z206 1),Z4000,(R (R Z7360 u98 98) u118 118),(R u1 Z206 1)⟩,⟨(R Z1176 u88 88),Z4897,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2135 u107 107),(R Z5868 u124 124),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨Z3175,Z6615,Z3175,Z3175⟩⟩,⟨⟨Z383,Z4170,(R Z7516 u88 88),Z383⟩,⟨Z1389,(R (R Z5044 u76 76) u107 107),Z1389,Z1389⟩,⟨(R u49 Z2515 49),Z6067,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3318,(R Z6794 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u10 Z689 10),Z4470,(R Z7645 u98 98),(R u10 Z689 10)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5188 u112 112) u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u100 Z2685 100),Z6300,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3547,(R Z6958 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3817,(R Z7250 u98 98),(R u10 (R u1 Z40 1) 10)⟩,⟨Z966,Z4763,Z966,Z966⟩,⟨(R (R u102 Z1974 102) u118 118),(R Z5606 u124 124),(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨Z2966,Z6500,Z2966,Z2966⟩⟩,⟨⟨Z249,(R Z4044 u124 124),(R Z7408 u88 88),Z249⟩,⟨(R u26 Z1242 26),(R Z4918 u76 76),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2304,Z5968,Z2304,Z2304⟩,⟨Z3210,(R Z6667 u118 118),Z3210,Z3210⟩⟩,⟨⟨(R u65 Z452 65),(R Z4208 u20 20),(R (R Z7537 u88 88) u118 118),(R u65 Z452 65)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5062 u20 20),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u113 Z2535 113),Z6174,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3372,Z6825,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z735 15),(R Z4540 u112 112),(R Z7685 u118 118),(R u15 Z735 15)⟩,⟨Z1651,(R Z5244 u20 20),Z1651,Z1651⟩,⟨Z2755,(R Z6349 u88 88),Z2755,Z2755⟩,⟨Z3616,(R Z6990 u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3864,(R Z7288 u118 118),(R u1 Z101 1)⟩,⟨(R Z1021 u88 88),Z4802,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2027,(R Z5705 u124 124),Z2027,Z2027⟩,⟨(R u63 Z3030 63),(R Z6539 u98 98),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R Z4076 u76 76),(R Z7444 u98 98),(R u102 (R u86 Z293 86) 102)⟩,⟨(R u26 (R u10 Z1294 10) 26),(R Z4955 u76 76),(R u26 (R u10 Z1294 10) 26),(R u26 (R u10 Z1294 10) 26)⟩,⟨Z2358,(R Z5992 u98 98),Z2358,Z2358⟩,⟨(R u63 Z3247 63),Z6715,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4252 u20 20),(R (R Z7566 u88 88) u118 118),(R u79 Z555 79)⟩,⟨Z1479,(R Z5100 u124 124),Z1479,Z1479⟩,⟨(R u113 Z2571 113),Z6206,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3451,(R Z6854 u118 118),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z757 79),(R Z4642 u124 124),Z7720,(R u79 Z757 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5289 u20 20),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u127 Z2840 127),(R Z6379 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3651,Z7175,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3903,(R Z7319 u88 88),(R Z162 u20 20)⟩,⟨(R u86 Z1108 86),Z4846,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2066,Z5829,Z2066,Z2066⟩,⟨(R u63 Z3125 63),(R Z6568 u98 98),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4118 u76 76),(R Z7498 u88 88),(R u79 Z346 79)⟩,⟨Z1344,(R (R Z4998 u76 76) u112 112),Z1344,Z1344⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6026,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3264,Z6757,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z645 79),(R Z4361 u124 124),(R (R Z7595 u98 98) u118 118),(R u79 Z645 79)⟩,⟨(R u26 Z1512 26),(R Z5144 u112 112),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2633 113),Z6248,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3501,Z6921,Z3501,Z3501⟩⟩,⟨⟨Z811,(R Z4710 u112 112),(R (R Z7757 u98 98) u118 118),Z811⟩,⟨(R u100 Z1850 100),Z5435,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2872,Z6408,Z2872,Z2872⟩,⟨Z3719,(R Z7202 u88 88),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3769,Z7229,(R u65 Z25 65)⟩,⟨(R Z941 u20 20),(R Z4746 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z1900 102),(R Z5496 u107 107),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2932 49),Z6467,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z213 1),Z4008,Z7373,(R u1 Z213 1)⟩,⟨Z1181,(R Z4901 u124 124),Z1181,Z1181⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z5872 u124 124),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z3188,(R Z6623 u118 118),Z3188,Z3188⟩⟩,⟨⟨(R Z403 u88 88),Z4178,(R Z7521 u88 88),(R Z403 u88 88)⟩,⟨Z1394,(R Z5048 u76 76),Z1394,Z1394⟩,⟨(R u49 Z2519 49),Z6080,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3322,(R Z6799 u88 88),Z3322,Z3322⟩⟩,⟨⟨Z717,Z4502,(R Z7651 u98 98),Z717⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5192 u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2700,Z6308,Z2700,Z2700⟩,⟨Z3574,(R Z6969 u118 118),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3829,(R Z7256 u98 98),(R u10 (R u1 Z44 1) 10)⟩,⟨Z999,Z4767,Z999,Z999⟩,⟨Z1978,(R (R Z5648 u112 112) u124 124),Z1978,Z1978⟩,⟨(R u26 Z2978 26),Z6520,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4050 u76 76),(R Z7413 u98 98),(R (R Z270 u22 22) u38 38)⟩,⟨Z1277,(R (R Z4924 u20 20) u76 76),Z1277,Z1277⟩,⟨Z2318,(R Z5974 u88 88),Z2318,Z2318⟩,⟨(R Z3224 u118 118),(R Z6695 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u26 (R u10 Z471 10) 26),(R Z4212 u20 20),(R (R Z7544 u88 88) u118 118),(R u26 (R u10 Z471 10) 26)⟩,⟨(R (R Z1445 u76 76) u124 124),(R (R Z5069 u20 20) u112 112),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨Z2541,Z6182,Z2541,Z2541⟩,⟨Z3380,(R Z6829 u98 98),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z743 79),(R Z4546 u124 124),(R Z7689 u98 98),(R u79 Z743 79)⟩,⟨(R Z1656 u88 88),(R (R Z5254 u20 20) u112 112),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6356 u88 88),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3620,(R (R Z6999 u98 98) u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3874,(R Z7293 u88 88),(R u65 Z115 65)⟩,⟨Z1038,(R Z4809 u112 112),Z1038,Z1038⟩,⟨Z2038,(R Z5730 u124 124),Z2038,Z2038⟩,⟨(R u63 Z3037 63),(R Z6547 u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4092 u76 76),Z7471,(R u15 Z309 15)⟩,⟨(R u26 Z1299 26),(R Z4963 u76 76),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R (R Z2373 u38 38) u42 42),Z6000,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3251 127),Z6720,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u10 Z579 10),Z4322,Z7575,(R u10 Z579 10)⟩,⟨Z1494,(R Z5123 u112 112),Z1494,Z1494⟩,⟨(R u49 Z2596 49),Z6218,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3460,Z6868,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4678 u107 107) u112 112),(R Z7730 u118 118),(R u15 Z761 15)⟩,⟨Z1782,(R (R Z5300 u20 20) u107 107),Z1782,Z1782⟩,⟨(R u127 Z2849 127),(R Z6390 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3668,Z7180,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3943,(R Z7333 u98 98),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R (R u86 Z1124 86) u88 88) u118 118),(R Z4853 u107 107),(R (R (R u86 Z1124 86) u88 88) u118 118),(R (R (R u86 Z1124 86) u88 88) u118 118)⟩,⟨Z2083,(R Z5835 u124 124),Z2083,Z2083⟩,⟨(R u63 Z3136 63),Z6579,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z359,(R Z4124 u20 20),(R (R Z7502 u88 88) u98 98),Z359⟩,⟨Z1361,(R (R Z5006 u76 76) u107 107),Z1361,Z1361⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6036,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3268 63),Z6763,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4368,Z7617,(R u79 Z656 79)⟩,⟨(R u86 Z1528 86),(R Z5168 u112 112),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2645,Z6260,Z2645,Z2645⟩,⟨Z3519,(R Z6930 u118 118),Z3519,Z3519⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4718 u112 112),(R Z7767 u98 98),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1854 100),(R Z5441 u124 124),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2883,Z6420,Z2883,Z2883⟩,⟨Z3735,(R Z7206 u88 88),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3746,(R Z7212 u88 88),(R u1 Z6 1)⟩,⟨Z864,Z4728,(R Z7796 u118 118),Z864⟩,⟨(R u100 (R Z1867 u98 98) 100),(R Z5452 u124 124),(R u100 (R Z1867 u98 98) 100),(R u100 (R Z1867 u98 98) 100)⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z6442 u118 118),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u100 Z186 100),Z3978,Z7346,(R u100 Z186 100)⟩,⟨Z1130,Z4858,Z1130,Z1130⟩,⟨(R Z2105 u42 42),(R (R (R Z5858 u107 107) u112 112) u124 124),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3153 127),Z6592,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z369,Z4142,(R Z7509 u88 88),Z369⟩,⟨Z1369,(R Z5031 u76 76),Z1369,Z1369⟩,⟨(R Z2477 u44 44),Z6052,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3273 63),Z6781,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z669,Z4452,(R Z7633 u98 98),Z669⟩,⟨Z1536,(R (R Z5179 u107 107) u112 112),Z1536,Z1536⟩,⟨(R Z2669 u20 20),Z6280,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3538,(R Z6947 u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3795,(R Z7238 u98 98),(R u65 Z32 65)⟩,⟨Z951,(R Z4751 u20 20),Z951,Z951⟩,⟨(R u102 Z1952 102),(R Z5505 u112 112),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u113 Z2952 113),(R Z6486 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4030,(R Z7398 u88 88),(R u65 Z232 65)⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z4908 u76 76),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R Z2212 u44 44),Z5918,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3197,Z6643,Z3197,Z3197⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4184 u124 124),(R (R Z7527 u88 88) u98 98),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1401,(R (R Z5053 u76 76) u112 112),Z1401,Z1401⟩,⟨(R u113 Z2527 113),Z6092,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3328,(R Z6808 u98 98),Z3328,Z3328⟩⟩,⟨⟨(R Z722 u74 74),Z4510,Z7669,(R Z722 u74 74)⟩,⟨Z1627,(R (R Z5216 u20 20) u107 107),Z1627,Z1627⟩,⟨(R u49 Z2719 49),Z6336,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3591,Z6975,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3847,Z7269,(R (R Z87 u74 74) u98 98)⟩,⟨Z1010,(R Z4776 u20 20),Z1010,Z1010⟩,⟨Z2001,(R Z5661 u124 124),Z2001,Z2001⟩,⟨(R u106 Z3008 106),(R Z6528 u118 118),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R Z4062 u76 76),Z7427,(R u102 (R u86 Z283 86) 102)⟩,⟨(R Z1286 u90 90),(R (R Z4932 u20 20) u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2343,Z5984,Z2343,Z2343⟩,⟨(R u63 Z3233 63),(R Z6704 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4238 u20 20) u112 112),(R Z7551 u88 88),(R u15 Z513 15)⟩,⟨Z1465,Z5090,Z1465,Z1465⟩,⟨(R u49 Z2546 49),Z6192,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3399,Z6836,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z748 79),(R Z4628 u107 107),(R Z7696 u98 98),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5262 u20 20) u107 107),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2808 63),(R (R Z6363 u88 88) u98 98),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3639,(R Z7020 u118 118),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3880,(R Z7308 u88 88),(R u65 Z127 65)⟩,⟨(R u86 Z1052 86),(R Z4832 u107 107),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5747 u112 112),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z3086,(R Z6559 u98 98),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4108 u76 76) u112 112),Z7487,(R u79 Z331 79)⟩,⟨(R u26 (R u10 Z1305 10) 26),(R (R Z4985 u76 76) u107 107),(R u26 (R u10 Z1305 10) 26),(R u26 (R u10 Z1305 10) 26)⟩,⟨(R u102 Z2382 102),Z6017,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3256 127),(R Z6729 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4348 u107 107),Z7584,(R u15 Z622 15)⟩,⟨Z1500,Z5133,Z1500,Z1500⟩,⟨(R u49 Z2609 49),(R Z6228 u118 118),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3488,(R Z6903 u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z766 15),(R Z4692 u107 107),(R Z7737 u98 98),(R u15 Z766 15)⟩,⟨(R Z1788 u36 36),(R (R (R Z5308 u20 20) u112 112) u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2860,(R Z6397 u88 88),Z2860,Z2860⟩,⟨Z3688,Z7189,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3760,(R Z7217 u98 98),(R u1 Z12 1)⟩,⟨(R u86 Z909 86),(R (R Z4734 u20 20) u76 76),Z7831,(R u86 Z909 86)⟩,⟨Z1891,(R Z5460 u112 112),Z1891,Z1891⟩,⟨(R (R Z2911 u88 88) u118 118),Z6452,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u1 Z199 1),Z3990,(R Z7355 u98 98),(R u1 Z199 1)⟩,⟨Z1168,(R Z4891 u107 107),Z1168,Z1168⟩,⟨(R u106 Z2116 106),(R (R Z5864 u112 112) u124 124),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3164 127),Z6600,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z375,Z4160,(R Z7513 u88 88),Z375⟩,⟨Z1376,(R Z5035 u76 76),Z1376,Z1376⟩,⟨(R u49 Z2510 49),(R Z6062 u98 98),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3299 127),Z6790,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u10 Z682 10),(R Z4462 u124 124),(R Z7641 u118 118),(R u10 Z682 10)⟩,⟨(R u86 Z1546 86),Z5184,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6292,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3543,(R Z6955 u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3811,Z7247,(R u10 (R u1 Z37 1) 10)⟩,⟨Z961,Z4757,Z961,Z961⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u118 118),(R Z5596 u124 124),(R (R u102 (R Z1971 u98 98) 102) u118 118),(R (R u102 (R Z1971 u98 98) 102) u118 118)⟩,⟨(R u113 Z2958 113),(R Z6494 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4038,(R Z7403 u88 88),(R u65 Z239 65)⟩,⟨Z1235,(R (R Z4915 u76 76) u107 107),Z1235,Z1235⟩,⟨Z2301,Z5962,Z2301,Z2301⟩,⟨Z3201,Z6660,Z3201,Z3201⟩⟩,⟨⟨(R u1 Z424 1),(R Z4194 u20 20),(R Z7532 u88 88),(R u1 Z424 1)⟩,⟨(R u26 Z1410 26),(R Z5058 u20 20),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2531 113),Z6098,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3355,(R Z6819 u98 98),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z731 15),Z4534,Z7682,(R u15 Z731 15)⟩,⟨Z1631,(R Z5221 u20 20),Z1631,Z1631⟩,⟨(R u113 Z2744 113),(R Z6343 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3613,Z6981,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3860,(R Z7276 u118 118),(R u1 Z91 1)⟩,⟨(R Z1017 u88 88),(R Z4783 u20 20),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2013,Z5701,Z2013,Z2013⟩,⟨(R u63 Z3023 63),(R Z6535 u98 98),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R Z4073 u76 76),Z7437,(R u102 (R u86 Z289 86) 102)⟩,⟨(R u26 (R u10 Z1291 10) 26),(R (R Z4936 u20 20) u76 76),(R u26 (R u10 Z1291 10) 26),(R u26 (R u10 Z1291 10) 26)⟩,⟨Z2348,Z5988,Z2348,Z2348⟩,⟨(R u63 Z3240 63),(R Z6710 u118 118),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4244 u20 20),(R Z7563 u88 88),(R u15 Z524 15)⟩,⟨Z1470,Z5097,Z1470,Z1470⟩,⟨(R u49 Z2550 49),Z6199,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3434,(R Z6844 u98 98),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z753 79),Z4638,Z7715,(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5266 u20 20) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2826 63),(R Z6372 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3645,Z7035,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z141,Z3884,(R Z7313 u88 88),Z141⟩,⟨Z1063,Z4837,Z1063,Z1063⟩,⟨(R u102 Z2059 102),(R Z5823 u107 107),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R Z3096 u44 44),(R (R Z6564 u98 98) u118 118),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4115 u76 76) u124 124),(R (R Z7491 u88 88) u98 98),(R u79 Z341 79)⟩,⟨(R u26 Z1310 26),(R Z4990 u76 76),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u106 Z2393 106),(R Z6022 u118 118),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3261 127),Z6752,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4356 u112 112),(R Z7590 u98 98),(R u15 Z633 15)⟩,⟨(R u26 Z1506 26),Z5137,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2623 113),(R Z6240 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3496,Z6914,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z787 79),(R Z4704 u124 124),(R Z7751 u98 98),(R u79 Z787 79)⟩,⟨(R u100 Z1801 100),(R (R Z5312 u20 20) u124 124),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2866,Z6402,Z2866,Z2866⟩,⟨Z3699,Z7199,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3764,Z7226,(R u65 Z21 65)⟩,⟨(R Z938 u20 20),(R Z4740 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1896 u38 38),(R Z5484 u112 112),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2926 49),Z6459,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z207 1),Z4002,(R Z7361 u98 98),(R u1 Z207 1)⟩,⟨(R Z1177 u88 88),(R Z4898 u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R (R Z5869 u112 112) u124 124),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z3177,Z6616,Z3177,Z3177⟩⟩,⟨⟨Z394,Z4172,(R Z7518 u88 88),Z394⟩,⟨Z1390,(R (R (R Z5045 u76 76) u107 107) u124 124),Z1390,Z1390⟩,⟨(R u49 Z2516 49),Z6068,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3319,(R Z6795 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u10 Z690 10),Z4472,(R Z7648 u98 98),(R u10 Z690 10)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5189 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u100 Z2689 100),Z6302,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3551,Z6959,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,(R Z7253 u98 98),(R u1 Z41 1)⟩,⟨Z967,(R Z4764 u112 112),Z967,Z967⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u118 118),(R (R Z5639 u107 107) u112 112),(R (R u102 (R Z1975 u98 98) 102) u118 118),(R (R u102 (R Z1975 u98 98) 102) u118 118)⟩,⟨(R u26 Z2969 26),Z6504,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨Z258,Z4046,(R (R Z7409 u88 88) u118 118),Z258⟩,⟨Z1254,(R (R Z4919 u76 76) u124 124),Z1254,Z1254⟩,⟨Z2312,Z5970,Z2312,Z2312⟩,⟨Z3215,(R Z6668 u118 118),Z3215,Z3215⟩⟩,⟨⟨(R Z455 u74 74),(R Z4209 u20 20),(R Z7538 u88 88),(R Z455 u74 74)⟩,⟨(R (R Z1442 u90 90) u124 124),(R Z5065 u20 20),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R u113 Z2537 113),Z6176,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3373,Z6826,Z3373,Z3373⟩⟩,⟨⟨(R u15 Z737 15),Z4542,Z7686,(R u15 Z737 15)⟩,⟨(R Z1653 u88 88),(R (R Z5245 u20 20) u124 124),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2764,(R Z6350 u88 88),Z2764,Z2764⟩,⟨Z3617,(R Z6992 u98 98),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3866,(R Z7290 u118 118),(R u1 Z102 1)⟩,⟨(R Z1022 u88 88),Z4805,(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2028,(R Z5707 u124 124),Z2028,Z2028⟩,⟨(R u63 Z3031 63),(R Z6540 u98 98),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z300,(R Z4078 u76 76),(R Z7446 u98 98),Z300⟩,⟨(R u26 (R u10 Z1296 10) 26),(R (R Z4960 u76 76) u107 107),(R u26 (R u10 Z1296 10) 26),(R u26 (R u10 Z1296 10) 26)⟩,⟨Z2364,Z5994,Z2364,Z2364⟩,⟨(R u127 Z3248 127),Z6716,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),Z4317,Z7567,(R (R Z562 u76 76) u107 107)⟩,⟨Z1480,Z5101,Z1480,Z1480⟩,⟨(R u113 Z2576 113),Z6207,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3452,(R Z6861 u118 118),Z3452,Z3452⟩⟩,⟨⟨Z758,(R Z4644 u124 124),Z7727,Z758⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5290 u20 20) u124 124),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u127 Z2841 127),(R Z6380 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3661,Z7176,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z3907 u20 20),Z7325,(R Z163 u36 36)⟩,⟨(R u86 Z1110 86),(R Z4847 u124 124),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u102 (R u100 Z2068 100) 102),(R Z5830 u124 124),(R u102 (R u100 Z2068 100) 102),(R u102 (R u100 Z2068 100) 102)⟩,⟨(R u63 Z3126 63),Z6571,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z349,(R Z4119 u76 76),(R (R Z7499 u88 88) u118 118),Z349⟩,⟨Z1350,(R Z4999 u76 76),Z1350,Z1350⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6027,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3265 63),Z6760,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4362 u124 124),(R Z7596 u98 98),(R u79 Z646 79)⟩,⟨(R u26 Z1513 26),Z5145,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2634 113),Z6252,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3505,Z6923,Z3505,Z3505⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4712 u112 112),(R Z7763 u98 98),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1851 100),Z5438,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2873,(R Z6410 u98 98),Z2873,Z2873⟩,⟨Z3722,(R Z7203 u88 88),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3773,Z7231,(R u65 Z26 65)⟩,⟨Z943,(R (R Z4747 u76 76) u112 112),Z943,Z943⟩,⟨(R u102 Z1901 102),Z5500,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2940 113),Z6472,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4018,Z7380,(R u65 Z221 65)⟩,⟨Z1190,Z4902,Z1190,Z1190⟩,⟨(R u106 (R (R Z2187 u74 74) u98 98) 106),Z5886,(R u106 (R (R Z2187 u74 74) u98 98) 106),(R u106 (R (R Z2187 u74 74) u98 98) 106)⟩,⟨Z3191,Z6628,Z3191,Z3191⟩⟩,⟨⟨(R Z404 u88 88),Z4180,(R (R Z7522 u88 88) u98 98),(R Z404 u88 88)⟩,⟨(R u26 Z1395 26),(R (R Z5049 u76 76) u124 124),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u49 Z2522 49),Z6087,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3324,(R Z6803 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R Z718 u74 74),(R Z4505 u124 124),Z7653,(R Z718 u74 74)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5209 u20 20),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2701 49),(R Z6310 u98 98),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3575,Z6970,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,Z7258,(R u1 Z45 1)⟩,⟨Z1000,(R Z4769 u20 20),Z1000,Z1000⟩,⟨Z1980,(R Z5650 u124 124),Z1980,Z1980⟩,⟨(R u26 Z2980 26),Z6522,(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4052 u76 76),Z7416,(R (R Z271 u22 22) u38 38)⟩,⟨Z1280,(R (R Z4925 u20 20) u76 76),Z1280,Z1280⟩,⟨Z2319,(R Z5975 u88 88),Z2319,Z2319⟩,⟨(R Z3225 u118 118),(R Z6696 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u26 (R u10 Z473 10) 26),(R Z4222 u20 20),(R Z7546 u88 88),(R u26 (R u10 Z473 10) 26)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R Z5070 u20 20),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨(R u49 Z2542 49),Z6184,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3392,Z6831,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z744 79),(R Z4547 u124 124),(R Z7690 u98 98),(R u79 Z744 79)⟩,⟨(R Z1657 u88 88),(R Z5255 u20 20),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6357 u88 88),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3632,Z7002,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3875,Z7295,(R u65 Z116 65)⟩,⟨(R Z1045 u22 22),Z4810,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2039,(R (R Z5739 u107 107) u112 112),Z2039,Z2039⟩,⟨(R u127 Z3057 127),(R Z6548 u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4098 u76 76) u107 107),Z7473,(R u15 Z315 15)⟩,⟨(R u26 (R u10 Z1300 10) 26),(R (R Z4964 u76 76) u124 124),(R u26 (R u10 Z1300 10) 26),(R u26 (R u10 Z1300 10) 26)⟩,⟨(R (R Z2374 u38 38) u42 42),Z6003,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u127 Z3252 127),(R Z6721 u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4325,(R Z7576 u118 118),(R Z590 u44 44)⟩,⟨Z1495,Z5124,Z1495,Z1495⟩,⟨(R u49 Z2597 49),Z6220,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3463,(R Z6879 u118 118),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4680 u107 107) u112 112),Z7731,(R u15 Z762 15)⟩,⟨Z1783,(R (R Z5303 u20 20) u112 112),Z1783,Z1783⟩,⟨(R u127 Z2850 127),(R Z6392 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3680,Z7184,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z3959 u112 112),Z7336,(R (R Z167 u20 20) u36 36)⟩,⟨(R (R (R u86 Z1125 86) u88 88) u118 118),Z4854,(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R (R u86 Z1125 86) u88 88) u118 118)⟩,⟨Z2095,Z5836,Z2095,Z2095⟩,⟨(R u63 Z3137 63),Z6580,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z364,Z4129,(R Z7503 u88 88),Z364⟩,⟨Z1362,(R (R Z5008 u76 76) u112 112),Z1362,Z1362⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6040,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3269 63),(R Z6765 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4424,(R Z7628 u118 118),(R u79 Z657 79)⟩,⟨Z1529,Z5169,Z1529,Z1529⟩,⟨Z2647,Z6264,Z2647,Z2647⟩,⟨Z3521,Z6934,Z3521,Z3521⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4720 u112 112),(R (R Z7768 u98 98) u118 118),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z5442,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2884,Z6428,Z2884,Z2884⟩,⟨Z3739,(R Z7207 u88 88),Z3739,Z3739⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35071 ok35071)
