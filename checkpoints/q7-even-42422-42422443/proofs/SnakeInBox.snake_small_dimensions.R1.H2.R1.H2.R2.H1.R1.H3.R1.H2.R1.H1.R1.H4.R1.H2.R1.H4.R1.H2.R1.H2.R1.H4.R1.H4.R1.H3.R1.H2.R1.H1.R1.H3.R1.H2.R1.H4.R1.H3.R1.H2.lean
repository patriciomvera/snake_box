import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s40229 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3440955) (lf 1098968476816900132) (lf 155653)) (node (lf 778263) (lf 119859854573658) (lf 778263) (lf 778263)) (node (lf 6241787979) (lf 9150368781461153497132) (lf 6241787979) (lf 6241787979)) (node (lf 108807751488355205353373736) (lf 9002749773083725561864) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 79791760533807327459983364) (lf 3514795) (lf 8560199068592405823526) (lf 79791760533807327459983364)) (node (lf 96218878664843) (lf 7822239221555506102288) (lf 96218878664843) (lf 96218878664843)) (node (lf 102158438002440724053245970) (lf 1116994970222919738) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846332147) (lf 6272559594774731063308) (lf 16846332147) (lf 16846332147))) (node (node (lf 26939175837705) (lf 878287699444989976) (lf 990906273405468720) (lf 26939175837705)) (node (lf 91882494582086001678942224) (lf 954846689523990552) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 2040023) (lf 891789698409218060) (lf 2040023) (lf 2040023)) (node (lf 16980599027) (lf 7674755338759085572108) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429642887) (lf 981891932693938220) (lf 8707773038774536716358) (lf 14429642887)) (node (lf 1597507) (lf 963856089681149980) (lf 1597507) (lf 1597507)) (node (lf 1990885) (lf 990900776048754758) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 7453367392674450538516) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1597579) (lf 3342663) (lf 8707745998485074772004) (lf 1597579)) (node (lf 1400995) (lf 7822104113566684741648) (lf 1400995) (lf 1400995)) (node (lf 6241689613) (lf 963864884029227052) (lf 6241689613) (lf 6241689613)) (node (lf 16040943819) (lf 9002776794681489833992) (lf 16040943819) (lf 16040943819))) (node (node (lf 5033517067) (lf 3506545) (lf 7453286339975785627690) (lf 5033517067)) (node (lf 59926672416805) (lf 7896161305839299887120) (lf 59926672416805) (lf 59926672416805)) (node (lf 1744981) (lf 117655261069384) (lf 1744981) (lf 1744981)) (node (lf 8121131093) (lf 7231862344203410636812) (lf 8121131093) (lf 8121131093))) (node (node (lf 114358941237388) (lf 1116999920173121560) (lf 8707746006181656166450) (lf 114358941237388)) (node (lf 169328146415636) (lf 981868289167409176) (lf 169328146415636) (lf 169328146415636)) (node (lf 138003542139035) (lf 945837291984273428) (lf 138003542139035) (lf 138003542139035)) (node (lf 139105067245789) (lf 8707908114877520871436) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10268876937) (lf 963877534318641198) (lf 9002947967751213940810) (lf 10268876937)) (node (lf 116561454579844) (lf 819750793317302312) (lf 116561454579844) (lf 116561454579844)) (node (lf 7852597349) (lf 1044950569250971730) (lf 7852597349) (lf 7852597349)) (node (lf 3359007) (lf 8117477200926966628372) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000343173) (lf 3457359) (lf 9002947946860493013028) (lf 10000343173)) (node (lf 88858040197222780681601030) (lf 783705503087001616) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 131405666967695) (lf 963864885774172204) (lf 131405666967695) (lf 131405666967695)) (node (lf 130307833233580) (lf 9002812823478508863496) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 3020038157) (lf 3441021) (lf 8707773023381373927466) (lf 3020038157)) (node (lf 15906218125) (lf 9150287705672744402968) (lf 15906218125) (lf 15906218125)) (node (lf 14295916693) (lf 9298140911126400680014) (lf 14295916693) (lf 14295916693)) (node (lf 2023543) (lf 7231889365801174908940) (lf 2023543) (lf 2023543))) (node (node (lf 14161436819) (lf 1116999920441557020) (lf 9003001997752602951730) (lf 14161436819)) (node (lf 2039991) (lf 1134992876326158364) (lf 2039991) (lf 2039991)) (node (lf 68725718605853) (lf 882796792805621798) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007711) (lf 747678905225494548) (lf 1007711) (lf 1007711))) (node (node (lf 14698111123) (lf 963877535123947578) (lf 9003074071839315427408) (lf 14698111123)) (node (lf 963883583311200390) (lf 1135009369000722472) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16443547845) (lf 7305541231908302716936) (lf 16443547845) (lf 16443547845)) (node (lf 3326247) (lf 8707908119275567382548) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355786375) (lf 3539285) (lf 909818389160394790) (lf 13355786375)) (node (lf 26940786647049) (lf 7895981161854204739600) (lf 26940786647049) (lf 26940786647049)) (node (lf 62127843434513) (lf 7896161322331974303790) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722695729) (lf 9002920909869565952008) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3154255887) (lf 774708755769425936) (lf 936856480001851440) (lf 3154255887)) (node (lf 130853629149350) (lf 7600833261072361553944) (lf 130853629149350) (lf 130853629149350)) (node (lf 134704470204565) (lf 747672311309844488) (lf 134704470204565) (lf 134704470204565)) (node (lf 1693423836756623476) (lf 7674647252368028483596) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 7822122132367603810436) (lf 7516741672) (lf 8560226106682844512324) (lf 7822122132367603810436)) (node (lf 138001260044443) (lf 9150404801462079504412) (lf 138001260044443) (lf 138001260044443)) (node (lf 778331) (lf 129749620613168) (lf 778331) (lf 778331)) (node (lf 3260675) (lf 909808493555744788) (lf 3260675) (lf 3260675))) (node (node (lf 121506572230797) (lf 954876383787122766) (lf 121506572230797) (lf 121506572230797)) (node (lf 12101532530700077006856) (lf 117655261069352) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16577781927) (lf 7748299118475156291592) (lf 16577781927) (lf 16577781927)) (node (lf 3457327) (lf 7305676355290286866468) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 7674647265562168016932) (lf 77978150488493595035746308)) (node (lf 1237135) (lf 136352529055856) (lf 1237135) (lf 1237135)) (node (lf 7315480645) (lf 7896026213243641315372) (lf 7315480645) (lf 7315480645)) (node (lf 136355080093924) (lf 7305658325498614562824) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 84122371432583) (lf 3309923) (lf 9003001991155533185062) (lf 84122371432583)) (node (lf 8633913991695816810658) (lf 837748700360425488) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 133605092925651) (lf 9150539925943575281722) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880243) (lf 7305577262904345001996) (lf 16577880243) (lf 16577880243))) (node (node (lf 82208726765350394861289480) (lf 783715955561054232) (lf 990907372917112880) (lf 82208726765350394861289480)) (node (lf 1466419) (lf 1116976278525247512) (lf 1466419) (lf 1466419)) (node (lf 2039961) (lf 990868890211549196) (lf 2039961) (lf 2039961)) (node (lf 16846315739) (lf 8707773006888699510796) (lf 16846315739) (lf 16846315739))) (node (node (lf 10330320810210796666888) (lf 1116987276527599660) (lf 8707800060372300988486) (lf 10330320810210796666888)) (node (lf 680003) (lf 9298275991627431346204) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 936859779543466058) (lf 1990887) (lf 1990887)) (node (lf 3408153) (lf 8560172037099036901396) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1089541) (lf 3490121) (lf 8560181053094384680996) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 9150269686876188377104) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12249124504285802430476) (lf 1135001672419442732) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 15772246187) (lf 909801896485978120) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624254603) (lf 3375481) (lf 7453367404769078444074) (lf 13624254603)) (node (lf 11068532859376786292772) (lf 963849492611383312) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 64327135158341) (lf 1117012562409111624) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028083) (lf 7748371178268217606156) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1812111379) (lf 774708756574732316) (lf 8117459203021131530290) (lf 1812111379)) (node (lf 1499191) (lf 9298275989428408090648) (lf 1499191) (lf 1499191)) (node (lf 138003407790235) (lf 1098959680724262932) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599005) (lf 6272631656766815633428) (lf 16980599005) (lf 16980599005))) (node (node (lf 1269787) (lf 1135002774548742190) (lf 8707854105766852788298) (lf 1269787)) (node (lf 1630279) (lf 963865983540641832) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 1062970465587028060) (lf 7315693637) (lf 7315693637)) (node (lf 3490079) (lf 7748569341049868779540) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074117765) (lf 3260753) (lf 8560280132286187012132) (lf 11074117765)) (node (lf 127005875364007) (lf 927820693310341136) (lf 127005875364007) (lf 127005875364007)) (node (lf 131405532684431) (lf 9150566939844758159404) (lf 131405532684431) (lf 131405532684431)) (node (lf 1957999) (lf 7748515291257270468616) (lf 1957999) (lf 1957999))) (node (node (lf 95117487743115) (lf 3359103) (lf 8707854088174666743850) (lf 95117487743115)) (node (lf 61026184060971) (lf 819738698689347608) (lf 61026184060971) (lf 61026184060971)) (node (lf 134704470319301) (lf 981901274516242516) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986798647) (lf 8560054939110678544396) (lf 7986798647) (lf 7986798647))) (node (node (lf 1946329107) (lf 95668450738216) (lf 7674737355146901635140) (lf 1946329107)) (node (lf 11584834533905444192282) (lf 774704902646890524) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 8389369885) (lf 882798991828877354) (lf 8389369885) (lf 8389369885)) (node (lf 2056439) (lf 8707610881700160389140) (lf 2056439) (lf 2056439))) (node (node (lf 1286173) (lf 1116999922454822970) (lf 9003056058540317540434) (lf 1286173)) (node (lf 44535120453701) (lf 119852807815208) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 8559919828922833928200) (lf 1892455) (lf 1892455)) (node (lf 3195179) (lf 747687701318516772) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13355901063) (lf 3473751) (lf 1098969576328527910) (lf 13355901063)) (node (lf 10920688686960707141640) (lf 9297933711458680799248) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 62127843385361) (lf 963865985285799982) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129454063665) (lf 9002947931467330224136) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9731956871) (lf 878304191582781456) (lf 1062957271447273520) (lf 9731956871)) (node (lf 26941189365801) (lf 9150359763266782461976) (lf 26941189365801) (lf 26941189365801)) (node (lf 12618104422856248672278) (lf 936823495659749384) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130805) (lf 7305793435686459179020) (lf 16712130805) (lf 16712130805))) (node (node (lf 954848893111279748) (lf 138551552344104) (lf 8560235113882099269700) (lf 954848893111279748)) (node (lf 2072763) (lf 9297996768450533867548) (lf 2072763) (lf 2072763)) (node (lf 1802448) (lf 990889780932476978) (lf 1802448) (lf 1802448)) (node (lf 3326211) (lf 1044916484390125588) (lf 3326211) (lf 3326211))) (node (node (lf 14832345237) (lf 1117005970372755534) (lf 14832345237) (lf 14832345237)) (node (lf 5302214667) (lf 1117012562409111592) (lf 5302214667) (lf 5302214667)) (node (lf 66528037642343) (lf 9002677715489687502856) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375413) (lf 8560054952304818077732) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335429) (lf 3260741) (lf 8707664933691781955620) (lf 1335429)) (node (lf 2214797329) (lf 5756068777307456864272) (lf 2214797329) (lf 2214797329)) (node (lf 7315480589) (lf 837764093523214380) (lf 7315480589) (lf 7315480589)) (node (lf 7315742795) (lf 9002758780282980319240) (lf 7315742795) (lf 7315742795))) (node (node (lf 79174032212100) (lf 3309929) (lf 801734195516145706) (lf 79174032212100)) (node (lf 1417261) (lf 954842291477479440) (lf 1417261) (lf 1417261)) (node (lf 133605361377491) (lf 954876376337989704) (lf 133605361377491) (lf 133605361377491)) (node (lf 9224480056519836713138) (lf 8117234002149041668108) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 82209907429036952849072136) (lf 107212584845336) (lf 1062970465587003440) (lf 82209907429036952849072136)) (node (lf 1089973376620322978) (lf 927825093638864920) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 50033349713947) (lf 738671709124853780) (lf 50033349713947) (lf 50033349713947)) (node (lf 2072701) (lf 8560226075896518934540) (lf 2072701) (lf 2072701))) (node (node (lf 1261025489527685128) (lf 819750800632234030) (lf 9002956972751445442630) (lf 1261025489527685128)) (node (lf 1728707) (lf 94562832187432) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 1062960569982378058) (lf 1925315) (lf 1925315)) (node (lf 3522841) (lf 7674737328758622568468) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630585349) (lf 3244363) (lf 7748542328248197529636) (lf 4630585349)) (node (lf 1026915284114751620) (lf 6420169578360718196752) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 43435743043599) (lf 927836088755142700) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389533805) (lf 1062924286098276360) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624369291) (lf 3473785) (lf 7453376411968333201450) (lf 13624369291)) (node (lf 95119232770189) (lf 1116971880479064080) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132995510293) (lf 1135043453861691464) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905641205973) (lf 9002749775282748817420) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10134659219) (lf 878301993364799516) (lf 9002920932959310135346) (lf 10134659219)) (node (lf 11437512784544503480342) (lf 837755296490520604) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1126020867820175514) (lf 891802892548751396) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 16980484317) (lf 7305649324896429572116) (lf 16980484317) (lf 16980484317))) (node (node (lf 6107127819) (lf 927848737836482614) (lf 9003074068540780544074) (lf 6107127819)) (node (lf 56630687883271) (lf 100060390408232) (lf 56630687883271) (lf 56630687883271)) (node (lf 6778560549) (lf 1099008059235991647) (lf 6778560549) (lf 6778560549)) (node (lf 3227941) (lf 9002947938064399990804) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221798021) (lf 3195219) (lf 9003056033251550101540) (lf 13221798021)) (node (lf 1035927981061849222) (lf 1116971880478474256) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1071971074416623758) (lf 7822239238048180518958) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16040943823) (lf 9002893888271801679880) (lf 16040943823) (lf 16040943823))) (node (node (lf 6346382602072256233604) (lf 3539327) (lf 9003074050948594499626) (lf 6346382602072256233604)) (node (lf 91277957943850287122169894) (lf 954846689523728408) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16443482325) (lf 981902374027870294) (lf 16443482325) (lf 16443482325)) (node (lf 16577880279) (lf 882782497342357516) (lf 16577880279) (lf 16577880279))) (node (node (lf 5704458261) (lf 107214866432040) (lf 8707755023276515573828) (lf 5704458261)) (node (lf 12550824107) (lf 774704905331245084) (lf 12550824107) (lf 12550824107)) (node (lf 14832853149) (lf 1098971775352168490) (lf 14832853149) (lf 14832853149)) (node (lf 8658067577) (lf 7453250299084138692628) (lf 8658067577) (lf 8658067577))) (node (node (lf 85837127537679366701088780) (lf 116559171977288) (lf 9003074078436385194076) (lf 85837127537679366701088780)) (node (lf 44535120453641) (lf 113257214492712) (lf 44535120453641) (lf 44535120453641)) (node (lf 6912794663) (lf 6124985639985762959368) (lf 6912794663) (lf 6912794663)) (node (lf 3375405) (lf 7674593222366639472676) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13745036271623) (lf 3391835) (lf 7453367402570055188518) (lf 13745036271623)) (node (lf 32438747504683) (lf 7822203192758487072784) (lf 32438747504683) (lf 32438747504683)) (node (lf 1728595) (lf 100063074910262) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991998988336) (lf 8560280116893024223240) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 13892706443) (lf 954870333050617872) (lf 1044943972181000240) (lf 13892706443)) (node (lf 62125695688745) (lf 819738699897421848) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430134423) (lf 1062924286098661384) (lf 14430134423) (lf 14430134423)) (node (lf 16712114409) (lf 8117450174931155845132) (lf 16712114409) (lf 16712114409))) (node (node (lf 5838921751) (lf 878301994438541356) (lf 8707854102468317904964) (lf 5838921751)) (node (lf 1417373) (lf 85769423749148) (lf 1417373) (lf 1417373)) (node (lf 876647) (lf 945863680263340100) (lf 876647) (lf 876647)) (node (lf 3227913) (lf 7305712375291212873748) (lf 3227913) (lf 3227913))) (node (node (lf 270359) (lf 116561319690324) (lf 270359) (lf 270359)) (node (lf 129207314800843) (lf 1135043453861691432) (lf 129207314800843) (lf 129207314800843)) (node (lf 66528037642313) (lf 6567779555349635563528) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359031) (lf 882795691481890852) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335431) (lf 3211591) (lf 7674728330355460833316) (lf 1335431)) (node (lf 352291) (lf 6715299469142098378768) (lf 352291) (lf 352291)) (node (lf 7315628113) (lf 9150422824656682041388) (lf 7315628113) (lf 7315628113)) (node (lf 16040960235) (lf 7453250292487068925960) (lf 16040960235) (lf 16040960235))) (node (node (lf 1138699) (lf 3408241) (lf 936842186350526506) (lf 1138699)) (node (lf 24741897609229) (lf 1116971880478736400) (lf 24741897609229) (lf 24741897609229)) (node (lf 8043744303020015894674) (lf 116555749425224) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121131123) (lf 6125057699778824273932) (lf 8121131123) (lf 8121131123))) (node (node (lf 114908697059465) (lf 963859940656201752) (lf 1099008059235991600) (lf 114908697059465)) (node (lf 3422855189) (lf 954846691403137048) (lf 3422855189) (lf 3422855189)) (node (lf 138003542139091) (lf 882786897200971796) (lf 138003542139091) (lf 138003542139091)) (node (lf 14020102025499227619420) (lf 9002956940865608237068) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10268893333) (lf 927848737299611694) (lf 9003056051943247773766) (lf 10268893333)) (node (lf 5704818693) (lf 981879282806915112) (lf 5704818693) (lf 5704818693)) (node (lf 1597603) (lf 1044949469739343952) (lf 1597603) (lf 1597603)) (node (lf 3440925) (lf 8707754996888236507156) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483200005) (lf 3490125) (lf 7748569349845961801764) (lf 2483200005)) (node (lf 30239321546759) (lf 7822122127965194256400) (lf 30239321546759) (lf 30239321546759)) (node (lf 131405666967755) (lf 8043735273822407524396) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104127639725) (lf 7748434226463977652232) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3020005387) (lf 3219847) (lf 7674755355251759988778) (lf 3020005387)) (node (lf 130303739125901) (lf 6862891440528599253016) (lf 130303739125901) (lf 130303739125901)) (node (lf 12544308438262509764628) (lf 8043744299713359953998) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1135043461982863572) (lf 8560036924712169029644) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 12013723795) (lf 954870333855924252) (lf 8560235103986494619698) (lf 12013723795)) (node (lf 12282290327) (lf 963856087935942684) (lf 12282290327) (lf 12282290327)) (node (lf 68725718605909) (lf 990882084351082532) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056879) (lf 8117306064141126238228) (lf 1056879) (lf 1056879))) (node (node (lf 10537361547) (lf 1135014320695902262) (lf 8707854109065387671632) (lf 10537361547)) (node (lf 98531217821732469624815622) (lf 102259413696552) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241445) (lf 6272523563778688778248) (lf 15638241445) (lf 15638241445)) (node (lf 3162407) (lf 9002956945263654748180) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4765048839) (lf 3342675) (lf 8707628905994274553894) (lf 4765048839)) (node (lf 57727112241189) (lf 6862963493724590800912) (lf 57727112241189) (lf 57727112241189)) (node (lf 7583965263) (lf 954858784151896110) (lf 7583965263) (lf 7583965263)) (node (lf 16040714415) (lf 8707754990291166740488) (lf 16040714415) (lf 16040714415))) (node (node (lf 774704907278172292) (lf 878285499884830736) (lf 1062947375842476080) (lf 774704907278172292)) (node (lf 131403384971431) (lf 1134990677302902808) (lf 131403384971431) (lf 131403384971431)) (node (lf 16443416725) (lf 1135043453861691504) (lf 16443416725) (lf 16443416725)) (node (lf 9150697582724241866934) (lf 990868890009862156) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 117108525670547) (lf 113262784528424) (lf 8560199085085080240196) (lf 117108525670547)) (node (lf 16845856939) (lf 7822203199355556839452) (lf 16845856939) (lf 16845856939)) (node (lf 16980353237) (lf 114355585286192) (lf 16980353237) (lf 16980353237)) (node (lf 3187075) (lf 9002776801278559600660) (lf 3187075) (lf 3187075))) (node (node (lf 10478164982626875768844) (lf 7516782627) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 57729259970569) (lf 981901273039798312) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 7231790284410349322248) (lf 15638257831) (lf 15638257831)) (node (lf 3522861) (lf 9002758795676143108132) (lf 3522861) (lf 3522861)))) (node (node (node (lf 40133852274697) (lf 3244381) (lf 8560181054193896308774) (lf 40133852274697)) (node (lf 58827831877675) (lf 9297942718657935556624) (lf 58827831877675) (lf 58827831877675)) (node (lf 50033618214931) (lf 1116992771199991862) (lf 50033618214931) (lf 50033618214931)) (node (lf 7852679251) (lf 9003056017858387312648) (lf 7852679251) (lf 7852679251))) (node (node (lf 7600842263877932630150) (lf 107212048302096) (lf 990902974870536240) (lf 7600842263877932630150)) (node (lf 62125695672337) (lf 7822257240352062128152) (lf 62125695672337) (lf 62125695672337)) (node (lf 1108003719927611542) (lf 738667311078342668) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056315) (lf 7674737324360576057356) (lf 2056315) (lf 2056315))) (node (node (lf 14429659287) (lf 107213927022636) (lf 9003074065242245660740) (lf 14429659287)) (node (lf 138550948757660) (lf 927827292662120476) (lf 138550948757660) (lf 138550948757660)) (node (lf 942115) (lf 1098986069003329604) (lf 942115) (lf 942115)) (node (lf 3293453) (lf 8560090972305744085012) (lf 3293453) (lf 3293453))) (node (node (lf 221207) (lf 117660831318102) (lf 221207) (lf 221207)) (node (lf 1053955576127045770) (lf 7600842279266732589100) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 108807751488355205487820872) (lf 7674584199774221926408) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3506487) (lf 945846087204601892) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 90119) (lf 3473723) (lf 7231925407792333471780) (lf 90119)) (node (lf 86441664369572614215221262) (lf 1117012567442522202) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7315529803) (lf 9297942734051098345516) (lf 7315529803) (lf 7315529803)) (node (lf 136355080093924) (lf 747672308155727880) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 79791760605864921497911300) (lf 3162467) (lf 9002920926362240368678) (lf 79791760605864921497911300)) (node (lf 102815948431499) (lf 7896026197850478526480) (lf 102815948431499) (lf 102815948431499)) (node (lf 102158438020455122562727954) (lf 1135009369000837178) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443662547) (lf 666609713886167052) (lf 16443662547) (lf 16443662547))) (node (node (lf 44531361882121) (lf 89620398538776) (lf 1044949469739221040) (lf 44531361882121)) (node (lf 11216124826914795126800) (lf 963853888912949272) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1761433) (lf 909804096918732812) (lf 1761433) (lf 1761433)) (node (lf 16980599019) (lf 7748542315054057996300) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429905047) (lf 94568939651116) (lf 7748569368537659473990) (lf 14429905047)) (node (lf 565315) (lf 9150548916650155622428) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 1044943972181205062) (lf 1876163) (lf 1876163)) (node (lf 3490065) (lf 7674728321559367811092) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1335443) (lf 3375433) (lf 9002893903664964468772) (lf 1335443)) (node (lf 1466531) (lf 7895891089861657165840) (lf 1466531) (lf 1466531)) (node (lf 7315431437) (lf 981879282807144492) (lf 7315431437) (lf 7315431437)) (node (lf 16040943787) (lf 801715503818473480) (lf 16040943787) (lf 16040943787))) (node (node (lf 9597722763) (lf 3539313) (lf 8707664936990316838954) (lf 9597722763)) (node (lf 59926672416781) (lf 8043735258429244735504) (lf 59926672416781) (lf 59926672416781)) (node (lf 51132995625029) (lf 1117010363385823304) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389566565) (lf 7305649320498383061004) (lf 8389566565) (lf 8389566565))) (node (node (lf 114358941237384) (lf 1135014318682636312) (lf 9002893911361545863218) (lf 114358941237384)) (node (lf 169332575715364) (lf 9150566928849641881624) (lf 169332575715364) (lf 169332575715364)) (node (lf 138003407855819) (lf 990873288258060308) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599029) (lf 9003056020057410568204) (lf 16980599029) (lf 16980599029))) (node (node (lf 10268876937) (lf 95665028186147) (lf 8117513259410799607882) (lf 10268876937)) (node (lf 125357547602052) (lf 837765192095219752) (lf 125357547602052) (lf 125357547602052)) (node (lf 7047258181) (lf 1062964968028889170) (lf 7047258181) (lf 7047258181)) (node (lf 3408159) (lf 8560199058696801173524) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074084997) (lf 3490127) (lf 8117513238520078680100) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 819734300642836496) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 131405532717255) (lf 9150548925446248644652) (lf 131405532717255) (lf 131405532717255)) (node (lf 138554371817644) (lf 7305793433487435923464) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 3020136461) (lf 3473789) (lf 9002920928561263624234) (lf 3020136461)) (node (lf 1062944631225090188) (lf 9297861658262689251352) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510330785989) (lf 1117005965339525198) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121147479) (lf 7305676342096147333132) (lf 8121147479) (lf 8121147479))) (node (node (lf 7748434236364146507923) (lf 1135014318951071772) (lf 8707908135768241799218) (lf 7748434236364146507923)) (node (lf 2039961) (lf 6420241642551826022428) (lf 2039961) (lf 2039961)) (node (lf 8389369941) (lf 936839988334166054) (lf 8389369941) (lf 8389369941)) (node (lf 974959) (lf 6567788569145960087572) (lf 974959) (lf 974959))) (node (node (lf 14698111115) (lf 981891933633462330) (lf 8560280157574954451026) (lf 14698111115)) (node (lf 1035941177349128326) (lf 113254932742184) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16443547813) (lf 7453115184498247565320) (lf 16443547813) (lf 16443547813)) (node (lf 3375401) (lf 9003056024455457079316) (lf 3375401) (lf 3375401)))) (node (node (node (lf 11208351879) (lf 3359063) (lf 936839987327270950) (lf 11208351879)) (node (lf 57727649128485) (lf 8043555114444149587984) (lf 57727649128485) (lf 57727649128485)) (node (lf 7583965257) (lf 954858786031042606) (lf 7583965257) (lf 7583965257)) (node (lf 70926084186161) (lf 7748569334452799012872) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 5301739535) (lf 878296495001272336) (lf 945863679390810160) (lf 5301739535)) (node (lf 130853629149326) (lf 7822194189957278826520) (lf 130853629149326) (lf 130853629149326)) (node (lf 9003002017000365523092) (lf 882780300131205128) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1693419988264583272) (lf 8560090967907697573900) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 954848893111279762) (lf 13087146024) (lf 8707800059272789360708) (lf 954848893111279762)) (node (lf 1126002723126591642) (lf 9297978754052024352796) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 778327) (lf 134148203995184) (lf 778327) (lf 778327)) (node (lf 3285391) (lf 936830091722620948) (lf 3285391) (lf 3285391))) (node (node (lf 14832345243) (lf 963883583041880142) (lf 14832345243) (lf 14832345243)) (node (lf 1663051) (lf 1117010363385823272) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 8117233999950018412552) (lf 15503777959) (lf 15503777959)) (node (lf 3178801) (lf 7453250307880231714852) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 7748434241857140441124) (lf 1106053)) (node (lf 10335993998) (lf 138549404860528) (lf 10335993998) (lf 10335993998)) (node (lf 5033730061) (lf 819749697698054188) (lf 5033730061) (lf 5033730061)) (node (lf 16644907238) (lf 7674593206973476683784) (lf 16644907238) (lf 16644907238))) (node (node (lf 84122371432581) (lf 3342691) (lf 8707908129171172032550) (lf 84122371432581)) (node (lf 8633859947400709554314) (lf 7822257235954015617040) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 118211795902611) (lf 9150548933142830039098) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846315731) (lf 7453151215494289850380) (lf 16846315731) (lf 16846315731))) (node (node (lf 82209907356971112272592904) (lf 878297595049787416) (lf 1062964968028782640) (lf 82209907356971112272592904)) (node (lf 3959873587) (lf 1134990677303164952) (lf 3959873587) (lf 3959873587)) (node (lf 136353804877976) (lf 1044912086343999500) (lf 136353804877976) (lf 136353804877976)) (node (lf 16846250203) (lf 9002920912068589207564) (lf 16846250203) (lf 16846250203))) (node (node (lf 10330320810210796666888) (lf 1116999921515298860) (lf 9002947965552190685254) (lf 10330320810210796666888)) (node (lf 1614019) (lf 783720896249823272) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 945866978798223434) (lf 1892547) (lf 1892547)) (node (lf 3424537) (lf 8707745989688981749780) (lf 3424537) (lf 3424537)))) (node (node (node (lf 872488965) (lf 3539273) (lf 8707755005684329529380) (lf 872488965)) (node (lf 94569074278532) (lf 9297843639466133225488) (lf 94569074278532) (lf 94569074278532)) (node (lf 1695823) (lf 7822347323339725979692) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 936823494652854280) (lf 1941613) (lf 1941613))) (node (node (lf 11476787339) (lf 3408249) (lf 7674728333653995716650) (lf 11476787339)) (node (lf 11068532857727317475340) (lf 9150548910053085855760) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 46734814781461) (lf 1135026961187029064) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905641320661) (lf 8117306059743079727116) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 3422724115) (lf 878296495806578716) (lf 9002902918560800620594) (lf 3422724115)) (node (lf 11437260579116744491030) (lf 774704900767809564) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1126020867820241098) (lf 765702102982148132) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 139104664527069) (lf 738671705970737172) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3959660571) (lf 1135014320159031342) (lf 9003002010946742485066) (lf 3959660571)) (node (lf 47834058006599) (lf 95665028186152) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315693605) (lf 1098999263142862940) (lf 7315693605) (lf 7315693605)) (node (lf 3522847) (lf 8117504222524730900500) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221601413) (lf 3293521) (lf 8707854084876131860516) (lf 13221601413)) (node (lf 819750800901554310) (lf 954842291477217296) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1071971074416656582) (lf 1116987273641852972) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7584211023) (lf 8117450172732132589576) (lf 7584211023) (lf 7584211023))) (node (node (lf 86321394720901) (lf 3383707) (lf 9003001993354556440618) (lf 86321394720901)) (node (lf 25841409253391) (lf 837753097467265048) (lf 25841409253391) (lf 25841409253391)) (node (lf 117112149942421) (lf 1117009263874408532) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986667575) (lf 8707628891700623392780) (lf 7986667575) (lf 7986667575))) (node (node (lf 1946361877) (lf 100066497314856) (lf 7748524331441874059332) (lf 1946361877)) (node (lf 11585104751532957909034) (lf 7600833263271384809500) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12839492372788973043740) (lf 936842187357421610) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2056431) (lf 9002758786880050085908) (lf 2056431) (lf 2056431))) (node (node (lf 51129237069837) (lf 1135014320964337722) (lf 9003074072938827055186) (lf 51129237069837)) (node (lf 57729259987013) (lf 7516782632) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 8707493781512778776584) (lf 7047274567) (lf 7047274567)) (node (lf 3244331) (lf 6567788577942053109796) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13356032135) (lf 3490135) (lf 8560090982201348735014) (lf 13356032135)) (node (lf 10920940892388331929636) (lf 6715398548333900709904) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 12396716465226540187664) (lf 1116988373153480750) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 111225898279995991999184976) (lf 8117513223126915891208) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 11745239183) (lf 107212047974416) (lf 1098986069003108400) (lf 11745239183)) (node (lf 26941189365777) (lf 7822203197156533583896) (lf 26941189365777) (lf 26941189365777)) (node (lf 12618104422856248573974) (lf 945830694914506760) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130805) (lf 7453367388276404027404) (lf 16712130805) (lf 16712130805))) (node (node (lf 1237015) (lf 783720904101576748) (lf 8707809066472044118084) (lf 1237015)) (node (lf 12550774941) (lf 954848888547246108) (lf 12550774941) (lf 12550774941)) (node (lf 843877) (lf 891820484734795844) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 1062930883168043028) (lf 3350935) (lf 3350935))) (node (node (lf 14832345229) (lf 1135020368882270286) (lf 14832345229) (lf 14832345229)) (node (lf 7181393995) (lf 1135026961187029032) (lf 7181393995) (lf 7181393995)) (node (lf 66527500754985) (lf 6125057697579801018376) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391797) (lf 8707628904894762926116) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 9002812838871671652388) (lf 1597573)) (node (lf 1335331) (lf 684626310882066448) (lf 1335331) (lf 1335331)) (node (lf 6241787973) (lf 7822257251347178405932) (lf 6241787973) (lf 6241787973)) (node (lf 7315742763) (lf 765686706665242632) (lf 7315742763) (lf 7315742763))) (node (node (lf 83572078723204) (lf 3342697) (lf 882798990016774186) (lf 83572078723204)) (node (lf 26941055131685) (lf 963849490866438160) (lf 26941055131685) (lf 26941055131685)) (node (lf 133605092909203) (lf 963883575726948424) (lf 133605092909203) (lf 133605092909203)) (node (lf 2007157) (lf 8559955859918876213260) (lf 2007157) (lf 2007157))) (node (node (lf 82209907429036952849055752) (lf 927848735823216664) (lf 1098999263142838320) (lf 82209907429036952849055752)) (node (lf 1089971177395601554) (lf 9150512885654113337368) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 104576584825608357357961242) (lf 747678908379611156) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329366109) (lf 8707800028486463782924) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1261025489527668744) (lf 837765199141748782) (lf 8560280150977884684358) (lf 1261025489527668744)) (node (lf 1613893) (lf 927836086473162792) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 1098989367538212938) (lf 1925283) (lf 1925283)) (node (lf 3244315) (lf 7748524305053594992660) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1409392645) (lf 3293515) (lf 8117477209723059650596) (lf 1409392645)) (node (lf 1368103) (lf 6715317483540607893520) (lf 1368103) (lf 1368103)) (node (lf 100949364644900102929465358) (lf 9150512896649229615148) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930605) (lf 1098953083654111240) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624500363) (lf 3506553) (lf 8560181056392919564330) (lf 13624500363)) (node (lf 130303739125925) (lf 1134986279256981520) (lf 130303739125925) (lf 130303739125925)) (node (lf 64327672045589) (lf 7896161339924160348238) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104664461525) (lf 747674507178983436) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10403094675) (lf 878304192388087836) (lf 7748569357542543196210) (lf 10403094675)) (node (lf 12282388647) (lf 85766739132444) (lf 12282388647) (lf 12282388647)) (node (lf 1126020317460381850) (lf 909817291058266148) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1139548161054703836) (lf 7453223277486374420500) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 6107389979) (lf 954870335600754742) (lf 8560235120479169036368) (lf 6107389979)) (node (lf 98531217821735768226848834) (lf 954863182198259752) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15906709733) (lf 5460866824533992112136) (lf 15906709733) (lf 15906709733)) (node (lf 3260709) (lf 8117513229723985657876) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1105927) (lf 3227987) (lf 9003074047650059616292) (lf 1105927)) (node (lf 8486322024707295297670) (lf 1134986279256391696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1071970524325265550) (lf 819750797209681966) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16040943791) (lf 7674737322161552801800) (lf 16040943791) (lf 16040943791))) (node (node (lf 702640716170477700) (lf 10939293736) (lf 882803388063301680) (lf 702640716170477700)) (node (lf 91277957943850287122169870) (lf 963853888912687128) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14832803989) (lf 1117010363386036310) (lf 14832803989) (lf 14832803989)) (node (lf 16577781975) (lf 891789696731316236) (lf 16577781975) (lf 16577781975))) (node (node (lf 1946329093) (lf 10939334696) (lf 9002902928456405270596) (lf 1946329093)) (node (lf 12550824091) (lf 9150359765465805717532) (lf 12550824091) (lf 12550824091)) (node (lf 139103053766869) (lf 107758515421232) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658067569) (lf 8117333085738890510356) (lf 8658067569) (lf 8658067569))) (node (node (lf 10478164982626875818004) (lf 116561319460936) (lf 9003074085033454960744) (lf 10478164982626875818004)) (node (lf 57729259986953) (lf 1117005965339246632) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 6272559592575707807752) (lf 16040927463) (lf 16040927463)) (node (lf 3391789) (lf 8117315080136474017828) (lf 3391789) (lf 3391789)))) (node (node (node (lf 40133852209159) (lf 3440987) (lf 7674728331454972461094) (lf 40133852209159)) (node (lf 25841543503883) (lf 7895990169053459496976) (lf 25841543503883) (lf 25841543503883)) (node (lf 50033618231379) (lf 1135007169977581622) (lf 50033618231379) (lf 50033618231379)) (node (lf 111225898279995991730552880) (lf 8707854069482969071624) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 11745222791) (lf 963877532305375248) (lf 1062958370958917680) (lf 11745222791)) (node (lf 62125695688721) (lf 7822239225953552613400) (lf 62125695688721) (lf 62125695688721)) (node (lf 16577650887) (lf 1098953083654234120) (lf 16577650887) (lf 16577650887)) (node (lf 16712114409) (lf 8560172032700990390284) (lf 16712114409) (lf 16712114409))) (node (node (lf 10268893331) (lf 837764099630121004) (lf 9003002007648207601732) (lf 10268893331)) (node (lf 2072749) (lf 1116978477548503068) (lf 2072749) (lf 2072749)) (node (lf 942183) (lf 990899676537126980) (lf 942183) (lf 942183)) (node (lf 3293449) (lf 7674647256766074994708) (lf 3293449) (lf 3293449))) (node (node (lf 270351) (lf 1117009268907638868) (lf 270351) (lf 270351)) (node (lf 120410416439435) (lf 6715398563727063498796) (lf 120410416439435) (lf 120410416439435)) (node (lf 66528037642281) (lf 7231862342004387381256) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408183) (lf 891802890870849572) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1597575) (lf 3227975) (lf 7748515306650433257508) (lf 1597575)) (node (lf 417827) (lf 6862873421732043227152) (lf 417827) (lf 417827)) (node (lf 6241787917) (lf 9297996777246626889772) (lf 6241787917) (lf 6241787917)) (node (lf 16846266603) (lf 7674611221371986198536) (lf 16846266603) (lf 16846266603))) (node (node (lf 2885787659) (lf 3441009) (lf 1044928579018031146) (lf 2885787659)) (node (lf 59926403964965) (lf 1134986279256653840) (lf 59926403964965) (lf 59926403964965)) (node (lf 8929188018558074372242) (lf 1117009263874179144) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727597867093) (lf 6272631652368769122316) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 114908697043081) (lf 963877532842246168) (lf 7674728338052042227762) (lf 114908697043081)) (node (lf 7852154917) (lf 9150539907251877609496) (lf 7852154917) (lf 7852154917)) (node (lf 121510733439131) (lf 891794096455729172) (lf 121510733439131) (lf 121510733439131)) (node (lf 14020102025499227553884) (lf 8560280119092047478796) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10268893321) (lf 954858789453594670) (lf 9003074066341757288518) (lf 10268893321)) (node (lf 97926681115941660810297348) (lf 94565516541992) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8929278100447367282850) (lf 1062963868517261392) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473693) (lf 9002902902068126203924) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630683653) (lf 3359055) (lf 8117504231320823922724) (lf 4630683653)) (node (lf 56628540153895) (lf 702640714223419408) (lf 56628540153895) (lf 56628540153895)) (node (lf 114912858300559) (lf 954857686519414828) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104127590573) (lf 8117369107938839773192) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 24740152582149) (lf 3375485) (lf 7748542331546732412970) (lf 24740152582149)) (node (lf 11611185293) (lf 702645109585575960) (lf 11611185293) (lf 11611185293)) (node (lf 14832804051) (lf 9150548944137946316878) (lf 14832804051) (lf 14832804051)) (node (lf 1117027414004498644) (lf 8707610877302113878028) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 14161207443) (lf 963877533110681628) (lf 9002956961756329164850) (lf 14161207443)) (node (lf 16577388711) (lf 981870486713860124) (lf 16577388711) (lf 16577388711)) (node (lf 51133398294557) (lf 1044925280483532836) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056863) (lf 8560027921910960783380) (lf 1056863) (lf 1056863))) (node (node (lf 12550643867) (lf 107214866546746) (lf 9003002014245277368400) (lf 12550643867)) (node (lf 98531217821735768159698950) (lf 954865381221548072) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443613413) (lf 630578717843881992) (lf 16443613413) (lf 16443613413)) (node (lf 3211559) (lf 8560280123490093989908) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9597689991) (lf 3375445) (lf 801731996492890150) (lf 9597689991)) (node (lf 26940786663433) (lf 774698305577123856) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436465169) (lf 95665028399150) (lf 5436465169) (lf 5436465169)) (node (lf 1076488969238724782) (lf 9002902895471056437256) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 774704907479523460) (lf 878287698908119056) (lf 1098976173398310960) (lf 774704907479523460)) (node (lf 131403384971407) (lf 6420241640352802766872) (lf 131403384971407) (lf 131403384971407)) (node (lf 134705007206597) (lf 630578720997998600) (lf 134705007206597) (lf 134705007206597)) (node (lf 2039929) (lf 1044912086343614476) (lf 2039929) (lf 2039929))) (node (node (lf 86321931657349) (lf 116561319460904) (lf 8707773037675025088580) (lf 86321931657349)) (node (lf 16845856923) (lf 783712104586002460) (lf 16845856923) (lf 16845856923)) (node (lf 14832803997) (lf 115455096930352) (lf 14832803997) (lf 14832803997)) (node (lf 3195139) (lf 801722100888240148) (lf 3195139) (lf 3195139))) (node (node (lf 86322065875085) (lf 13087146056) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729796874249) (lf 116555749425192) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 7305577260705321746440) (lf 16040911047) (lf 16040911047)) (node (lf 3359023) (lf 765702099828031524) (lf 3359023) (lf 3359023)))) (node (node (node (lf 40134926016521) (lf 3277149) (lf 8707755006783841157158) (lf 40134926016521)) (node (lf 90068884478223274941366282) (lf 6863008529720864587792) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 63227757748243) (lf 1135007169977909302) (lf 63227757748243) (lf 63227757748243)) (node (lf 7852679219) (lf 9003074032256896827400) (lf 7852679219) (lf 7852679219))) (node (node (lf 1187857) (lf 1116982327450206224) (lf 1062960569982206000) (lf 1187857)) (node (lf 62125695639569) (lf 837753101091291160) (lf 62125695639569) (lf 62125695639569)) (node (lf 1761493) (lf 747674510333100044) (lf 1761493) (lf 1761493)) (node (lf 8389615707) (lf 8560181039900245147660) (lf 8389615707) (lf 8389615707))) (node (node (lf 12282159251) (lf 927848737165393964) (lf 7674755370644922777670) (lf 12282159251)) (node (lf 516155) (lf 954848890426392604) (lf 516155) (lf 516155)) (node (lf 106994141370981130044981282) (lf 909835982755938374) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326221) (lf 8707664924895688933396) (lf 3326221) (lf 3326221))) (node (node (lf 221199) (lf 1117010368419266646) (lf 221199) (lf 221199)) (node (lf 1053962173196812426) (lf 7822203208151649861676) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 108807456308923179341512744) (lf 8117306057544056471560) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3522871) (lf 990882084149395492) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 155655) (lf 3506491) (lf 7305712384087305895972) (lf 155655)) (node (lf 1269911) (lf 1135026965952036954) (lf 1269911) (lf 1269911)) (node (lf 5436432397) (lf 819749695013699628) (lf 5436432397) (lf 5436432397)) (node (lf 136355080093924) (lf 6567788562548890320904) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 79791760605869319544422404) (lf 3195235) (lf 8560226090190170095654) (lf 79791760605869319544422404)) (node (lf 102816082649227) (lf 819734304535265296) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438020456222074355730) (lf 8043708259921224646714) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16443662515) (lf 6567707499954620760076) (lf 16443662515) (lf 16443662515))) (node (node (lf 44533509398541) (lf 774708756306296856) (lf 1062963868517138480) (lf 44533509398541)) (node (lf 11216124826914795094032) (lf 981868287690866712) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 2040021) (lf 936825694683004940) (lf 2040021) (lf 2040021)) (node (lf 16980599003) (lf 8117477196528920117260) (lf 16980599003) (lf 16980599003))) (node (node (lf 7896026202252887867526) (lf 94565516730412) (lf 8117504250012521594950) (lf 7896026202252887867526)) (node (lf 581699) (lf 1116978477548830748) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 1062958370959122502) (lf 1876131) (lf 1876131)) (node (lf 3522833) (lf 7748515297854340235284) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1597587) (lf 3424585) (lf 7453376408669798318116) (lf 1597587)) (node (lf 1351717) (lf 8043465042451602014224) (lf 1351717) (lf 1351717)) (node (lf 7315628045) (lf 94565516771372) (lf 7315628045) (lf 7315628045)) (node (lf 16846250187) (lf 882780298319101960) (lf 16846250187) (lf 16846250187))) (node (node (lf 10403029131) (lf 3309941) (lf 9002812842170206535722) (lf 10403029131)) (node (lf 59926403915789) (lf 954842293356625936) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327672045651) (lf 1135024762163740744) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389566549) (lf 7453223273088327909388) (lf 8389566549) (lf 8389566549))) (node (node (lf 114358941221000) (lf 89620666974236) (lf 7453376416366379712562) (lf 114358941221000)) (node (lf 169332575715348) (lf 1116976278525575192) (lf 169332575715348) (lf 169332575715348)) (node (lf 120410684874907) (lf 1044916484390510612) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067180253) (lf 9003074034455920082956) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1253525) (lf 1116988376039227438) (lf 9002956974950468698186) (lf 1253525)) (node (lf 1026937276495052932) (lf 95662343831592) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047258149) (lf 1098993765584724050) (lf 7047258149) (lf 7047258149)) (node (lf 3440927) (lf 8707773011286746021908) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221568645) (lf 3211601) (lf 8707809048879858073636) (lf 13221568645)) (node (lf 88859811120682653817520134) (lf 837748699420753936) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 113813078204559) (lf 9298122878036193493036) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135037413930598572) (lf 7453367386077380771848) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 80999653353768227677749252) (lf 3506557) (lf 8560226092389193351210) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 774702701744554008) (lf 1433647) (lf 1433647)) (node (lf 134705007206611) (lf 1135020364117442638) (lf 134705007206611) (lf 134705007206611)) (node (lf 8121147447) (lf 7453250294686092181516) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 94568939094056) (lf 9003056040948131495986) (lf 1220629)) (node (lf 16644489368) (lf 6715389547731715719196) (lf 16644489368) (lf 16644489368)) (node (lf 6241820701) (lf 1044926379995160614) (lf 6241820701) (lf 6241820701)) (node (lf 974943) (lf 8117315071340380995604) (lf 974943) (lf 974943))) (node (node (lf 14698373275) (lf 102265521045562) (lf 8707854110164899299410) (lf 14698373275)) (node (lf 1035945575395639430) (lf 116553870278696) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15369543845) (lf 7674476113383164837896) (lf 15369543845) (lf 15369543845)) (node (lf 3424553) (lf 9003074038853966594068) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13355835527) (lf 3408215) (lf 1044926379994775590) (lf 13355835527)) (node (lf 57727112224777) (lf 774698308261478416) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436416017) (lf 9150539919346505515054) (lf 5436416017) (lf 5436416017)) (node (lf 62129722499121) (lf 8560226073697495678984) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5301985295) (lf 878297594512916496) (lf 990899676335603760) (lf 5301985295)) (node (lf 130853629116558) (lf 7895981166252251250712) (lf 130853629116558) (lf 130853629116558)) (node (lf 1761367) (lf 891787499385962504) (lf 1761367) (lf 1761367)) (node (lf 1693423836756623464) (lf 8707664920497642422284) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 954846693886673028) (lf 136350381572136) (lf 9002947964452679057476) (lf 954846693886673028)) (node (lf 1532077) (lf 7822257242551085383708) (lf 1532077) (lf 1532077)) (node (lf 778319) (lf 882803389875388466) (lf 778319) (lf 778319)) (node (lf 3293443) (lf 945837291111579668) (lf 3293443) (lf 3293443))) (node (node (lf 10537312397) (lf 981897981551394894) (lf 10537312397) (lf 10537312397)) (node (lf 6107553867) (lf 1135024762163740712) (lf 6107553867) (lf 6107553867)) (node (lf 9076870068535266164902) (lf 8559955857719852957704) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211569) (lf 7674611236765148987428) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 8117369123332002562084) (lf 1138821)) (node (lf 2214830105) (lf 138551552344176) (lf 2214830105) (lf 2214830105)) (node (lf 7315628107) (lf 9150404810258172526636) (lf 7315628107) (lf 7315628107)) (node (lf 16644907236) (lf 8560036922513145774088) (lf 16644907236) (lf 16644907236))) (node (node (lf 684626317392527492) (lf 3178857) (lf 9003056034351061729318) (lf 684626317392527492)) (node (lf 8633913990596238000266) (lf 837748703044780048) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 133605361361107) (lf 1116994970223247418) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846315699) (lf 7674512144379207122956) (lf 16846315699) (lf 16846315699))) (node (node (lf 82209907429028706310520840) (lf 878301993096364056) (lf 1098993765584617520) (lf 82209907429028706310520840)) (node (lf 7717969971) (lf 7822347312344609701912) (lf 7717969971) (lf 7717969971)) (node (lf 1794139) (lf 1062926485121916940) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 7748569336651822268428) (lf 16846119099) (lf 16846119099))) (node (node (lf 1261025489527685140) (lf 1135001675037114412) (lf 8117513257211776352326) (lf 1261025489527685140)) (node (lf 1630403) (lf 819749693805658152) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 990902975072010314) (lf 1892515) (lf 1892515)) (node (lf 3473689) (lf 9002893894868871446548) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1409359877) (lf 3162443) (lf 9002902910864219226148) (lf 1409359877)) (node (lf 125355869642914) (lf 702640709391581200) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535523139655) (lf 7896134299634698403884) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584194667) (lf 990866690986606600) (lf 7584194667) (lf 7584194667))) (node (node (lf 13624270987) (lf 3424633) (lf 8560172049193664806954) (lf 13624270987)) (node (lf 11068532859376786243596) (lf 9298122862643030704144) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 64327135158293) (lf 136347495825480) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664576213) (lf 8560027917512914272268) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5570207763) (lf 783715955829489692) (lf 7748542335944778924082) (lf 5570207763)) (node (lf 11437512784544503578662) (lf 783712100156768284) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 990912328639266970) (lf 90166329212964) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 16980549869) (lf 6567779561946705330196) (lf 16980549869) (lf 16980549869))) (node (node (lf 6107144219) (lf 878304194132918326) (lf 8707908148962381332554) (lf 6107144219)) (node (lf 56630687948871) (lf 1116988373152940072) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852564549) (lf 1062977062656868447) (lf 7852564549) (lf 7852564549)) (node (lf 3178789) (lf 8560226080294565445652) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074183301) (lf 3342673) (lf 9003001990056021557284) (lf 11074183301)) (node (lf 1035927981531652258) (lf 963849490866176016) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 936862535504150670) (lf 1135001672419770412) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7584210991) (lf 8560172030501967134728) (lf 7584210991) (lf 7584210991))) (node (node (lf 95117487743109) (lf 3408255) (lf 8707908131370195288106) (lf 95117487743109)) (node (lf 61026049810471) (lf 83567715876888) (lf 61026049810471) (lf 61026049810471)) (node (lf 134704470319253) (lf 1135023662652325972) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712130791) (lf 9002776796880513089548) (lf 16712130791) (lf 16712130791))) (node (node (lf 46731190542357) (lf 107214597963816) (lf 8117459212916736180292) (lf 46731190542357)) (node (lf 11585104751532957909018) (lf 7822194192156302082076) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14832853205) (lf 945849386612178986) (lf 14832853205) (lf 14832853205)) (node (lf 2023663) (lf 765693303735009300) (lf 2023663) (lf 2023663))) (node (node (lf 51129237020685) (lf 113262784528456) (lf 8707908158857985982556) (lf 51129237020685)) (node (lf 40136939708425) (lf 136347495497768) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 9002641686692668473352) (lf 7047274535) (lf 7047274535)) (node (lf 3309867) (lf 7231871364596804927524) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7305658333200028598407) (lf 3539287) (lf 9002812839971183280166) (lf 7305658333200028598407)) (node (lf 10920940892388331913224) (lf 6862972500923845558288) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 14027448465) (lf 1135002771931398190) (lf 14027448465) (lf 14027448465)) (node (lf 111225898279995991999184944) (lf 8560235080896750436360) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 13892722831) (lf 927848735286345744) (lf 936857579513495600) (lf 13892722831)) (node (lf 62125695688749) (lf 783709905562746904) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134471) (lf 990866691188293640) (lf 14430134471) (lf 14430134471)) (node (lf 16712130793) (lf 7674728317161321299980) (lf 16712130793) (lf 16712130793))) (node (node (lf 3691192343) (lf 878297596391964716) (lf 9002956971651933814852) (lf 3691192343)) (node (lf 16980074669) (lf 963856087936204828) (lf 16980074669) (lf 16980074669)) (node (lf 876645) (lf 909834883244310596) (lf 876645) (lf 876645)) (node (lf 3178761) (lf 1098959680723877908) (lf 3178761) (lf 3178761))) (node (node (lf 990878240020267148) (lf 963886881576763476) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 50033081278475) (lf 136347495825448) (lf 50033081278475) (lf 50033081278475)) (node (lf 57731273269289) (lf 6272631650169745866760) (lf 57731273269289) (lf 57731273269289)) (node (lf 3424565) (lf 9002776810074652622884) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 7305793448880598712356) (lf 1138823)) (node (lf 303139) (lf 6346364587667236257808) (lf 303139) (lf 303139)) (node (lf 7315529797) (lf 7896044227642150830124) (lf 7315529797) (lf 7315529797)) (node (lf 7449960491) (lf 7231889363602151653384) (lf 7449960491) (lf 7449960491))) (node (node (lf 83572548509830) (lf 3285391) (lf 891806189405732906) (lf 83572548509830)) (node (lf 26941055131661) (lf 981863889644355600) (lf 26941055131661) (lf 26941055131661)) (node (lf 133605361344659) (lf 963886874261880904) (lf 133605361344659) (lf 133605361344659)) (node (lf 68727597867123) (lf 8707529812508821061644) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 79724190736521) (lf 954846689523949592) (lf 1062977062656868400) (lf 79724190736521)) (node (lf 1089973376418857106) (lf 7896161310237346398232) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 104576584825608357357895706) (lf 81370236190740) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658419804) (lf 9002947933666353479692) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 84122774184073) (lf 878304193596047406) (lf 9003002008747719229510) (lf 84122774184073)) (node (lf 5704851525) (lf 954857684640038952) (lf 5704851525) (lf 5704851525)) (node (lf 1990851) (lf 945870277333106768) (lf 1990851) (lf 1990851)) (node (lf 3375389) (lf 8117459186528457113620) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483134469) (lf 3342667) (lf 8560199067492894195748) (lf 2483134469)) (node (lf 30239724216359) (lf 6862891436130552741904) (lf 30239724216359) (lf 30239724216359)) (node (lf 100949364644900102929432590) (lf 9298086849239174463532) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584194605) (lf 7231925392399170682888) (lf 7584194605) (lf 7584194605))) (node (node (lf 1155085) (lf 3539321) (lf 8707755008982864412714) (lf 1155085)) (node (lf 11611234445) (lf 702645107438092312) (lf 11611234445) (lf 11611234445)) (node (lf 64327135043605) (lf 8043735292514105196622) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298276040563618513108) (lf 7231871351402665394188) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12013707411) (lf 107212853280796) (lf 9002947954557074407474) (lf 12013707411)) (node (lf 12282388631) (lf 927827290380107804) (lf 12282388631) (lf 12282388631)) (node (lf 1810525) (lf 936838888822538276) (lf 1810525) (lf 1810525)) (node (lf 1056891) (lf 7674584206371291693076) (lf 1056891) (lf 1056891))) (node (node (lf 85232590957988797898440714) (lf 963877534855512118) (lf 8707809073069113884752) (lf 85232590957988797898440714)) (node (lf 98530627489893313900199942) (lf 100063074762792) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16443580645) (lf 6051162634893771505672) (lf 16443580645) (lf 16443580645)) (node (lf 3309861) (lf 8560235087493820203028) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617319431) (lf 3277139) (lf 765703199339659302) (lf 2617319431)) (node (lf 26940786663461) (lf 6420241635954756255760) (lf 26940786663461) (lf 26940786663461)) (node (lf 1712209) (lf 7822257252446690033710) (lf 1712209) (lf 1712209)) (node (lf 16040911055) (lf 7748524298456525225992) (lf 16040911055) (lf 16040911055))) (node (node (lf 774698310208405636) (lf 95668450910254) (lf 936846584397054000) (lf 774698310208405636)) (node (lf 91277957943850287122137102) (lf 83570400231448) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16443416773) (lf 1135024762163953750) (lf 16443416773) (lf 16443416773)) (node (lf 16577781943) (lf 909804095509233676) (lf 16577781943) (lf 16577781943))) (node (node (lf 5704491029) (lf 4832387112) (lf 7674755369545411149892) (lf 5704491029)) (node (lf 16845856947) (lf 9297933718055750565916) (lf 16845856947) (lf 16845856947)) (node (lf 121510733455517) (lf 108858027065392) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658034801) (lf 8560054943508725055508) (lf 8658034801) (lf 8658034801))) (node (node (lf 10478164982626875817996) (lf 117660831105096) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 57729796874309) (lf 1135020364117164072) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 666607514862911496) (lf 16577798375) (lf 16577798375)) (node (lf 3440941) (lf 8560036937906308562980) (lf 3440941) (lf 3440941)))) (node (node (node (lf 40133852209157) (lf 3490139) (lf 8560172046994641551398) (lf 40133852209157)) (node (lf 58827026571307) (lf 783705507516235792) (lf 58827026571307) (lf 58827026571307)) (node (lf 63227757764691) (lf 954863184077553718) (lf 63227757764691) (lf 63227757764691)) (node (lf 111225898279994892218925104) (lf 9003001974662858768392) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 13892706439) (lf 981891930814890000) (lf 1098987168514752560) (lf 13892706439)) (node (lf 26941055115281) (lf 819738702581776408) (lf 26941055115281) (lf 26941055115281)) (node (lf 14430036119) (lf 1098953083654496264) (lf 14430036119) (lf 14430036119)) (node (lf 2040053) (lf 8707745985290935238668) (lf 2040053) (lf 2040053))) (node (node (lf 10268893319) (lf 878304193461829676) (lf 8707908145663846449220) (lf 10268893319)) (node (lf 2072733) (lf 1134992876326420508) (lf 2072733) (lf 2072733)) (node (lf 942187) (lf 1044942872669577284) (lf 942187) (lf 942187)) (node (lf 3326217) (lf 7748434233061047418900) (lf 3326217) (lf 3326217))) (node (node (lf 516129) (lf 1135023667417153620) (lf 516129) (lf 516129)) (node (lf 1053962173398212802) (lf 6862972516317008347180) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129453998121) (lf 7305649318299359805448) (lf 62129453998121) (lf 62129453998121)) (node (lf 3424567) (lf 909817289648767012) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204363) (lf 3260743) (lf 8117450188125295378468) (lf 1204363)) (node (lf 1351843) (lf 684626313029550096) (lf 1351843) (lf 1351843)) (node (lf 7315529741) (lf 927836086473392172) (lf 7315529741) (lf 7315529741)) (node (lf 15906726091) (lf 8560054936911655288840) (lf 15906726091) (lf 15906726091))) (node (node (lf 5033271307) (lf 3457393) (lf 1062942977795948586) (lf 5033271307)) (node (lf 59926403964941) (lf 927820695592353808) (lf 59926403964941) (lf 59926403964941)) (node (lf 8929206032956583854226) (lf 1135023662652096584) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8389599349) (lf 738667307924226060) (lf 8389599349) (lf 8389599349))) (node (node (lf 79724123619464) (lf 981891931351760920) (lf 8117450195821876772914) (lf 79724123619464)) (node (lf 7852154901) (lf 9298113859841822457880) (lf 7852154901) (lf 7852154901)) (node (lf 138003542139083) (lf 909808494965243924) (lf 138003542139083) (lf 138003542139083)) (node (lf 14020102025498824900700) (lf 8707854071681992327180) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 10268893321) (lf 954870335063883822) (lf 8560226109981379395658) (lf 10268893321)) (node (lf 125908377182341) (lf 1116987273641295912) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876069) (lf 1098992666073096272) (lf 1876069) (lf 1876069)) (node (lf 3490077) (lf 7674755343157132083220) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630814725) (lf 3408207) (lf 8560226089090658467876) (lf 4630814725)) (node (lf 56627600613383) (lf 9150287701274697891856) (lf 56627600613383) (lf 56627600613383)) (node (lf 131405666967751) (lf 9150539918246993887276) (lf 131405666967751) (lf 131405666967751)) (node (lf 138554371817700) (lf 8560090965708674318344) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 24740957921293) (lf 3391869) (lf 8117477213021594533930) (lf 24740957921293)) (node (lf 15906218149) (lf 7822122132363240767512) (lf 15906218149) (lf 15906218149)) (node (lf 14295916741) (lf 9298122896727891165262) (lf 14295916741) (lf 14295916741)) (node (lf 1135041812513980628) (lf 9002758782482003574796) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12013756563) (lf 981891931620196380) (lf 8560280139982768406578) (lf 12013756563)) (node (lf 1107986125593821334) (lf 85769423487004) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8389369947) (lf 1062939679261450276) (lf 8389369947) (lf 8389369947)) (node (lf 1007735) (lf 8707601874500905631764) (lf 1007735) (lf 1007735))) (node (node (lf 14698127515) (lf 927848738104918074) (lf 8707908152260916215888) (lf 14698127515)) (node (lf 127008023109831) (lf 102262098051112) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906676933) (lf 6567671468958578475016) (lf 15906676933) (lf 15906676933)) (node (lf 3227943) (lf 8707854076080038838292) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10134560903) (lf 3391829) (lf 882796790993518630) (lf 10134560903)) (node (lf 57727649128487) (lf 7600833256674315042832) (lf 57727649128487) (lf 57727649128487)) (node (lf 62127843434569) (lf 1116988373153153070) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856946281) (lf 8560199052099731406856) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1171471) (lf 89619861667856) (lf 891820483057057840) (lf 1171471)) (node (lf 131403384938639) (lf 6715389545532692463640) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510330671253) (lf 666607518017028104) (lf 121510330671253) (lf 121510330671253)) (node (lf 13872528070710259515496) (lf 1062926485121531916) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 117108525670533) (lf 117660831105064) (lf 9002920942854914785348) (lf 117108525670533)) (node (lf 102816351084699) (lf 9150368772665060474908) (lf 102816351084699) (lf 102816351084699)) (node (lf 16980353181) (lf 120952655151152) (lf 16980353181) (lf 16980353181)) (node (lf 3219847) (lf 882786895388868628) (lf 3219847) (lf 3219847))) (node (node (lf 10537361557) (lf 136352529055816) (lf 10537361557) (lf 10537361557)) (node (lf 12101424440460528091144) (lf 1117009263874179112) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16040911015) (lf 7453151213295266594824) (lf 16040911015) (lf 16040911015)) (node (lf 3408175) (lf 6567806592340562624548) (lf 3408175) (lf 3408175)))) (node (node (node (lf 40134926082057) (lf 3293533) (lf 9002902911963730853926) (lf 40134926082057)) (node (lf 90068884532266470469812234) (lf 819734301850910736) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102158438020456222141603906) (lf 954865381221662778) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7718199347) (lf 6051198665889813790732) (lf 7718199347) (lf 7718199347))) (node (node (lf 26939175854093) (lf 1116999919636250640) (lf 1098989367538040880) (lf 26939175854093)) (node (lf 11215841098488869093392) (lf 9150422813661565763608) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16711868629) (lf 76972189679628) (lf 16711868629) (lf 16711868629)) (node (lf 8389615675) (lf 8707754992490189996044) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429642899) (lf 954870334929666092) (lf 7748542346939895201862) (lf 14429642899)) (node (lf 516151) (lf 9150539909450900865052) (lf 516151) (lf 516151)) (node (lf 1892581) (lf 936857580520210502) (lf 1892581) (lf 1892581)) (node (lf 3375377) (lf 9002812830075578630164) (lf 3375377) (lf 3375377))) (node (node (lf 778267) (lf 1135024766928781398) (lf 778267) (lf 778267)) (node (lf 8634058124478159274122) (lf 7895990184446622285868) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 108807751456828358694338600) (lf 8560027915313891016712) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3359035) (lf 1044925280483147812) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155659) (lf 3522875) (lf 7453286336677250744356) (lf 155659)) (node (lf 1269903) (lf 136350381572208) (lf 1269903) (lf 1269903)) (node (lf 6241738821) (lf 7822239236948668891180) (lf 6241738821) (lf 6241738821)) (node (lf 15638249700) (lf 7231871349203642138632) (lf 15638249700) (lf 15638249700))) (node (node (lf 79791760605869320014209028) (lf 3228003) (lf 8707800042780114944038) (lf 79791760605869320014209028)) (node (lf 6862972516324592599178) (lf 9150404794865009737744) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 120410953392339) (lf 954865383100809274) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880275) (lf 7231790286609372577804) (lf 16577880275) (lf 16577880275))) (node (node (lf 44533509398537) (lf 878296495538143256) (lf 1098992666072973360) (lf 44533509398537)) (node (lf 11216124826914660876304) (lf 83570400493592) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1745049) (lf 945832893937762316) (lf 1745049) (lf 1745049)) (node (lf 16980598971) (lf 8560199054298754662412) (lf 16980598971) (lf 16980598971))) (node (node (lf 1253401) (lf 107213927350316) (lf 8560226107782356140102) (lf 1253401)) (node (lf 614467) (lf 1134992876326748188) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 1098987168514957382) (lf 1925351) (lf 1925351)) (node (lf 3375385) (lf 8117450179329202356244) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7158066364012550996100) (lf 3457353) (lf 7674737337554715590692) (lf 7158066364012550996100)) (node (lf 3020234789) (lf 684626315713904656) (lf 3020234789) (lf 3020234789)) (node (lf 12249124504285802479684) (lf 1116987273641525292) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 16846250155) (lf 891787497708060680) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476770955) (lf 3252619) (lf 7305793452179133595690) (lf 11476770955)) (node (lf 11068262641749675245580) (lf 9298113855443775946768) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 51132995624981) (lf 119854284357704) (lf 51132995624981) (lf 51132995624981)) (node (lf 112434676557187077582389332) (lf 7674584201973245181964) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1204243) (lf 107212853018652) (lf 7748524321546269409330) (lf 1204243)) (node (lf 169332575600660) (lf 1134990677303492632) (lf 169332575600660) (lf 169332575600660)) (node (lf 138003407855771) (lf 1062930883168428052) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980599021) (lf 6125057704176870785044) (lf 16980599021) (lf 16980599021))) (node (node (lf 1253513) (lf 1116999921649516590) (lf 8560280153176907939914) (lf 1253513)) (node (lf 1026937276495052932) (lf 954858784151683112) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852630117) (lf 1044956066809110620) (lf 7852630117) (lf 7852630117)) (node (lf 3473695) (lf 9002920916466635718676) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10000375941) (lf 3244369) (lf 9002956954059747770404) (lf 10000375941)) (node (lf 100617059360903) (lf 79169669365776) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405532717199) (lf 981879284283686956) (lf 131405532717199) (lf 131405532717199)) (node (lf 138554371768492) (lf 7674728314962298044424) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 86321394720907) (lf 3539325) (lf 8707800044979138199594) (lf 86321394720907)) (node (lf 26941189349415) (lf 783709901133512728) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510330785941) (lf 963886876006727764) (lf 121510330785941) (lf 121510330785941)) (node (lf 7986896951) (lf 7674611223571009454092) (lf 7986896951) (lf 7986896951))) (node (node (lf 1677893651) (lf 107213926793256) (lf 9003074055346641010738) (lf 1677893651)) (node (lf 1531963) (lf 6862963500321660567580) (lf 1531963) (lf 1531963)) (node (lf 68725718556701) (lf 1098969576328912934) (lf 68725718556701) (lf 68725718556701)) (node (lf 115457138689183988937637950) (lf 8560036929110215540756) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8043618171440365453450) (lf 107214866874426) (lf 9003002015344788996178) (lf 8043618171440365453450)) (node (lf 8486466157489704943750) (lf 117653516124200) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003074085041038983332) (lf 8117197971152999383048) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3162411) (lf 6272640672762163413028) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208417415) (lf 3424599) (lf 1062940778772693030) (lf 11208417415)) (node (lf 57727649128457) (lf 9150359758868735950864) (lf 57727649128457) (lf 57727649128457)) (node (lf 7583965201) (lf 9298113871936450363438) (lf 7583965201) (lf 7583965201)) (node (lf 70926084153393) (lf 8707800026287440527368) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 9731956875) (lf 878301992559493136) (lf 1044942872669356080) (lf 9731956875)) (node (lf 1071952929991475342) (lf 774702706307989528) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12617996332616565440534) (lf 909801897895477256) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1693423836756607080) (lf 9002812825677532119052) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 954848892909928580) (lf 138549404860456) (lf 8117513256112264724548) (lf 954848892909928580)) (node (lf 1532061) (lf 9150422815860589019164) (lf 1532061) (lf 1532061)) (node (lf 1810641) (lf 936846585403932722) (lf 1810641) (lf 1810641)) (node (lf 3318163) (lf 990873288056373268) (lf 3318163) (lf 3318163))) (node (node (lf 121506572181645) (lf 113262784806990) (lf 121506572181645) (lf 121506572181645)) (node (lf 7181295691) (lf 119854284357672) (lf 7181295691) (lf 7181295691)) (node (lf 1908841) (lf 8707529810309797806088) (lf 1908841) (lf 1908841)) (node (lf 3244337) (lf 8117333094534983532580) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 8560090981101837107236) (lf 1204357)) (node (lf 2214830097) (lf 1135043458626453624) (lf 2214830097) (lf 2214830097)) (node (lf 6241738765) (lf 9297978762848117375020) (lf 6241738765) (lf 6241738765)) (node (lf 1925227) (lf 8707610875103090622472) (lf 1925227) (lf 1925227))) (node (node (lf 684626317392527492) (lf 3211625) (lf 9003074048749571244070) (lf 684626317392527492)) (node (lf 8633913991695749628042) (lf 9150422809263519252496) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410819158163) (lf 1135009369001164858) (lf 120410819158163) (lf 120410819158163)) (node (lf 16309182643) (lf 7748299120674179547148) (lf 16309182643) (lf 16309182643))) (node (node (lf 82209907429036952849072140) (lf 878304192119652376) (lf 1044956066809086000) (lf 82209907429036952849072140)) (node (lf 837769598262853778) (lf 8043708241229526974488) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51133398278219) (lf 1098955282677751820) (lf 51133398278219) (lf 51133398278219)) (node (lf 9298289549712696230074) (lf 8117504218126684389388) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1261021641035644936) (lf 1135014320024813612) (lf 8560235114981610897478) (lf 1261021641035644936)) (node (lf 1663171) (lf 837764092583575592) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 1044946171204460618) (lf 1990891) (lf 1990891)) (node (lf 3490073) (lf 7453376399873705295892) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483101701) (lf 3195211) (lf 7674755351953225105444) (lf 2483101701)) (node (lf 125355399856260) (lf 6346382602065745772560) (lf 125355399856260) (lf 125355399856260)) (node (lf 61028197556295) (lf 8043708252224643252268) (lf 61028197556295) (lf 61028197556295)) (node (lf 8389501035) (lf 1044909887320358920) (lf 8389501035) (lf 8389501035))) (node (node (lf 11476885643) (lf 3449251) (lf 8707746001783609655338) (lf 11476885643)) (node (lf 11611234469) (lf 981863891120898064) (lf 11611234469) (lf 11611234469)) (node (lf 64327672045637) (lf 138546787516488) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104933028069) (lf 8707601870102859120652) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5570453523) (lf 878297595318222876) (lf 8560199075189475590194) (lf 5570453523)) (node (lf 11437512784544503578646) (lf 819740897712603164) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1126020867820241050) (lf 882795693293994020) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 16980549853) (lf 7231862348601457147924) (lf 16980549853) (lf 16980549853))) (node (node (lf 3959644179) (lf 107214598111286) (lf 9003056054142271029322) (lf 3959644179)) (node (lf 47834057990151) (lf 1135002771930857512) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852564517) (lf 1099005860212703327) (lf 7852564517) (lf 7852564517)) (node (lf 3195173) (lf 8707800032884510294036) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221666949) (lf 3162451) (lf 8707908128071660404772) (lf 13221666949)) (node (lf 1035923583015338118) (lf 79172353720336) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1071971074416656526) (lf 9298276000423524368428) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7449731119) (lf 8707745983091911983112) (lf 7449731119) (lf 7449731119))) (node (node (lf 95118293082253) (lf 3506559) (lf 9003056036550084984874) (lf 95118293082253)) (node (lf 91276186993368266130636814) (lf 927825091356852248) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14832804037) (lf 9298276022413756923988) (lf 14832804037) (lf 14832804037)) (node (lf 16712130775) (lf 801717702841729036) (lf 16712130775) (lf 16712130775))) (node (node (lf 1677893637) (lf 102265520603176) (lf 8560181070686570725444) (lf 1677893637)) (node (lf 11585104751532957843482) (lf 7895981168451274506268) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16980353243) (lf 990885382885965866) (lf 16980353243) (lf 16980353243)) (node (lf 16779231470) (lf 6567806583544469602324) (lf 16779231470) (lf 16779231470))) (node (node (lf 10477894764999764770828) (lf 116553870278691) (lf 9003056064037875679324) (lf 10477894764999764770828)) (node (lf 57729796874311) (lf 138546787188776) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986798631) (lf 6051198663690790535176) (lf 7986798631) (lf 7986798631)) (node (lf 3326251) (lf 7453232293481722200100) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1122313) (lf 3359067) (lf 7305793449980110340134) (lf 1122313)) (node (lf 1400875) (lf 783705504831881232) (lf 1400875) (lf 1400875)) (node (lf 14027440272) (lf 9298276001523035996206) (lf 14027440272) (lf 14027440272)) (node (lf 111225344864161882050265136) (lf 9002956938666584981512) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 11745222795) (lf 954852740864573456) (lf 990900775847247920) (lf 11745222795)) (node (lf 26941189333009) (lf 9297942723055982067736) (lf 26941189333009) (lf 26941189333009)) (node (lf 16577650899) (lf 1044909887320743944) (lf 16577650899) (lf 16577650899)) (node (lf 2040055) (lf 7748515293456293724172) (lf 2040055) (lf 2040055))) (node (node (lf 5838675991) (lf 819749701120606252) (lf 8560280149878373056580) (lf 5838675991)) (node (lf 16980074653) (lf 981870486714122268) (lf 16980074653) (lf 16980074653)) (node (lf 942181) (lf 936856481008582724) (lf 942181) (lf 942181)) (node (lf 3211529) (lf 7231925398996240449556) (lf 3211529) (lf 3211529))) (node (node (lf 270363) (lf 981901280086278228) (lf 270363) (lf 270363)) (node (lf 99740291233317385788735498) (lf 138546787516456) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500738601) (lf 738665108900970504) (lf 66527500738601) (lf 66527500738601)) (node (lf 3506485) (lf 801730896981262372) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 7453367401470543560740) (lf 1204359)) (node (lf 319523) (lf 6420151563962208682000) (lf 319523) (lf 319523)) (node (lf 5436383245) (lf 837764096207568940) (lf 5436383245) (lf 5436383245)) (node (lf 7181262891) (lf 7305676339897124077576) (lf 7181262891) (lf 7181262891))) (node (node (lf 83572548509828) (lf 3375473) (lf 909820588183650346) (lf 83572548509828)) (node (lf 59926672416811) (lf 79172353982480) (lf 59926672416811) (lf 59926672416811)) (node (lf 8929206034056162730178) (lf 981901273039798344) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 66528306159701) (lf 9002677717688710758412) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 114908697059469) (lf 954870333587488792) (lf 1099005860212703280) (lf 114908697059469)) (node (lf 8929061901273685835922) (lf 8043735262827291246616) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733439179) (lf 801722103908155412) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020102025499227619436) (lf 8117513225325939146764) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10268893333) (lf 107214061240366) (lf 8707908146763358076998) (lf 10268893333)) (node (lf 6778691653) (lf 963864884028997672) (lf 6778691653) (lf 6778691653)) (node (lf 1990819) (lf 990906273606893648) (lf 1990819) (lf 1990819)) (node (lf 3391773) (lf 8560181044298291658772) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630618117) (lf 3457357) (lf 8707773020082839044132) (lf 4630618117)) (node (lf 56628003282983) (lf 702640711539064848) (lf 56628003282983) (lf 56628003282983)) (node (lf 114912858300615) (lf 7896161321232462676012) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389500973) (lf 7453286321284087955464) (lf 8389500973) (lf 8389500973))) (node (node (lf 1140957195) (lf 3187075) (lf 9002902914162754109482) (lf 1140957195)) (node (lf 15906218155) (lf 6346382606463792283672) (lf 15906218155) (lf 15906218155)) (node (lf 12544308438262509879316) (lf 9298113889528636407886) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1135043461982863588) (lf 7674593209172499939340) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161191059) (lf 927848736091652124) (lf 8117513246216660074546) (lf 14161191059)) (node (lf 16577388723) (lf 954848888546983964) (lf 16577388723) (lf 16577388723)) (node (lf 6241869909) (lf 945846088077295652) (lf 6241869909) (lf 6241869909)) (node (lf 1056887) (lf 7748371182666264117268) (lf 1056887) (lf 1056887))) (node (node (lf 10537361555) (lf 1116999922186387510) (lf 9002956978249003581520) (lf 10537361555)) (node (lf 98531217785703672605851654) (lf 1135007169977434152) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241477) (lf 6124949611188743929864) (lf 15638241477) (lf 15638241477)) (node (lf 3326245) (lf 8707809040083765051412) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764803079) (lf 3293523) (lf 7453250308979743342630) (lf 4764803079)) (node (lf 22542605918217) (lf 6715389541134645952528) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465225) (lf 837765195719196718) (lf 5436465225) (lf 5436465225)) (node (lf 16040911023) (lf 8560181037701221892104) (lf 16040911023) (lf 16040911023))) (node (node (lf 774704907479523466) (lf 13086818339) (lf 1044932977064558640) (lf 774704907479523466)) (node (lf 96218744414351) (lf 1116976278524985368) (lf 96218744414351) (lf 96218744414351)) (node (lf 14295802005) (lf 1117012562409291866) (lf 14295802005) (lf 14295802005)) (node (lf 16577650871) (lf 936825693676109836) (lf 16577650871) (lf 16577650871))) (node (node (lf 86321931657363) (lf 13086818344) (lf 8117477227315245695044) (lf 86321931657363)) (node (lf 12550758555) (lf 783712101901647900) (lf 12550758555) (lf 12550758555)) (node (lf 139103053766813) (lf 111057050353712) (lf 139103053766813) (lf 139103053766813)) (node (lf 3162371) (lf 8707628896098669903892) (lf 3162371) (lf 3162371))) (node (node (lf 10478164980977407000588) (lf 119859854393416) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 44535120437257) (lf 963886874261880872) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257863) (lf 6567707497755597504520) (lf 15638257863) (lf 15638257863)) (node (lf 3457325) (lf 8707610890496253411364) (lf 3457325) (lf 3457325)))) (node (node (node (lf 22541666230281) (lf 3178845) (lf 8707745999584586399782) (lf 22541666230281)) (node (lf 32438613270539) (lf 9150368766067990708240) (lf 32438613270539) (lf 32438613270539)) (node (lf 47834460741651) (lf 9150539923744552026166) (lf 47834460741651) (lf 47834460741651)) (node (lf 1990771) (lf 8707908112678497615880) (lf 1990771) (lf 1990771))) (node (node (lf 13892968591) (lf 89619862257680) (lf 936859778536783920) (lf 13892968591)) (node (lf 62125695672361) (lf 837753098406936600) (lf 62125695672361) (lf 62125695672361)) (node (lf 16577650839) (lf 666609717040283660) (lf 16577650839) (lf 16577650839)) (node (lf 2040041) (lf 9002893890470824935436) (lf 2040041) (lf 2040041))) (node (node (lf 12282175639) (lf 94568939323436) (lf 9003056050843736145988) (lf 12282175639)) (node (lf 16979959965) (lf 8043708243428550230044) (lf 16979959965) (lf 16979959965)) (node (lf 876611) (lf 1062957271447494724) (lf 876611) (lf 876611)) (node (lf 3178765) (lf 8117369114535909539860) (lf 3178765) (lf 3178765))) (node (node (lf 778273) (lf 981902379597906006) (lf 778273) (lf 778273)) (node (lf 981897982089117834) (lf 783720897994670124) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 66527500509225) (lf 7453223270889304653832) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473719) (lf 936838887815643172) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1335435) (lf 3293511) (lf 8560172045895129923620) (lf 1335435)) (node (lf 1368227) (lf 7600743184681767469072) (lf 1368227) (lf 1368227)) (node (lf 7315628101) (lf 954857684640268332) (lf 7315628101) (lf 7315628101)) (node (lf 15906726059) (lf 8707628889501600137224) (lf 15906726059) (lf 15906726059))) (node (node (lf 5033385995) (lf 3482023) (lf 1098971775351783466) (lf 5033385995)) (node (lf 26941055082509) (lf 9298086833846011674640) (lf 26941055082509) (lf 26941055082509)) (node (lf 8929206034056095482002) (lf 981902372551442504) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121131109) (lf 6567779557548658819084) (lf 8121131109) (lf 8121131109))) (node (node (lf 936828446616682632) (lf 107212585173016) (lf 8560172053591711318066) (lf 936828446616682632)) (node (lf 7852040213) (lf 963853890657894424) (lf 7852040213) (lf 7852040213)) (node (lf 121510733373595) (lf 936830092729516052) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067245805) (lf 9003001976861882023948) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1253527) (lf 963865988708352046) (lf 8707800062571324244042) (lf 1253527)) (node (lf 125358554259650) (lf 1135001672419213352) (lf 125358554259650) (lf 125358554259650)) (node (lf 7315726437) (lf 990907373118521426) (lf 7315726437) (lf 7315726437)) (node (lf 3522845) (lf 7748542319452104507412) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9463472261) (lf 3440975) (lf 8707800041680603316260) (lf 9463472261)) (node (lf 56628003266567) (lf 774698303698042896) (lf 56628003266567) (lf 56628003266567)) (node (lf 114912858267791) (lf 9298113870836938735660) (lf 114912858267791) (lf 114912858267791)) (node (lf 1135037413930598572) (lf 8707664918298619166728) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1946296333) (lf 3416479) (lf 8560199070791429079082) (lf 1946296333)) (node (lf 130303739076749) (lf 702645112269930520) (lf 130303739076749) (lf 130303739076749)) (node (lf 16443416787) (lf 9150566958536455831630) (lf 16443416787) (lf 16443416787)) (node (lf 1135043461982748884) (lf 765688905688498188) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 14161240211) (lf 107212853608476) (lf 8707854092572713254962) (lf 14161240211)) (node (lf 1499289) (lf 1116978477548240924) (lf 1499289) (lf 1499289)) (node (lf 6241869853) (lf 1098968476817285156) (lf 6241869853) (lf 6241869853)) (node (lf 1007727) (lf 9002749779680795328532) (lf 1007727) (lf 1007727))) (node (node (lf 12550627475) (lf 954870335869190202) (lf 9003056057440805912656) (lf 12550627475)) (node (lf 1035945575865442498) (lf 1116994970222805032) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15906676901) (lf 7231754255613330292744) (lf 15906676901) (lf 15906676901)) (node (lf 3309863) (lf 9003001981259928535060) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208302727) (lf 3490133) (lf 891803990382477350) (lf 11208302727)) (node (lf 57727112241161) (lf 7822194185559232315408) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535523123217) (lf 1135002771931070510) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129722695761) (lf 8707773004689676255240) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1140973575) (lf 107212047712272) (lf 909834881834975280) (lf 1140973575)) (node (lf 96218677297294) (lf 774702703623634968) (lf 96218677297294) (lf 96218677297294)) (node (lf 134705007206549) (lf 738665112055087112) (lf 134705007206549) (lf 134705007206549)) (node (lf 13872528070710259515496) (lf 1098955282677366796) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 702645114753925252) (lf 10939662376) (lf 8117504248913009967172) (lf 702645114753925252)) (node (lf 138001260109979) (lf 7822239228152575868956) (lf 138001260109979) (lf 138001260109979)) (node (lf 1135028616763703452) (lf 127550328922160) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3227907) (lf 891794094777827348) (lf 3227907) (lf 3227907))) (node (node (lf 10537361549) (lf 138551552344136) (lf 10537361549) (lf 10537361549)) (node (lf 12101532530700077023240) (lf 1135023662652096552) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16577781959) (lf 7674512142180183867400) (lf 16577781959) (lf 16577781959)) (node (lf 3440943) (lf 7231889378995314442276) (lf 3440943) (lf 3440943)))) (node (node (node (lf 79790579942186610048679940) (lf 3318163) (lf 7674755353052736733222) (lf 79790579942186610048679940)) (node (lf 102816082665643) (lf 7600878292670588829712) (lf 102816082665643) (lf 102816082665643)) (node (lf 102157552558725185994768402) (lf 102262098165818) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577896691) (lf 6124985642184786214924) (lf 16577896691) (lf 16577896691))) (node (node (lf 26939175854089) (lf 1135014318145765392) (lf 945870276460675120) (lf 26939175854089)) (node (lf 11216124826914795126824) (lf 927825091357114392) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14430150809) (lf 882782499154460684) (lf 14430150809) (lf 14430150809)) (node (lf 8255135803) (lf 9002902897670079692812) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282159239) (lf 963877534184423468) (lf 8117477228414757322822) (lf 12282159239)) (node (lf 516143) (lf 9298113862040845713436) (lf 516143) (lf 516143)) (node (lf 1925349) (lf 945864779774967878) (lf 1925349) (lf 1925349)) (node (lf 3440913) (lf 7305793440084505690132) (lf 3440913) (lf 3440913))) (node (node (lf 188431) (lf 119857707090010) (lf 188431) (lf 188431)) (node (lf 5436432453) (lf 783720900679024684) (lf 5436432453) (lf 5436432453)) (node (lf 108807751488355205487591464) (lf 8707601867903835865096) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3391803) (lf 1062939679261065252) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p40229 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x93610f824c84a7087c129428d84420a328f1c0ab23c50c3e111830e8627088c189449f8722127a24cc3910931092e10f824a878b0e341e2431784460c5a188c22306210c561118314851f088414743c7871a0f1a1e1c38d07850efe1c683be87830e341e043f9871e0fe21fdc38f07f512761c8849ca3b70e3c8ed52db871a4c0296cc5bf25b54ae611092b88b33166496c531d8b8649ca94ec21d253948f6111923ca637012c8ff4833809e20ca98cc12300c6093a3c5c8af0f151afe10780bd0d7e07ec0e75317849609442ee82e2a62b0b7c07980eb01191e8e3d18202a62700ec1cd531189b21ae2987c5890d6d1f1645787c490d7220443547f5915e1fd2986c06304154c2e125824d001615f4117530990262292983c4d302c51f0e3ed87c2874f16f41d3530583864852981c74f05ba082a980c06b0bc60f1a97fc0f301de009a1cdc38307354bf6009858323ed4bee2c5801b049d126e1c8849aa5f306ac0e952f7895a459a97ac4b5095a45a2979c1c325e3039c10552ef8b6618223cfc80b0f3d144e0d986ff08e6144a963d2c720363cbc253901c874b01141d248ad915e22b2976c5d90c094bae02f92e980820232973c40908463c2a947c5c5251d4b967df91730956471a971c7490e65126e347849aa5c343ac7b684ab2219126e0a0849aa5bf2c2403b8a98a5bb02fc51452db80920afc8fb52d98b16006c12852d78c26026c2bd827b11161f3e40487cea5ab04dc24e52d38026006c04652d1a5964b32967c01701194b3602f8250a59717842ee874ea5930e4409b849aa58f4b1c79b84a31e714b1e25884ab20854b161c8849aa58722443b9c87f0ee54b0602081a301254afe1c685d707854af68a9915d085a459295dc57b048a1dac44552b98c5202cc14652b78ea21a7438c52b58b4617f2959c6130c2e456a958c2e1255b195c329859a84fb086404d827c9e0b3c149568ef108123c72956cf05255a101c77a52af87b2168c1cd52ad881a3c167848f05083e3baa955c04d02bd4aa6133825b1d714a9e7078e3104ba39da952c7530e314a8e82e825f21cd4a86207840b22e14a7e10c80a104f908c610e82bb0461204e43f8812a53b1714028822ea537170c35b422b809208aa118c04904614a6637a84d9034a058c94bc3750d714a562dd872d0d6d4a4e397929189a21ae2947c05123ed4a367358e750952392a945c41f0842372a944d2890966129c73752899cd612b473a470f8b0e162438752878afe160438751eb8bc647aa942c15503a54a0e23680ed089d4a063a986fb0c6214f438d867124ff22f445f8898a4fb03ac090527b8c9a18cc33852798f8e1eb293bc5b90b66408293ac0a104f549ce10e804d045d047e076811ea4e3098412d8fcca4df3fc412b905ca4db050424f432f86fa0cba935c76f101d49a61c6806501ee0f1a933c33323d5499602491f6a4c702a41fb52618302009c0db820a8fb7232c3ed525f9e56095c7a04797917e1e5a92ec0eb0245036e7fb906304ae38aa06bc0d7001a036a127c21f049d496e05483f8a3d7087c8f5519fa20a102487b4f019e02458c92991549e033c0420584091e253c068cf84231e0149662da92578de6181292ac1fb021d494e20884091dd9494632682f10ce5493e326823505a9481e07b9206a49b02a41fd524b8e12123429752499c8e399c2118dc4a37346e48b184211e2546e620f84251dd9457e78791b90846457a923c5b3248b1874320524386fa08d432682d503fe0cc2920c6ff03660d3291fc70d0e9d0e8e02783a2a47b1a3c0a08312a47703ac08e523984ae48de1149235810648ce3d7876f91721dba918c11b012148be08d80d2a45b07ac06c522b90c6232c3c3522984ca08a2913c759101948963988642a447098c1498228a443160c2be83c2a43f0d5c105521d82de1b0c0c886e524371e3c44088b2a43313640b1521786fa05b436283310dca1fc446588a8a42b1c1429741698b7208b20b1c169001e058a909d21305420a7c6e552139b6a0a8c6ff4097814e034204ac09700160252908c603241f1bb43a7520d871e48320cbd20b0416065c0af520d8c5202cc1fc520b826604c41055209843a08aa903c659089d477632c84528f83088c8ee476b8ed61f0240fc87f103d20b63a386731192232c44b4817916e20b23acc759102d48163cd8837913e20da419c38b10651f1e45b87c6905f20644174855881a43923b1c76310a9223e2e583b68ebb1d7444748198eba2062901c38b09ae0e823ddc8b90f75480615e8edc9067170441951ff871616dc1d1483389c20e923b3c76710651f263dd88b90f9147f626b91fb87160e923c0c7811d4216dc75647b9916e1ee28fcc38b07451f2e45387caa3ef087411851f58b9a17f28f9c1370982059a3c0c5b90b8a3bca323c89f0f0106060be8181004d190e323857f0c8547c60bf817b004d47be0ba8173004d47b60de852ea3d701ac12851e98ffa232c45d51e7826a0c4a35fc0bd02110a0614082e28d731afc2c086b89d7f3b2c75f82a521393b2e150829f05263b2a8f2ce9d1ffe0a747ed51e3843e0b5c14351e1a0a640041518eb0a3bf0a941508edea3bb04d43428312a3b706e40de83fa8453085411451d980960e9a8ebc04702cd47568ea91d7005600bc73e51d7a3aa373c01a8db2a3ab00b401980391b69) (ReplayFast.packedGroup 6 0x2efa41dcb2519a632b4661821102de01e41d580e303221e1c41d8863275a10d29f4c391071e14b29f3cfef26ae43629f2c0f705c94f8e0ff8110a7c31b2c1975207a40e4ae499541cb8c8e072c08553df802e057a9eec6a502aa3efa99bd337039d4e2e9c5883ea7b7070410553d9918e07529ebc79d10094da60d586fd26d207529eac19326fe042a9e9d33703b14f463c58792a79f06940b153cd918e1c62995c0f726554f2e3b287cca79301049298026a78f081c09153c5808a0e820e8c20d029a064c99b81d0a7871e5c0ea519fa33e43829e0c57f0b1e1aea9dfc5c304594ef602185bf23ed1df63be8432a77747bc8f88344a70f3ebc8e084b5270d4ee60719238a76f18c49ca53b58b7218229d9c5671c5949860659260a76306dc0dc8026a75f05b40c853ad8e8613aa9d5c5f500f619bc3c281128f4b191c3d2483d90e220f29d4d37f02214e9e0d4834ea74b140c0b253a39db23b442038ed4a743102c874539f87ca193c21946898d121d3a169c64f05a54e7602691f6a7371d743d75399a732108420790dea733439420590f8a72f189c147539581c2193491c477d8efa043a9c9c1ab0dfa0d3a9c8c61f05114e3e14f8ec6a71b056c0ab8026a717219c2755381a702044a9c4c079022119d606e81fb0ce94e1e8b1938580960e829c1c2df05ca194c146538183224dfe3c5877ea6fb1edc40a45158dfe0f9428a537b81ca10d29bcc70d0a654dde06680c9004d4dd60b884eaa6e73a9c76382931dad4dc62c08312a6df011c069536d81d2048a13fc27f05c54cbe31887530a9206b437d83e50e364cbc28a536b8f321e2c0c653698e36231e3cf88c6a6cf0754992810ea6cb017c12750558536415292ad25503a94d8e2ec824ea6c316f41cf535f834e02529aec16f03214d6e2ae8568a6b34cdc0c553578b7e08b29aac1bd0a614d4e2f183c4a65f20a446248af8dfa22bc3268271112e1f6c3fe932f05a54d460a681d28ceb0d3c13782e28cdf19d439c866ea69f1c6c39f8670a69b03ac171534b808608ba9a4c1cd1ed14d1e3238110a68b439420b8ed8a68702a406c5341882a3b4299fc7050a614cf632583ab08694cee061863505594ce6021926ea66f1e5c3c453358f321e6c3c58647021207fc0c553338332082a8bdc3e5075645ea998c3ab07bd4cbe0fd834ea65b1e14088477d90761df2995c65905c50b5632782d4a6530aec11553278b6e0e7a992c6470f354c5e3b18810a5af192c33552d188164062957c25f1ff94a8600792c4a4f7204c3d352758f9e1ea2938c04d24df16e4117525380b60174105524f8eca1e9a921c0bf0c621d4c1079239821e19c43c2c785114548c600a808ca447038c08851b9808648228afcff10b5a4002468c4a91eb9233e6e784ad1c0123360a0868f0629232e10c92d69193087c98b48bf843e4b4245ec2f1248522e60179238916f49c493748af8ea649ea453c2f1249d227e8dc915e8a271584289489d88224a82447c031255d220630b927490ff0e1444748758806494a405c03f24610fbe2d2922285a70dfc169427b843209ea1c3c38707dd0ece1c283b287730e141dc433186fa0cc2122c2170489090e10b82428483085c12042d586fe0b52167c37f059d0cb61be832c86570df4195434b86f60d2a168c37f05a112061c48480876b0e141da43b7870a0eda1ddc385077511f61c4847c890b0e24242447f871211fa28ac5610a2910ce2b284328f43202c3d048079016201a3fdc80b0ff51f6640587d88f23202c3c8478590161e12101c8810405217e440885e8f3b22043ce4839910220e2421c881108520a644088748f0722043c14809910220a23c7c8810f1d002640480088f6f20243db477b90121dea3bac8090ee91d9643f876490fb21fc43e484b90fe212a3bcc87f0ef1215e43f8856912b227c44e4841913e2102413c89f104d1f8644f87e08faf227c3eb47ed915e1fb2433c8af10cd20964578824911722fc45e4871917e21c242ec8bf10b91ffe45f87fe8fd722fc3f547d3917e1f4a442c8cb11091da6465876890df232c43748639196218a41dc8cb10751ff646587fc8fe3232c3f8487b912a21ea0dac8a7036921e64538878908f229c4234831914e20c23f3c8a70fcd211645c88448fcb22e43f247ab916e1eaa3abc8b70ead213e45b884e8e8f23443a34889919a1d1a443c8cf0e8d221646487468af7221c2bd4883910a15ea3d5c8830af51ea6445857a8f4f22242bd42038f52080a3d2c7a704051e863d582028f271e9410147698f42080a0dac793036900263b480088ecb1d9400447618ec200223afc75f00111d6e3ad80088eaf1d5c0045323809e13748fd434986f60d221a6c37b06990d3e1bd834e89d3158c27444e78ac6139a275c56309d510d62b2843489070e2424143a787160e9a1d2c38b07494b3610f92cca3b30e2c8ec52d587224b5293bc5b724ed499e2f1926684570874115529f8c2e4a7a931c38f24c549b6347926ca49b0e3c926532180c24882920c37b248105a610e8168a4b70e3c92d43a387160e8a98fc04b23f147f62db91fca60301349045203809e480a117c21d045d08b610e822c850f0884143428b84420a2a144c22105110e861c583a0873f0e2c1cf43fd871e0ff21fbc38f07ed0fd61c783f4a3cf088c8f344978722125a128c21f04a1)) (q (ReplayFast.packedGroup 6 0x48e2a6ec58f0621536e21b846ea9b30a9411454d787b6172c02b85fb010611841db54cd80ae5332a6ac5cb0cbe5352a68c5cb29a153561e785faa9a7020c96185faa9a30f3ca67c6690bf5533621683b6a997172c2fd54c980be52baa63c6832589531607d80d2a4d700c41cd926b0105530e25f92c4a983207c3d354bf8c2e49d494f54bd8d761b6c95a54bb801647daa5cc5870c8952de2c3863ca96b210443454b3825e1d5aa58c5bb0d6a163c31e54af8082068c04754ad82de508ca55d21b031952a630e925aa94f16ec39586b4a94b145c24b54a380ae0212a50c58f0d6d523604d948ca93f002c00b8164a93b18b43d5549b86220c3c2c4801704a51df601884150846102432ec5cb07a6015c3d687b50f5e1d643b9875d10fe021404185fb0422038c330865d0ef9526631480b3051d525e33085faa92b184c3d554938b0e0fe2a48c763103948ce9198228a91f15940728202a91b1d943da548b8c3a4932a44c08f290f00540695485809e13741d0548389da0f12a40c43724190ece2e583b2a8ff145c926547d80c20f12a3dc5c1073d51e63c7818c89b7136c1cf54778d061ad2a3ac61d0c7951ce2db945aa8e316dc8ec51fd809e47f2a37c0510b8a47eaa36c685062151ae2da86baa3af079c8eb546987a6172ca33c057077151962e083a4a59313b496454638bae0f12a30c67d025e1202a2fc13702c951762e084d50749516e02291f8a8b3170c117545780be092aa2ac37b0dfa22129bed37d0451514e7ef83cb1fc1124e2c483c309255146110821f05c1124e24984f88d131a34344544f8d8a0c2c196544d8dfa1c6a140c02725fe0a02a25c5c1263d512635686b32559511e36186dca88b1b0c0b784ea8e1b0714386852ea887039c07480268113022c0448026a88306ac37e834ca87f1b5419e543d8d9605c4198543b86ce4e0aa1cc16f0d8613a2a1bc7f5100150d63ff8888a1e343c41e690e6a867445473b8261209d50c62d8839aa85f05b43628330a85b50b415282a31ff950b676d82a11d5950ae8279115053e3c82642c6fd0df63212a14c5f117e1509e319871ca84b060c27c54238d861b82a10c16d02de3022a0fcf05113a455c21191a8827704fc09d820aa83b18d43188c4ea8370114049541980820582a0bcb850186312aa0acab501862b12a09c00d28230054049540f91925036005801501b1502e0dd820aa81315442b453af80f24ebaa03c65901ee1142984d3090d4d4f860b893e0a80b029ca01c61f0515500634286baa76f0bd405e8e9ca4ab083c3a980bf276d182e305857d0c1920ee10787830f3a49523d2c1710d96080c3fc832e8f2703cc12382e481ff1e9408740fd83560dec10780ff039e03f408086758f261e2c0c440ff8f321e543c5876901fe06220eac1d5107619d29fbc5bb0d6d4f9602a8244a75b1d2c2974c8b856e190a644c65927c931de15b932b08dd2d8616f820906792bf603c819090770d9c38884670c622d8441d854306e2190c9fb80c11dba07940ef8f6b18ee322427d85071916320457e938182de01e4108938098ef1c4432193ad28021ae463b911906160c7c86c8fff0622160411854018a0e0d129d6c8af0dfa44149948fff044e2eb49d693ff81ee11ba9fbcc3d0a0e309c5748079012a38c29b4c627051920ee318871106e2190c88881eb1dba03042ad86b9107630f25b0c37127dd20ee35291188ceb07541b38c8d0dfa2d8429a854319960dc42b484fb0a0e312c22a883b19a632b459280c102de01e410881910f0e1e343fe86470226042c1758c6b0cb219d25b0c71106e2190c625863701822d8476e81eb22212d861b893f6951f11bc2b44a8783f20d3a0eac71103aa2d8451e8631150e2a3c1b28a6701862d9c17b8a50950f152431887530dfa06ac38d88c511761e743fe834d06162a1c19f8a291707052c10681d296c307543888b6106ca035c32193ef17054b7637d871a97072e0c5a9863101823b725c1c631017e3b725b3c0d70c863b725b0c1d525ba4da45b085070a92150c5be4b618a922d9c5608b610a8608440b6830b16fa13ec5c18b730d9601e419793fd83224fee3c787f8a7eb4dac0ec53698ea64fd417d936916ce2d8423386310dfa0c2c38d88c11176230c3fa87fd112a0d3433881f90e860cba9b4c2fb0ea6083c2338631017e4da49d58c80a7f3052c9ebc30b264b1bf40d5834d27ae074a96ec1d5067e4b7499282fb0a922b04318807716e602542fa8e311c5e16cc30653e3863638ca992c549167d4b7619f93f525ba0bec5b38afd08ce02fc107814b00ee044c99281d8a5bb0bec3a986fd25ba2b042338631042201dc38d88c51176230c3c187fd112a044433880e10c9219d45ae52dd85f61d4c10781ab08ce4f8c96e863126d14f8e107814b00ee074c3cc879b0f16191c9f18188a7eb1d4c59f8bbf041e18c405f936883ab1c445588b85017e0754646836501ae190c625863727ea3b729fbcc4b27eb0bd45f641d58a9202fc10781ab0dfa07543cc87950f161ff41a6830b18f20cfc5928bed029601dc0c94159836e05640f65241861649029f9c30b06994fb60b893eca7e30c943f58788a7df0bec17c8b9ca7db158c1bd86cb06160cbc9f5c7fb0e8d4eb6319875304160ce416f82e504de1924338889711321ff43e9888b05521c5c113831b0696) (q (ReplayFast.packedGroup 6 0x4dc4742815102aa01fc00180c49d0b0404742951721e93a267448567082246aa744c1251d0a104487e91a10cc20f6c54b4e858202040c88347cf825a16042ce8389219d18be2c0859d1eaa0e2431787ce9d03067c105462f8b0215fc2ce857d0c5e3a147408e891e7e3e9c13282a507f208a421587ad0eb24dc47cd8437083a3ec2744c57f0b3a15f474484a51e7210742b38f349d133a24812841d1f394096252951a9e9306f42994e8987f60fe413282a504521eb43ac842b26e2129420e8e891f2a159c7c84e89883a0f1421b84451f56147c27a820a9d033f1479e8fa50cf2099474083fb07f21eb43da850d08561d64427877326e23e641e2843709ca3ebc24283db020600140414e8588223f142528fbd080a159c7d74e8184ca533432ec31b1ef518be2bf859d0afa0e2474a8e7d1d2e085413286790c5e12943d687b50f5e3a443ac87730eba3a0474485cb29ae1eac308865c9d030f0c1e284f51d023a2c1fd89cf8a3e18b6222820a87d715fc2ce857d0052003c006800b07124f2c316902507d63a5473e8e97042a19e431787ad0eb2213c4e78e8b0c221eac2e58e89078a139423e850f1d223a0620185671d19273e1fd83f90a1a10ac23e937109ca0f14744462f84ca16042ce831b04523a1414d89cf1d010fae2c0857f0b3a15f41c4862f1f8a3cf433c821504ca0fac7cc83d300ae3d243b687ad010603041144f498b961d643d5937107ce10ac1fc8fa487d7099433c83c509ca0c6c7bd94cd07d61eb47d2884f20fa0fea1f5c265042a19e41c494cd0f5a213c23e83eb0f561734a8e8f48a99b08a414c8f57139f0d4418a462f8afe16742be841d299a3cfc79a862f1e62545c2088f328c5f19e41c485cb07a6273c20884251e663ce41fd83f908564dc440c88830c5e153c64e54cd883a099415282290f5a1d64a668fb108223e9c1fc843708564dc47cd54cda99a104420e8f9d084a546e2b38fa0a99b19e413282a504521eb44278759083a0fec1fc850d0856120c23e800509ca0f14a8d8f910ace10947ca507d8a1a11f2812c3890f9f379c6e78de91b6619e43e74e9f862a0d1c1a892bb1ba51f3e10a85810b3a0c6c6eb8313062a0ccc1a383511ba2374c2e6861324ea4aea316c5810afe003c006800b025a41f433c862d063e37fc6da8e9f10b21f3c18e8df1062a0d1c1a892bb1bd93a7e241850d07f610446fb462d8b02167474f862d063e19e40968fc7063a10742bf9009204a214440c8411200e0fe421b842b200a4dc62e583d300ae0eda812c4830a1a0fec20890069f8f0c7480847a98b960f4ca66462d8afa0c7c316825f0f52549c7eb47a98cf204b42c0857f0afa4dc418a825f0f523f1c3e688570902120c272850d078a0fec81247a987a6015c20887a907f60fe4286842b0906524443f47a986663f3a316c57d0b3a0c7c33c812d0b0215fc1c48313062a54a441088591126120424184e50a1a0f141fd90250b960f4c02b83b70bf6273c1f287a90c5a40da812d02b08224092a94c3290f9e1dac9f28fc786660d1c7eb92bb06a23f1a95dc613053a09f274fc67907124aec74f5527866609429f2c5cd27c94aee18f8313062a3abc194833306a23a6474d82170b9a097c02a8613257554863b587a89d3f0c7418f8e9ea0fb16042ce8029001e41f47588dcd2a42549618c8ee6aa47172c1e985fcaa433ac475e8f24aa3f0f6c32f85faaa0f11b41e14ebd84ca0c4c18a832906660d4475e8ecd0b9a015414d82452a0e08a283ec12d0b0200a4007838920fa414c73d821504ca0c648a38313062a0ca41998351211e43442e68055013609143ddc7bb0eb541f62c0859d0052003c83e8e01216f0a9418c8e412a3a0c54708834706a20964a8f8e20a0fb10742c0857f0b3a15f483e9041084a159c826507d825a00a4007800d00160854152826504521eb43da884f0ee60c6485b805500ae41f41e284e508fe14341fd84112a4141f6895951d20f9548689890832a3b0ccc18950b7909e1ee43ac8029001e003400583890eae026c04e951d06260c54194952107a642dc1e284e5090211fc2b9850d048a0fec1999082a16f0d4485b5521816e020aa8ec00d001644c41fd83f90a1a10ac23f84e5078a44aca8dc3d310fd52363188c98a79716042ce8029001e0e247aa812d2796433e8e990511e4639e415282150052003c18c951b228a0ccc18a908d06a2095c02a90cf291a08a29e5c029001e4f2c18f904ea79716049e5831f0f014f2e0968389063e37f418e900f06260c54199834706a23f547f4821700aa184c14e809b279609f27aacfc11f863cec6f28e93054a0c6ca8e8f79062a0ccc1a383511e8e3d5412b951f8c2608a493c827caa3b0c6c1898f78aa370c641899144aa331b5ca1255178afe15f421b83c32a2b00541fc5513806a00bc6df551184860c04a87c7e70f79543602381672a17007406c550984aa08a2a83c7bb0f5d541628b92d4aa0722a4372423b803a035211cc27904ee085c11c823b249d540637a9292a9ff16d4a7ec6830de21aeaa7cc72d058253e2a7dc12f0cfa120aa7cc5bb0c3a1912a7bc6f50d7553d637a86b8a9e71bdc30154f189a64f3aa77c57f0b1e1ad2a76c76b102953ae3dc8242a9d3005406a5489807e5222a73c00f003a034aa72c7310c89538e1eb926aa9c3007418754df8c62) (ReplayFast.packedGroup 6 0x1dd441054cf8b4a098ca6754958432167ca4a46a78e261a9aaa2c6a11999544616395109173015445c55438fda2002aa0c13502bd54fe01a85a5053e098c114552b885a54aaa98d531101d54f62e6805504be090a914c5a5245154ee2d28228aa73187c1465537871212a444744798f0e06421d7c479075e1d5aa9ac00d051951e62d183d904ca17f23f7d4790fdd54ce02f8092874f013c1d355318eba17e2a97c6852a5b04d418a552b80b217441db47618ec61d82a94c2bb297d54962bf828ca97315f4a5c54fb8b7a4c7aa79c00f0931535e2de94d5899e0e7aa61c685062952fe2e19264a923013c26b816485a7039416954358dfe50d492053b985f60be45cb53a386d20a329cec3c1077e002c2be91f8a33720543ba919b29454e661638242a6a704d4955526d872249b295dc5bf2695484615e9356a337203c3ae88150eea20343ac85cb29ae4dc402b85fb0106192c17c821127713a7e15e8e758b7e4e726ebc61d07e9374e03083c08f970b0406b4765a7324e8a306ce831ec2102c7ae457b80d64d4a13ec13b298508fe1339496847b0114028804f001e0034812823f047a09f471084cf1bf615ec18a860d1bee0fe43b284390d111d9620d8df88c1b01440228e748af737ec238870d07f6103c6fb427d847e0c7c13e43b180b2090a13ec23f008a01440278e21001a013c022823d0c1a15ec11f85af0cf240942508029001e002c13e82290f5a213c241850d07f6377428783b084fb1d94a93827c8ecb1624189833304fb09f46e8457b847e16bc10a823d0cf20e74022804f0052003c006800b071211c4097812d1bae18343b287ad04524aec1fd919b2422379ca4885890b923a7c18a87cb06a215ec3098dd2a923181c6f282592a4e37428cdc70d062a0c3c2c483331ba209648cd52bb8c1a16bc1148ddd0822379c908840f1bc5484677f8dd31baa0fbc12a8de51ba242de2ec95268ecb013c022812d204a1d946f38045009e133c2128de28ecb04b40278045047a1d64006812f1bae00141ce800f08e21d943988de3081e37741fd870d062a162434490b7233753cc6f250b787f210ac21c84431bbe376c1e7887e8ecb0e7431e460d85220a6483e8dd2847b08fc8128045009e183411e812d1bba103c1d8c4cf1bc509f612a8dd4847b409411f860d0b1e183c33c84a1008a01440278029001e002c1c490b71b9e377410a85af013a0ec43d68e21062a0c4c1a383510666374c6e8829904fa08a4a5f87cd047a1d921d8c5870c1e0e2442787ab0eae120427283b1233542de812823f063e0144022860d1bee39d62078e749d7b0a6470f460d8016003c014804f00a201141ce84a10c1939d62678dfa8c1b1834710ce2106360c746e74e219bae0c7c6f8460d8c5218742c785870cf20e2418a8313068e18346e78dff1bda04b410c809b25761f3419988570eca37ac240805909ca0f146fa460d8c521894310861d0b0e183c10a831f0b5e379c6e992bb06661f2c6e8857b0b9a48446f2423f873a0114028804f0052003c0058de91c0239d473d82a5047e1eb4306423f808a013c6f4812d00a2380481284a11cea39ec11f8e61001e00343e3884f0632390471083fb0a1a120c33b94909c43163c31483151c420d1c95d4e75808a08fc73080511c02013c6f4812d204a12841ce800f001a11c430e83fb0a1a39d43e3884f090653ec2ba86771c8242dca6a8e2104fa0d1c18a4e75801a01140288e01009e37a41ce8029001e002c3d683191c825354306423f808a104473d809d00a2380410a804f1bd204b41ce8029001e0034005838906323904a6a840f1cea1cc477f8e210c2e549473c85a51d7a1eb43e3827d068e0c541878677066608fc70855258c7a546e2c3861b0c32483c977460d8632390475e8e790c0e18342c485d3062a0d549075491862a0d1c1a89490a9ab0a4415282991cf63884a66c61f20f9524695d8e20847f185c3e387570f5608fc44053cb86a24ae28cdc3c51bb5433ea48847ca16f187c15b8eff0e1a0a3283ec35105193bfe3988efea04b0e741cf4f558e0a14aa77fc61f056e1912766c61f0c811b4e369859a9d7b1694114831904b239047088eb1866654742c482509d1318741fc48cf8516161c12747cf8c520fea3bcc59f29aa18be9cd8228873b012c0228051009e00a4007800d00160e4c2ce85810b8216f41ce85b707d618bc25687cf020639ec46790b71b99040e005800d001e00a431784ad0f9e040c79284ad0b3a129c758857f0afa16043bc867d1d7a3b9a3bccf1f04ca1de411487ad0eb21ed43b987af0eba3b3477f83c509ca213c09684850a1a3a22766d4d70ace3c52744c3fb1e16159c2018f148ef30a4414d8ecd051a0d44a9241038016003400780290c5e129c256810320a61de48264e8584ce40023bcc567083a4102081c00b001a003c014862f095a1f3c2bf859d04ca3a147aa91b107f210ac81282290f5a1ed43ac87730ef24dc48cd843723820f6c08180870106000c7445025801a0a4414c90d1051a0d4418c91469eab12b47aa829f22313d5604e84ad094e47441328215025a00a41c482290f5a1ed43ab87730ef23a247aa8087020244627aac3db0ace4702744c14d00e20312742c00b001a003c014862f095a1f3c132859d054a08a43d687b50eb21dcc3bc84ad094e15fc74483f90856)))) (q (q (ReplayFast.packedGroup 6 0xefc1e18b9d2042196c27684fd002a03cc1a185c1287641145ca816320a612b479e5615ac4a1994b0a5625a09e19a481f5623a09e171c80f872f083e4122b10c40f20954c562bf904f0cd240fc990902b079640840229553034e4c52b0fc4cf2709587621e806b0785586e05281df01b158661ab9382ac2f413c9f78dfeac2b198481e5231801a48c2b09cb9105f6296a411c3ab266213ac4318822ab832e4cae08b90abef15fc2be95f6a9c7041ca71561186ae02bc9c1531581264c5400a92532c030d5c14655c187562e5a9f7c3d32055423e84796010b8616e49f78c4b26022e6c904822b0016003c02195dd14ca5844ae08077067e2b9ab08d5e31cf14fbe2dc85c30b020d0498092090456002c00780432bba4fbaaf1c74b2bc5583e50a82fb158958068479600ac1b0c4c18883530272082ab05c367051958260f48162ac0f029c16f56038d960eac27556018b72170c2c09301241208ac005800f00865804aee96072b820cfcb0156079cf2379434e831d2ba238f4b02c3690629580e11592090086577400785b90b861604b018a150b02170c2dc822b2412003c02196032bba28fc03e8a5aac070bec0808f231dc61a7418a8369173d58062c095dd14ce0d049f7c3132b8238f473c831d1bc9299e9f78a66ab8316042be825106263b8c0808a3f04b642347a3831d20d53b8e7918e93063a3b8a847d5c1211d578e350869d187657c462655c18cc2170c9808b9b24120974133800b001e010caf183412b82312aaf1c5810afa09441898dd11c220c74702508fa11e578aaffc1e502c557f60f295fba416057aae2d5c51161578e2dc85c323a615f4980920904563f0400580431e4239dc08095dd147e096c18e908b2a4e450a847d08f0b8615f4af155ddabba57e6104811cabef497409195f581da196aaf9c3d307b24542961d2c3010557c62ac8732abc74c045cd920904ba099c00580431cf6383caf18de6abdf313c0ea8a66abdb30fc34e8c3cabd3052c9fac20d27e956f60f580d6a3530f948d4508f8b7215f411592090016010c847824f254e57a2847d08f04564824021923b2b7a0bec2f98a66abd72e7451f869d1e4a040473d508f8afa170c2dc822b2412002c02185c506820d0c12892a7171a2b140b695e90cb248ec8478b93147e57442b2837506d22cac5c7814b01f957a62bf857d0cb62e2c1798a3f2bcf03b408e508f858a579484752a784ce4a9aaf2c6a50a0a2e52847d179211e3c9473d825d0202553aaf1c31d2a4e38faaf0c1511699577e17d8a2eabbb15fc2be95b5023a55cc075865aabb71b1437255d9abb240742069016abb3102420f9032abaf018495f55d58d3a312aae9c631173d4236846825b1cf157465cf82fb14d1573e1e6902aab9b1d5436295cb8cd61b94ae4c8ad1135571e07582deab8b225433555c38dee182aae0c5f7184956fe5cd95bd973a17c45c855bb85b2196aadcd5b9202e104475055b98846102475255b7814e0352a86c1e72a1956d6103811cab6745e48d8840b1e49553e01883d900aa54f4aa78082ab63046c01f80d4ab5f2e6cad6c63717dd56ae21c925aab5301841e15321887a4c82ad2c57f0afa5692ad3c2f30bf5569616c824f2b47005414555a185b20a22acfc2f1184956762c0857d0666549c00b8316836f06dc0a14281a8a20a023d2c5630f494e561799394a7570bec9d548cb853a232a353c5a70d4d547e2cf951e847f167c11f477d8b521df2a15d42d2855509e3a99426a75f08449d7525588ce49529eec54727b9536601a94d8aacf168cab3548f86fe523a9cfc0e5273d14560d98514a67b117499e530b843a4c2a453c37f114d565e14e9596a84b1b5ca125229805e48a29f2c25f27c9544e01e9512a5931304964488f8706223a440c2191101501615c9404ab37081c090559980964d0aacbc09b0c2609eaacac51707f5564e9c18286ab2301340f48166ab1f01040d18164a5db16d437892ecab1b174c2ea874eab0f1554ac3558b8d8a0cbaac4c0a701460b8aac3c48723d939b62c585830c05395673683db079e3952736d18f07a239b2ac2c0690781124e10281ec82fb005c0be8492ab07176c1e1557980ca082a8c3c0e90415394e25784b51f75390e7218e53230e0f4cabc4e539c86394c72383cf1c99390e72191872b0655e2721ce531c85560e8c383db229155e6abc9160a30f0f5c8c355818b9a090aabfd57f06320c7c89a557f9f620c6c7b9557daafa0c6c18c8f9aaafb3dc418f912aaaf755ec8a2831f1ef155ee18d83191f85461e1ec83cd230d55e61ed83d1229d394eabc8e650796394aabcc3d50792395a83cc3d9079a41e2abbd2cb04a205d498655758d120c52ab9c0ed0415509625f94249233246448d859aa3772b040a88b7c8a7711cc29d8fb2864b0c2c19245578c5202cc2ab83fa9f573eac81d831f237555c631987530ce155be07184610c9610d2ab6c0b10a3e0feaab5c0a705194bce3a5873281134bcc9ed8088aad32e5403b8a5eaacf0f2c989556585720352ab1c8ad0dc1558634286b6aabf218c454555d83ce486294fc5c329ed207e40f87b4a4f349e494f555b826a059aaacc5c123b1555e01f80a7245d55560d38092aaa7069c0229532aaa3171498f554f8f721db2aa6c04703ca057aaa5c58f0b02191283ec0a720f95526053828aaa8f) (q (ReplayFast.packedGroup 6 0x58d4b108bca85570c0c0da9027233657dcaee8117016a15fc2be86592b5a58d413795a52ad6029c0a7963106d20d9c105816b033e0aacb0b96610afe171ca80925b2bb10aae6578b71160e08340a5818d0f121e5c3e987eb03b20aac3898326ac6b59a4133966b209d56b618181b5204e466cafb95dd0afe15f45e5966f2b8e58c4ab5961706d256b2b0ac06b049d37ae6f5825d1bf9573e0339634a33706d4b0a830305ee0bb4813857f0afa57748cd865b174a552421e9620a33706d481383032bba573c2bf857d2b8e58c4ab580a706ce466cb30c04b01b1466e05a86351bfe585c8cd55cfac2a15f4ad2961d2cde59a4b3880b5022e59b48cd804b0742586c28285072b9d466e2ce85c72a024a648cd5027836a409c18152779e76198479e5027a4ee5984813566f8afa5694b0e9621acd2585c14b8fe907a63f828cdc2f7209e4084815904b1e7a199c01884b12336559a93bd02705f20bb42bf857d2cde588432d8a6f087a18d493b5621ac42409ab38d42b0cc23fae7f582951d5d59be2be82f705da0be42bf8a41148e59bcb1896170cc20a5c319942d1fd2294c1b4956aacdf15f4ad2961d2c2e59b6330966b852e3fa2b03c7eb0fe503be0779606a04f570c81356699bfe596614b8dec9d370a8c14b8e9aac2338847005027ac22595cb2e8659204e5964b33c2f508be2f42813c57d1bf240f4b3283d32b4a58c48135665a07e0a5c7f2565988ae2a72b08d5c32c2957c63a595f0aa8b1a74a1149858d3a55123afcfc503ab0a8c74b41b5930a0c0c0da93292bb906d6b309658829f081cb0882de8253396c73c83cb1ca1027e0ea8cd880e31a743a880e30aca084437088b311521e3c421820328aa22140c68191086604a404f86fb0296053c03881b50ebd598e0e281bd06f1598623786592cbb597452782e914e9597617582f5175559662dc85c50afa5964b2e565f80d213d41e2565d8b7217142c0857d0e9a4824005800f2cae390c1e183c509ea112432c820b049e596c281833d0689596e1a98314acb31404904800b078a390cb2bcbcb05ea2a5ab1bc7ed0f3158c6b189636acab1bf49f656378cb20f1c93480152c6d594e3309162a92b5894a4a4985930a0c0ab28c30b2b1558c632c84f52b0600540799630ac9f11b4afb564b9f12394c7e1518187560f9431a9180ac4b19a43328fc0a92b3ebc3308fac930b0bdc17682f913094c560a886a11f8619847e2508f82a21a841934985a412002c11585b90b8a15f4aee8a41148e19641e1846f1c851f8e319869d23a50c363a8869d0dc10c0e1869315211e26143059315211e0c344c28c4b17361d2c9af87e3067e302c45f8c250bee0c0c7ea823517fd1f8e8479315061a4d7c4c28c4b173615fc2be8c250bee0c0c5ff93651faa0b1c7f4941305150c0e82780fb058a03ac18187e30f8e5254b0c8045007e58947565495ab4a58a47f4803f2b2e3ab24c2c6f706861d2c1a088bf173602544c28ae7181616042bf857d0cb62ffc07682352c1a3f2c1858c1706ce2d440a58f27008257ea4c2c74b068222fc0759619008a58b22f6c05f00ba0cf2186d315211e570c1868c4b0bda2b9c19f89852bba2e6c2be8c250bee37f412d95771fa926166258b9b14ca30942fb807b1bf917b6625964b17350c365cd857d06820d0c6058ae7061a2ffc12682351faa099c6f5430d98162e6c4c28581058a593c07d80eb060658343f18c2500fa37fc6fe8df104ba17b41868deb292a56946f6564f8cb22e6c53280771bfa09746f591eb1862309453280791bea0eacb26c5011881592e612964980fa17dc6fe5647a09e40ac1e59020ac8b3f64b21cf27063a3f2ab20cb952c7f0bec52f5623a9da559aabbc74b2aee588c128563d83ca035ab15c1df01a12956b1582f105f62952ae7c3450672082a56dcadb05e22b125aac63116a94c56ae19314a4ef49dcae78dfeac7751544545639841a052ca56563780d258c69c1921f05bd588e005961a8f931f2412156218cb211ba98ad08f2c2a15fc2be9623262a19849af811902363ab4b109625008a58a4b0c865b0872104481a5619ab8e58c4049819b041602bcb0c5631802a586492956298e9622fc02f833f012558962e39293084a4122b10c11b1d5a04649909029070a16042bf859d0e960d041a188bf2c1a3f5480785d12c5a1704a0d9051002a494c33d961905163fa416388caac335864ae353b9a772298298ad615264215fc2be904f2056589408d8eaf2c524c541e5865b204210e49e284cf2c4240dab14c74b172217cc12e8c271fae0d0445f5625812a584c1a185f114cd588e84796150b0615f4b1286611bfa58a4aee81172c4658c4b19901f0096586c10593bb002a029c7f496351faa571c12d82c7171558d619c8250ac67045c2bf857d079a40a421e961d077e196cae384f5243e55aab18c58106820d0cb06900f2c5a170402590512bfa0c7479d562d8dea171ab11d6152c52577408b96250cc237f42be874b1722096c7ea962d184e588c2e0804b20a20e8434e95f11851588eb11962f8c6230a2b16c3410686094456f800b00ce57f41058f3b03be052c5a45629ac4a19846fe857d2c26589cb07833f2c5219641268fd504b658ae51f82f3171558a62379614ac4f01e403e8a3eac4b58542bf857d209e37fc1338b912c2e17c41ec843d2c3a) (ReplayFast.packedGroup 6 0x15a49f681172776082a359c6310a921c7418f81d8890f14045cb4159836a5a14359825502b20a84765829f2b4a3aea0acc1590d66098412a8263090e2d445318343067e312c605907d0d8a1b8c975c8a90fe250f4952c5031881298e5328ae70296298c625907d254a1cdc0c9921b0dc54a960f8907d8d26578a531c14b041e0d04605816d031229663c387f1287a5932243ca550cb230c42b2826104aa098c324836706ea305c626837b0dfa121c5738343067e312c605875120f9121e60b8a650422121c625869d0ea2487462084fb187605440f84487868214146058c3b02da0c2c352815127e206220acc6b302b20bdc17d825504c62964349848706860cfc5338a570eaa1b1495286de890f1a4c17d82f72bbe098412a82632c1e052c2438a570682299c3aa81f094b30bec17b826304aa298c1a1833f14ce295c3aa86c5254a296436f52a591521fc4a1e8f798a062982531c2fb05ee098c12a95df04c2583c0a5848714ae0d04533875503e2296634e86a12ba257c452f4487841a052c0b681890f0e1e243f8888b065650f4198831b0616298439e8a5906d2574495285350a82151c5318a5f090e1c320acc6b305ee295432c82fb14ba1594130825504c61604324836706ea2964ae886fd0ea64bacb078f790d2616d49f5834114ce1ae42ad8159062a07c404a944f863238f29f5ca590e96295c188830b20d622fc71e52eb86f60d0c19f8a6714ae41f636293eb289d3de635982f706ea57443a982fb06ce098412a82630b02583c7bc8a670d3a41f40f8c6e711661e3c0c9c19303e2063a83ec14502a2297c2ad8159062a182cabd4f7994b20d042828a570622297c18586a502a2390483692eb1ef91ace52a95e520fa1acc5cd82a11d960a7cad2814f05b6082c0cf8b3d15aa052ca8746b3abca17042da8a55058a089435982a11d960a7c17c942b1dea56943348ebb1e26553c90993211dfa0f2c52346b3a0fa5794aef85b50b0257ac1a1833f173a2e34b4183690d662e3c1888b952cfa0c2c94c81550be23de2b41c3432bdf141c35c55ebabbe28fc10785b5158a052caf78b9d2d061acc0b195eb012a59f408085f11bc95a0e5ce86932ba21d4c35c94ad2cff13ec5cb55ef8b6a1ac40b180bf2bd73a4c3308e94a0fb579452a85810afe0d9c83e8b9b05423b2c14f828d003a0c5477283192a1f4a6474a507d86ce17042da8659058a08942bf907d05423b2c14f82f928563bd4ad282db051a053c75d800d0416553c909819b2a1d41f61ba83670e9619245c9967f171e57442b2837b0dfa1d4caf58343067e1ae483e8b9cabd70dd451f8ac50dea1ae45ce84fb172e59f4361816f00f217c441155e5abd657945cd55eb85423b2c14f968b06a23c9418d8ee4abcb57bcaef874b147e083caf2833f171a57acae883690e662e3c29a81ab2d06074c3ca87fd2482153c5cc568382aa5a22af5c343173a1a74b41968d034218c4af5568382aa141c5ca55e5abbe28fc1078ac5029657945ce96830d3a1a84ae89689abe22e52b41cb9d0eaa2b14a568b972d1a13ec0b155e5abbe2b140a58a550cb22e4c2b28a3f06822e340b680fd171e0da4ae895e52d065a1e2828162ad072b1404a9686abdf0d9cb458b9b14aa19641b3968b172615941ba85810c925744b448343067e5a0caf7568b8b0215fc1508ecb053e0a34792801d06360c54772568986ce0dd452a85810afa19243a68a3f158a57445c782110ea61bf4b44814503ba54b4ac393ed2bde0d1434e94ad067a060c5cb53ed868214045c693ed172d5a261ba95d1158a0d9c2c096892bde1a74b45968d9f8a19843058fc2ad172b1451f815106322e542ad81ed02b2596c04a967d00f23902b44cb8f068214145c68311172a0c2c35281511ef9561e3a5874d2b9e4c0a83ecb8d0d8a4fb43a38b97100e561c9208b989ef73dec18f831921a241f48a34f7b9f8a3d5c18d956b06a23deab42d68501ad5a1e6f496272cf95a160f58a550cb22a3ab41c69d0ea62e3c1888b8d0d8a0c2ca2a914711525a0633086deacff28fc2308b92acfb2e4417c8a46abbf59f417b95deacfb28b417c8b2a94ab597452a8b9b14ca0bbc5ff52db8afa59e4b3e5269a5b649a416f567d8afe15f432d967b878603cc16f5679ac2a01ac32c9582acdb17c43f155d994a20be45f64feb80ce094274dce9b1fd5543eaec808d029e494a0dad5c303690c16a878304abeb15fc2be927d2bea0482816c4cf0741401618e8f289e6340b4798831d2009027e04f8ab0ac570294b15561781520352155d56b06ce025a0dac1b52cda0aacb0b5677a0423abc2059036855715fc2be82ab2ce159be17682f7114617c45d642aba37215fc32c9629001a01142e3950107f20aaab23d66f28560f2cb2382a31d4159d6566967382962ccab38c46d0cb559be75182a320555976b2e82f905da0bdc520566d8afe06d4b0b96610afa196c076966d024117b63a68093068a005c929965b0bd959b601f81a72cd159aea128344acd3024cb0d9252acc349f4b1ac03f2c5303acb149618ac2f4d7c0da55d98e9622fc02f833f011956b681f82a31d4d06d6ae181b4a337228c5e582e918b5228e17682f717491f663ec88a2a04f0f4c75143038c6e32ba155d5d9206e4084203904a836b466c81381b5060615fc2be95dd2bee0aac32d9549087a))) (q (ReplayFast.packedGroup 6 0xdd43988c4116a213ec0a58c3b279e592aafac5812bee57d401f85ec9dc7089c77182951fd12f8e03f8be32d5b295432c96ad0c8557362f895ccad6b371478883d91dd9584eb0982f72cf95ace33595c90dcd2f8e03f857f0afa2f8c1a0969d2bbb15fc2be80eb0c860dd41b495a52bba513cab5800b1192571aad2c0eb0e9658a445f800d27052f8ead2807f0c565864b5882f705da2eb432c8bd308ba190c1ba8369167e2efc106814b018606ac0e793370f3605bc41b8be32d2213ec5ee56b1973a0bc403e85f518021964619845d0c860dd41b48b53183208340a581ab03261e243c68797104e073c0e9842107c158665e682f7184d569603f85bf0b7618ac32496b101d6190c1ba83690e6215a422a96b32d6a0bdc5998bb9029606ac061933702d605bc1058bc7029e13ecad293cf2c322f12b5ac755172217ccae5866b0d86226c61088ad09f61b9c3508c1ead6701fcb5880eb0c861cc42b4845506ea1d540c385bd0b7e16cc2dd862b0b0215f432485f10cd6226c3c588ad0dce5accaee938b2ba2513c00796052af55ace03796290326003cb02900f863a0c7c80756b180fe15fc2be969d8cb6593eb27969d08da00fcafa56af91462e441788bf6ad5b1cc45474c09980e13ec60456ab8f1e22ccaed56a986ea190ab40cdfd063638f28ddc187029646eab0cc6a12d014e2eb0c95dc886b4e2c21a48698a6e0f948ab484187565a2cb53886903e6210421a56a782de5a2cb52d22b03215a8e1ca84fb17295a8636195caa67b0e541f0486d82da0eac36584eb10d221b44208791267a07cc0c8569f872a1514778569d81da11b409094eb01b24d6c321569bad2213ec5ed568b82de5a2ab4cd01f04c23932732ce6504ce098c6fc569782da562ab4ac0830eb71dbc3ad56938a6214ac0e092c49ccb40f41308e64ad230e542a28428ad1f2de41d58b80ad1b052c99b568b87561b0c2755689911622aab42c16d031955f6abd8f3a9e6355f47985337841a4cdc0c6568387563dfab40cf5905263cfaae5c7552b9559c61ca8545029a3e1ab26c54f0a6158ce0ff8434a14717c4851501587b20f4c80a562d9bf240641ec903cac3337f4b19901e80ff161403f55fd829e082aaf5c0ef28760362961c0572586532aae8c0472bf9568e2a1871ca7a34f440c6550f827a082aa75c0ed29d5486e90d8190a9d7029405495732cbe1132622c6311889397673b8e5d08223722a08c5d1077506fe0e281bf09394ff6017922907a6015c91a5087858e421a990c16d27f9485e6dc8ec307a63b2217fc7b10fce0bfa8c4c4d32c11428e3aa9216a0f711bc7884f7ba9d61eb2772cf211dea0f2c77e4e679cce46f41e991889d773c846e583d31df9383e1d5956e8d6739dc8ba83cd232d0ec60ac8c1d08c2296a182c171104506d62e883b082b311a422e8a5c80ff06d40ac807f1c1e1acc14f82a11d96569475d82552bea57749908efd00b2174407d857f0afa0c141629670860b0c141214e0f8d660a7c1508ecb2b4a57d4aee8119044a3dec305942b2cde58a40a7808b1c1e082c1a283351dc93deead285810afe0d041a1960d1dca383c04996192b45383e02083191d291aceafa846d0d66095413195f52bba04642bf857d0e96196cb14800d008201141fc8e0f1ef541ae8d68f21081645d282ccf4306363d2a7bdc2252b8e4e0c1a8950f0c163d1c18c906a9c1f22fc1a0860b1c0b159c782889d235a456420f91a68d6757d4aee857f0b3a15f435996709ba304f4b2d46b381f60b14b1482fd00521f943d7822880ff05640da86b305420a4c03f825504c241ecb1a857f0afa55249b2905880ff05640da86b305260a8407d857f0afa1d2ca088e050cb60b140759635289e496cafb800b0052012c023958321465694ab5835706a20da4105807f167a383c5e8407f8afe57446e88f7b0b6a01fc6f383191c7d01fe02a86f5033e1ae41a2966b065209043df877300fe57940a58f9907a63f02af2cb3516722cfc1d585f1232d578e0a58fc0aba3496c05a8b3317862f3c7bd87530a924cbc3498bc90e3a14c42a688c5178a1e7453150a38afa571c7ab95270632428a9e9c0c703be4f4aaa7d14306323f02a87c6f72c59383e2b385311c1e2f9a8d4c1ad27b24b72707c53f2351374683b8dd11c1d41ee70f95a51c1d37461e6907a8d6705640da857f0afa1acc131825504c238146e8865aa7d71d440f84e05a8224faa6e8d4110afe15f46e883692ad658d4a2795c70016011cace8e0504a13746a08857d06f258d4a27800b008e374412895271c0b0d0430593ec9ba3571c6e8835106323812a27c0d92c36029cac395c6a82315fc2be80c703be07ac9e996710ad14fc61128e211bd20c6472053eda89e37929e9c0eb2b0e50ea531c15503ad1ace5cd80b502b206d42c1857f0afa298c59586b3173e0da4ab593d30cb64faeb27803f01b2069ca0853d381f616742be82c52b8e0bf4ac387e52c361ebc01482288d672e6c07d857f0b3a15f42a486b304521ec43f382fd058a196cb27806f034e2b14106814b27a6064a359c54900721acc5ce93bb03af075c0f781d8a7771a743a987990f3a22b446292b70e3a1cf4b4046b3807200bc3a9834106862e34562820d02da06243c4879711161aca83ec0390451298e324836706ea031c0ef81eb01962e3c5cf86fd0ea6) (q (ReplayFast.packedGroup 6 0x3cea243c3410cb22b145c98b8d090e2b145ca865701d601bc92e923b27a657441cf8b2b0ace59c23f2c86d0d2201fc07d8659058a19243f285f52dde2b845748ae308ba1a84b1386e3116620241ca96c4addf17d41a2865725b608b4303807d01d6586428581832a32082c1c8813b029e4ab419986832ddd395e32b923b1cae4f4caf056efaaf6563cb6847e5958a2e4c17e8b9d172a11743f296f10eaa1a843d796fb0dc601d445588b10fd62254847866b0b5608a2b68cdfd1cf20c7c72b562790da01fc11686570c0e01bcb7b923b02aa4f4c55b4e5781d648ecae88de4891354641c88489255921b603f86570d22181c32c86492dde5b44b1392db1cae0d04b80850110da29946188c411816117c071843490db0bec52e8a6110da295ab80d627173658445c6848790da121a72bd6d12c4e025453396f11cae5c0427d95c12e0629946188c4108be2102b81c2fb076229744208a60ae03025453396410a160d14a8c86a10d0639e2b7dc1512df55bc62f885f717351a46b7886912aef0cfc0758657034e48ec60ed577029e3a02348c6912e02141432c8c1d0aca2e446128adf184e17cc3aa864909f63084361921d0dca07d410688a9110a2d241b3837518221bf46145701ade22e4456f807f0cae181c116806f2dee48ec0a593d316915bfe5cd8ae700fe08b432b806f2dee48ec0a593d316a15866110821f2b8d1a4661296f100fe08b432986571722181c56f897912ee307c2cd81512dee5bf4b0c8341180a05b43a5874d0dea14040c98c210f0e1b2c34856fd82a217cc3aa96fb8d4207c2b7cd5e115c6055455b46918fe2218c34856f781d65bda348c4e927c211c41848690adef01bc13082672476574479d56f58d061aea373d08f04c2064a371c6e70e6e1b8ab79c72f0d715bc6b098c24addf194c32b807f2dde5bc417d8983130e4ab2b78c8e311c2166ab77c945128e4ab2b76c6c30dc95bae329807f0c815b46b078ae694cf299c6255641ac8230eab32d6d12cc95ba60de849cadcf06f40f647e986161b1419196e70fd207e4b7256e786461fa43f587fd11560d3439a86deadcb1fc4ac556e38d421a745ef56e18d4257b2b6fc0ab05155b7665886a119394fee9fd832ea73f01f4595483d8a2a20f49cf56db97262e74b458b96adb3054459b56d185425b4221ac17108695b5e38c96d5918e074ab69c6a51f895b468638293207d5a863a896a10dcd217e2a1839502a21a94b6784b910be2312b67c5430d4a1c7221ac3ab0d9610d242ec543072a0544352885d03195b360a58b36ad97552414580ab02395b2683c9074ad8f098c12a8e0cad87083490e5085ad864212b62c5f707c1421681e825521094c669b29318ad87098c12e8fd09fab099c12d82611fa95b061498e1ead7f17142e19178ab471d4434d95a29d9753ac0c94e9b9d963a6ab5ec54308530e54214485d897221743c456bb80f25a9ab50d6890e3952aea5586e0abbb030c0a595dca86b1b142b09434ad3b1d4434e85490c6e1c74ab1d56311814f569ea814b03f607fc99b55f58ea21a74aeec6370a92075c463871ca7ab084405e814b27a9514e05f8b48821702fc08540f9803a005c07c50c5a18a0f6485553eb83060cf29c5c69d27d505661308f3a80ff15fc2be807f02b2514cb4e833f2bb917b657682e915a90566b5085ed02b22b9c03f8ad505d22bb4aee8ae715aa089c2de85bf0b6616ec2c08341164a57d458385f727164144b14869d001e010459396052af55a862f6815915ce5a4651382f515a92b6e56d82f705da2b1ab07d60f05ee0be4509564faaf63cc41e995f6a82b05c427441598bda01fc315857f0afa19240ac82f705f25a84b27865b2bba0cfc1a08643159a2b5c1ba8463282a1d542f88ab50cd62284ae588390d865a44b5ccad309f62b42b50c62b0c92295450996130cb20d0c19f96112bb2290c22e95cc82b317b403f862b0afe15f432481592c9e196caee833f06822b7c5628ae908c617d43aa866b1136572c45686c30dce2b9435084fb15c50566315864914aa583cb09865906860564aec85030be25a849dc56ad8e6215a2077c0ef270558c6b188b3cad372fbc17a8ab2ac93052c0a88b7aabc3052caf0543586fa50d2b18cb5105ea28eab08ca4905f22e4aaecca6705ee5762807c26704c2403aabfc1ab266d55eeabd900faafa403c8285009aafe410479a831d2011551eaa38082abef4fc4b0854eb8ea21e243c7888b11661c5c39e86e08bdb17b4a29d6ad00fd513e5f682f515614b6eb3c96309dc7089cb244be383565a3241bd4eb01b117b65f1807f0afe15f4b27865b2bba0d04321837506d217b45b88c7f1796309465680c3041a052c0d582272d1a073c0b7879919421fb427d908f193117b603f857f0afa593c32d8643030e57741a095f508aa0da41ba8be30c5657dc2f68b3d177a030c106814b03565a340e7816f0f362f8441b969a8bdb01fc2bf857d2c9e196c075864306d20dd40c385bd0b7e16cc2dd858100fa17b491d95d1289e55ac00792db2c0a388409445ed80fe2f8c2bf857d2c9e196caee83412bee190c0c395f506d216f42df85b30b7616042f695a9023600340078041051a58141138f311dc6514c1e596b7852a3a82b27c57d2c9d57de5cd807d030e16f42d985bb0c9257d4625845508da17dc61886431082) (ReplayFast.packedGroup 6 0x30946208a55173611b403e884118613126373873716a2313410687510d3a052ca5684fb1881310e0e988c7918e4ada61ac16d01f930ce0b686c529551b9e39b8b51187608340a68b9b18660da460b85450fde1e643c587ed0dcd30ce39b8c3b189a1a6c5a88547173607d452a814d00fe1d2c0b186b9045a3efc601856725964c6260dc1ab291d30661c8838d2a3225fa60ac057075a493a607c209024530360b793d098073cfc12a8f4a97eb58eca114bf38a8e5b5a574c7550d3a18c4ae286de8e6f2ba40fa87370a0e2b6a574c1f50e6e2fcc57483750d7201fcb5881f5287a540c601869d2cd52ba60fa873717e601fc56d943d2a064ee4b2a81552d5e0e7c0d28ae897e70d0c56d4b55829a0e54b3885671f051fbe0d592848e6f1fbc0fa87372caa14141ba93b918061d4c318885f2d5d1cde1a08bf30e6e14149dc4737829608340b6818d17ea1e1c39b87530fe20cbc601830b06d22d525fac14b041a05b40c687890f2e222c5fa8c0306d215140e981ab16ab2d545c74bf58d4a151c318871c96ab0bc45fa483788e250e23f7d33103ea1fbc2c4858f0cb603b441b846d0ad207ac0904837a66207d43f785890b1e196c076846d0246048401f8836968f5aac0c647efa30e01fc5a38c0d02da2d541ba836916a63064a24820d0296303caf886930fde0c92607c1ab0d7630f49798545250a153c9204b55968e461c606807f0c925ac4627875316aa50746218c4f16a60de4106814b0a92302462481ad2daa4b72604c54d0e1a13047de4b55968e01fc35b8c4f2d62461c6068187187a1a940a8957723ce058c1b38c19283a0c2c8a34b47a662461c03f86490eaa2d1c1ba83670d6e2d5425084fb0ab615a42368c3496ab1d54b708b5502da1b143708755115222ac3f8888b2b160c2c60d8c130c625b3a5aac07f2d62301c60781510a8618c4abb81e923a12d1e8c3807f16aa0da4a2494352be21a4c27d942109421d5461985f10dc622a43f88c092b160c2c5a39639182930265a29639181150d603f8b5528920da43aa9187030e192435d95e102c64bccabb854f0d42301c609943518712d568c3807f0d6e5b443aa86492db605b45aa820d02965bbc0c6869d0f1e30a445985f12bb55bbe362816d0eaa52ac0a58b5596aa2d2423195ccadb701fcb588c0f168a1a740a585490c6255dc26991d0ada301fcb5881872bc2058cb7095779f8a1984abb524198921e543fe924097e72fcc1788b8cad77011c0af56b18c3218fa8c3c1f500fe50f4a8191872caa0dd435b8c030d3a5124b35c6312d5e17c48e9518783ea50f43aa807f230e061c3a6820d02965aec34986b7295a0da4b5881832cd60e342ed9615067a088c18a859b002e1944ac156bb83ea052c106943d0eaa01fca2495f118061a74a5684fb2d632ff41788b96acab2cac1788b4298072e7c1788c02ac4f1bf445d8718ac0721c44445187a30e4a92ad2c547264955de7e195038ba6180a8c3c183030e4cc40fa807f0e961d349dc943d0d76540c0b181dd06ce461ca96833d2596093aa81c6a102a25abc30585f11f8548d601792352451512630c8640a87b30041788b9ca7732fec1788b94a66307d452a52a5830e142a8f6c2112d75403e3a8869b0dc1218e0c188632a313d1e009802101b1395e9058160891b12348f64c4386ce13ec60c96551885383e2a6924a990b159ca4a4c35986a30846028c292caa3042622d4492be130d623185f10eaa311436187e52b9618c461a4c4598123114ae64c3396923084106814b295a1a4c34e95f118512ba62f883951f112b963508155017e3a5a570c221043e088c0a783628fcb1f94b454add8d3a52b2436c1510d4252aa431c68f0679202602381608d2326244c5859a886b403cafb4305807e024a0fac1f50a0e0c14abb81f4876340a41e6901e860b07d419f86910cb21924b20830514ca30c4605845f01c610d495243058686299cb78833f0762121c45988a91012210c3f8850327720c1443182fb26622972431c30500f6096ca1e8a56860b58447078a3e83eb195c348886d2c324b6c18281f50a0a2b9c56285f50cb22b8422e807f045a195c303834515d212243aa8ae507561b0c81486e504c222cc404933083eb0c1432b886d0d224b6cb0c807f0c0e19640fa8c312dfe115c2828659186219241a28c4b0912210462041f5860a1414348807f10da586432b92db060a218c03e85f5045a181c32c874b0c92395c2b18f47255a540c61987550d862b7490e86e509a212fc35681f5041a22a461a8b4b110a0d9c8f68c84aa0701fc43696190c921964348865725b60c14431807d0bea395c7a392ad045a181c22e83ab10825ac456e91970d5a50727a3c97b131611744204e57ac32195c96d8345091208b430386590c9225fc6168c43255a11743aa8add0d261ab43718c452b892b76b689629007e0104022927d2af6159c34784e290c7141432c8345173a1224b788755172e5b6c3f2c6c310c6540a182c86d00fe195c34886070cb20c145738c3118765bfc0a881930f0e1e3c43188b3090e312c1a08c0b02da1404b018c40890f5bc435086e2860b21b4348807f0cb21f941a084870bea395c5708ae315ba1174b13850115ca1b2c1824e578d2201fc43687e5090e17d41a0822d0cae181c3a5807d1cae58a4ad288bf00820d9caf08f4704aa))))) (q (q (q (ReplayFast.packedGroup 6 0x21d68688293052a414c9328f248fc7188c144451585da0bdc3248baf0c6a14545d388a32cde118cae586c309f62ea228ac5430d3659bcb5041d582de1b0c436409f83aa29ec04f818f00fe0754b0c8515123e2c9455f87e309f6512458f8c450d865a7459347e3813e145455f8b25031e2c643508155018615140eb87990fda0c9c1138ad48a2b0754b0c809f00fe14543f185592a0651242b48c452be213541c7891112423d1c2f88e048fc7063c04f807f02c651243f18ac11636055431a839f16120e547c547e380fe063c04f944902c60bdc55a8ad10d42055431a85452aee5bcc7de451583aa586404f865900fe14543f1892116262b0459492ad265e21d459147e38a2a01fc0c7809f05ee1f8a43ad6631c1d1f8ea8196b10c922b6456685f10fc5145604f81630a2a2b0458d815510e9145604f807f2d62540c35c8163031e145446f8155157659b456148df960259b458e45158d7201fcabb8a350d3a17c4b6e41d5813e063c0ea9690891306ac3508155064a58dc0e741d5ac1e027e0ea84890a2a0dd453d809e8a2b0754244865919862824503818f00fe2e14106883f0296237c4ab83692892323462294170356332c0b181cf0a8a1e54437851519ae153c7de82a11e71255e5c2814b00fe063cb588cd912ae13ec66994170a9205bc9fa495799b2332c352895691bf49948dc923a891307542448a7b2bb1218eb23829f1dc91226329818f00fe1224b0c886328922b8443181d5031e0bdc46f8a9f82962cfa46fc37900fe51240c782f70cb22f4c59f8bf10c6a4cbc2a48c0917d1218e0ea818f05ee01fc8dd81632892540c1cf962510c521d603f96b10d7255dca818a35292a19841cf8f8b10ea159c7de4875895e333c2a48b7c90c72f3459f8b5517b91226aec81d583aa29ec0ea86590912156c547448991be07540c7865900fe0dd4b5895030912194c35c898508de0e7c2b4940903d607a41fa886302a22a9463a8c99199a4ebc31b94ea90c73f1443a8fa6891301fc1ba96b10cae19640c7874d16c22ffc11680952cae4b6c8478ee3255a293c03c91ed24262f840ef958710c5075603f950311be063c54f81d509120d12570c369188a004c0108f4723ee0a3474d4489a892586432b8659045a4b6c8478489188a2b8459e8b712d1e17dc113902895c308340a58ae1018657d45f78cc519aa01f4b534ae1995e030cafa41d5868a01fc54f88df03aa5124b0c95030cae063c11692db211e4ab4570966124b92b8628585672a321a0c9794a9f80fe540c46f8659031e01fc04a96572c6208b47718a4f2cce01e405e93d495070a8414f8e9494ff1d4492041d580fe5ac40c7964902c6261435c89571f8a49940ea495782c61ae479f82a11f89237e46f895714f701fc1ba96b106ce194c32b818f27a608b491d8e9b2a6a58a251ac18f00fe3f0415082a324ee49947494a33829605445af47e38eaa18cc34e87e30dc613444588569112a11543354957868a237cb0c807f2a06063c17b865725b628cc1b49449146a1d5432c8c450912255c4ae93b912b128d603f9449045a195c96d8653031e058c51a85f1285655acb1a95c72c423f4419982a10632450a51ac2f7178a2ccc0a893150c6a1514a808fbc946701fc116865725b6063cb58961901d6540c3aa82f70cb228cc2448a350be250acae886352bc6579251acb3324822f3a519c1630d725b8c98a96cd2aed237e46f83750eaa063c17b86590c925844b3e86e708ba17c4319869d2d65237e03f950311be063c53f83690cb228cc2ac8a8e94671d5417c8163146605b49429331146a28e4ac586a102a21fcc3f5832494670be453e8a33150229ec2f8820d02961a840d58fc30dc61cb44598fc10f3a0a8c0e74a7f8e9601fca8188df06f22b84b588755031e0be432c864925d613ec9bd92ad14fe1b1454186330d3a1b8445488ab0fe2222ca17871d0e2e08cc29a86fb029e15a492584552b9a2a52541c75515362a7c9dc8aac94ff1d5453e8a7f15064ee62f887e4a6f723ac47688e711fe117431995cca5d70be40b186b9262a28e40a592ea91bf1d540c782f905ee195c32c807f0e9a2d84b08967d11be577c2f892ad25b61f941168a4d029613eca8c81630d1e1a0cabe5331a50a0c2c51a52eb954e058c35c86330d3a3f12942c20d02da1b140a5886d031a2a2c3c3830b2dc9490634e95dca30f024c01f8120a11f004c00d89db12c6024c7714fd1a4ee3d5e15082931ead12362aa848c9c1702d491d4bff97a20bd454e4bf591be0be44b14b618442087c1118b6094b3577cb18483fabb2513a39bc22306791b9eb4d82f705f2294a243c45716a9063e2438343031e141424344e79c1609847e8418f8e6e2b9c0c78c3a87bb0eac0b7937b107e1e2c412886703160f7425584e683eb176cb0e418f83ea1cdc5ff848706822e6c605823502a205b4612807d14b2063a243c4870a0e1b9a243cbf50e6e30ec0fa873717fe1b9c19f8b9b181608d461292eb090d312645686e28dcf1b9c39b8ae68dcf1b9c5fac73718951b9e3738c4909f61cdc324837506ce31046268c170ac61b0c3a8869d17e9312637387371891313e2c4858f0cb5312661d837506ce313460b86fd02a2150c95b88c10f161fb40c9908f04c22e6a420c5650a2a1bfcb0146e78e6e07d432486e7189215642b484fb08aa) (q (ReplayFast.packedGroup 6 0x596ab4dc0110032024ab48c5b30c815a3e2de945aac43017cb10567d895a3bbab37c5f32d8559b675383ff1d4959ae8e484ab1f854abe93e9620a1c74abc79f48d1a1c623449705667883610848705661acc23db42578f5cacc312cc25890eaacb73fdc881825920c5395e2698e569cab39548d9918307a6398ab2bc755295959562ee824ca4eb03949e84e038c2e49d44404deb9bd6380ab23c4bd23f556ee2ee95baac77479414d8ebeac7338c41328ffe9b7336e414e82a51bd9512632d94489b8337041e58dc8ac6f0f641e69198ac6b17dc2fa8ccaac671d543f25305a60a3a22737c4af094639bab18c5bd2891493e02c924e9bd73f54b638deaa3a716948e956298b52168c82756258b4a16ac2d89174ac431774127561da23212d47b5515fa2be16bc2d890eaac07016410b80a1249d542ea858dd91bc212a46f4550baa1612d42558e6eaa1739442568e48a55f12ac8234fd1808e131c7e84e03a0ca38bc7018deea0cb41949578fc8a0cb099412b9064a1c74b8425684b521c54376007950a9c07099412c8e029c2738c46f7829b1c25389e71390e121ba3892713d60321ba0f247135603ac0638aa86ec3d107ae4372b09d10505364262b08d6111c56440c1ec90e0ac2358441ea83db1c49584671783d721cd303e60793c7024655cc5aa50f1a1e238bc71383cb1c4943c687883d307b24372b07cbcb08b22f0aae8c5590ad143167c483d71bc9386e8628e151c3a0f5470d50c5a18a0f6cae84db99b720a6c6da50cd8532433275ecdcb1d7a37fa82fc05700aa417a9fac68f27e9021e0178086ac070f3487655adab5a0a84789829f2b5957f67fb82a51dad57d67fe909b05364452af8ce9b031d5796201841521bd578e849829b1fe142567f9829b21290b4e3ed82d2abbf04ec24c55dd8022007c06c55db8be219caaeccfb309523e1a468c8d11ec93bee1e68efaaba30f5c85655cd912a19b2ae4c6fd03565716b6a871aab4b16ecab0558b899e51baac3c7ed064955f600b81c6a11f188421c83f48ff7188c147908f0156082a3a3c37b0d8a0c2c3a387fb100e507eac581f906993c162a98732913b3c14a0f889d084a10848ad55778616080c402944080e31b0c0b78070aa6b0164122550f8f1653ae03c8192a91f01e490dc16f2436508a9a8c54726a1521e318944c95c32b849c953558aa24d523fbc7e10fed513e01f80d2a88f47042b391d0a87b22a41865435841a4fe2a10c6190c79505e362830c8c7718ec2cd5411a9ce5aea9fac14109394f562a78732a7a745948c583cd1cd14ee65aa84f8a75f0164a08537b807e023a99bc20f06165692868c7510ac64342998c30b28814c963ce81d6a46748cc04253158022007c069517b8016521a60ed4e70629246e4898c1d1222246c8bd891ca5d70f2ca6552db87963cc2942c40708423c1a93bc74d067a490610591ed2cb548de2dd863ca3db04e4a8751439f76412418c913c94ff083453f50d18d861a74a2a88a9288d4326076846d0241423e0578cce9fa304dc0b04fc78be21d54b594f3982da0caa772cfc71e793b8e34283129c3f03b4226406d81d201b2707c5cb047d38160179236999f188c1474cc58b6a540a661c0cf023931a600e8314988b176c1df417f81d205fc036465b8afa196a621c6a10d3a2c7260ec91108ae244a604c14b26492ffe110821d05852fa62b3916e97a716cca81465b8afe196a51ac62107f117b68b991cf0796465204fc09f034e17b23f5d43b01ad17b604f85ed146a01fca81822d033e2ea40c786530cae01fc96d87eb16f92ea616c82db2bf92df6b0996568fc71f8cb6f921e96bf04f41a9830e96ab01941e14a358bda28d2275c6c3075658cc27545ed813e069c04f85ed0cae03ac5af811c8bdb027c0c7807f16aa4994a81919b0a0651242f685870bb65b2c28a4b55831e01fc08e80e7045a2d525b0d6c11bfd2d7e19f8c1c96ab512474d8623051521d618593e08bdb063c03f85ed0ca203b4b658123087a1fae32085148bdb196c1df86230c321456b1082930542433485a83d31c3d1236057820a83b30294051820a813f063c04f81d915b617b20ecc18f03b20ba428a807f0e9612345f6837506d22cf45de820d029609c40d594490186073c3ca87fd069e1cd439e86ff17ce153c39986930fd512360c781d905d2145404f807f0e965ac45f78bed045a1a745aa83670fc62ef4ad788751d3609c435b86b903d64324246853d17cd2d560c781d905d214545f68bef0d3a1d44aee8b3c965304dc0af4b23808e036400e816094ff052c4ab41d98a2a027c0ec8b5b06ea027c28a807f289207645ad8c6b031e31b43a8863706ce1f8c62b86fd0d3a21d438b86b9118213ec456942318d1076628a809f031e29fc63681d901860da462b814b09f606ac99b816f18d1076628a809f041a31ac0c78c63029a030c2a281d90d421e643c588ad03261b8c1338baa94ff145404f8c6b14fe063a589c4fb18d12b868f4944c90eb063c03f887494f7052c10687510d3a30ca51ad65d031d255e37d8541035a310a3f5c14b041a1b84a5588b3115607e43ce87eb039e0a7c19348df9e520a5c79e48a3ab921b8a28ac07f2892027c28a8a5506d21f8c1ba818f05da0bdca81822d165a3a6c0a58fd12ba2011c07380d88a2b027c0c782ed05ee2eb404f8515031d) (ReplayFast.packedGroup 6 0x353e40897352eb6353c20a84131b51353ea0c85810afe167422a85bf082e104c1ff8d391b1a342401e925b262e367c6a792c9063e348a6a7c03d1b02501c1d994051042353c3db83ef1ab95d6e20b97632e6a2044a0c85850b0615fc2ce97652ece12a498b9757005200c401d885110320ecc20a83ff2ed616fc6938d8519e23644bad9768aed716142c1857f19be34446988d3300c25da6054925b004e04c44e75767aec65d942bf97670b7e34dca3f83ff1a655d9e29a857f082a0ffcbac576599f216fc20a8d0caec75cd42f38811283216042ce8225007a171c98b841707fe489418f82c12ec54cce02380d329ce028c052933302c15d8e6838cf72a0a340abb0c4b509764b52b9ac81128325cd296ac561192d131e26392d4aa0b131ca82575f863e3452baec31f1a4d5d6e2b2856300a601841da8d84a62f12a498b5735ae6a12bc2548415082e0ffcbad57358b3a105c209841507fe5cd4bad931787364c5cbab575b8afe5d642d98d0b1b4e363ca3f8da0aeb336a46868d9128fe368ababc5610ac619e423e5735807a5cd42d985b91a795cd601e8d3b0b7e10546d654198afe15f4b9a941907ae0f541e48cef1b0656a4b2f8061034e5d5c20b841307fe342c6d38d8f2ae6147c9265757a6f6105c6855419ae6a35d41e783db1ad6338c03081a728325d540475419ae6a35d41e78d6b07b6338c9308cff0afa51f42768d71034e19e4ad480612cbe03b4bab8d53283221643db953f1a5e10742df8d76a83315842b1848508fa049c09684a128323462babc5850b06082c9d897558082010c68c9753863e34ba930c57d28fa069cad480610b0a160cba9937b01da031c9305753807e15f4a3e84ed1ae256a4030965f0b0a160c2b097532ae6354c0ec8669004e04cc0e08d19095a13ec6645753807e5d360ec80d2939f273c92657358b665cd46bb841d0832100c67f8d731ada07ac054857f24b6493428f85b91a5e5d34ba8c31f260e3462ba6d74d2e9e55cc069574f808e5d02ba6c1992e8105d633c85850b0615842b1848508fa049c09684a11a32011c0f3802701a605840ba9572ae970c6c6b257498152009aba3c0a7004d5d163328d52ae830c7c68c57358b660f5c1e485850b0615fc2be8417082a0ffc6868d8519e2364492d8445007e0184b2f924d01524f6c013481190225d046bc481190220f5c1ea83c9082e104c20a83ff19ea36bc6c38d0f1b5636c46c985d72bae110ca3e948b09e614743a74811ae6a34a42b085632e8235e401d8417082610541ff8d0f1b5636c46c9861d28fe369409684ab08fe1d8c408839b0b625d0e96c8d3eae835d042de8db1083a1064687961f1b555d061cf931f099e343c20d8daa876715942b183b2ae7f4c5cb9c573d89424c9ab9cc5610ac604b423f5735ae6a35e4b9c96beae7704dc0135739ae6a135c6bc573780ae0ed21d3c4d7074d5cd620b8413082a0ffc6878dab1b62364c02381e705824d0ab99c0ed02415cc623588470f6154262d89508ae5f00ac041572d90421d643db888d245218d4a654e038432380ab95c04300be0242a29c54f0ad14da6108807724391f3e05987cea14f01ac9b4423b801e08ea80ac011003e03527b7c5910b061912797cf2f063e0c6c7b74e15a14e42b41e98e149beb0304a2943b19bea40541d85729834e0694b2753698bc60f0a6facdfd1be60f2c6fa500386b24da2797cf2f063a400ab93c5870afe1822b92c68906215c8e7959721863a3fbab6ed6dd0d4a1a7464d571fae3e27d43508a0eae3f1a9434e89f2ae3b3ef47c584071f495c6e03b95f6ae330ad406b46878d161a1c3a757178da21d3c34584f8ae2b43a4872840d21bd406e252901aa08712a482155bd858256f2b89c5bd23f15c46261936085ff0a7ca9f826305fd5c3e1578168ae1b1764128570b8ea21bf49c991e90e315c26340867f0e9d48ae2058ede85ab1bccb7940e581ca0b5231dc14d031a48ac27446398c7218eab83c64b08c219c257ec21115f940168028fdcae0b125429956c7ad8e2f12b81c3bf188a5c062ef874eadef563430156e3adc65bdab7fc57b05ca196462251c9894612bc8e452f5a8a2009c97f805f05c925e64bc92f52c955bde5ee86a517e15bbe008801901215b962f888a32bb55b8603283c0abb71d54aed44eb8c961d542f886731136228443384eaad135a2438b44eb908613aab6dd0e1220212c47b156d78b12180ab6ac64d110959ae2f886e492f359ac8bb497792ee25e401356d18b122d52b30d66121ca444c25a8f66ad9b018404856cba1ca0f6471656c797ba17c45ed56c3a1ca44242558f66ad83083c05e91a8ad7f013c1d056b38c4a0fd2b57c5d70c0d5aae13094d8a4af015c330859f04ce172c1e994d28ba7174c92b5349a6923b6ab53c5f50cdd5a7676d8299213549561799254915f0bb44574ebf9d363afaaddc6232b7558a62d896289fa3079c7e8564d8e0a5932b3cc5bf2d7d568631195a082fb1b440be54d98b565362b0ac5e32c2956ae31095aaa70f12849c343af870a0eba2eec5dd2cf13c2621e95829e033c04775cf09082a10742018eeaac7719641c7969d14694796007801701253afe8f2963b1d7e0a6476e56a1808a40b28adc9f9140211cc4f850cda09e43347904f099e12101420b915a9e133bd41ff8f08ad3b007c956565ba10a))) (q (ReplayFast.packedGroup 6 0x13c41d2820b015a5652369c3f3074a20442b086d309a649341fa93330952105c64b83c91a0218b627a862c8da720441f983a50da5273e2b2856109f632d2369d24d07f602b499984170b5a33dc01d820b262e13d41e48d0087e70e940ba88110a2e147428f8cbf0b5a49841f984fb0a0614042a897551b42273c0ba8da1071e021c368975b0302082c222844709f25c5c369575b902216b40ba802900824c5cbacc3d719dd5d5604396f6ae9f0c7c69b49cf9a4a00ec98b84170792342c6c184f5139d4cce20b8d06a6470b043205261810e0e9465f925b082a105c686854f0c7932fe28e8175010e53546ba88478a025bda368c01100460582235c5d50da2166a1d2c61d08d6021c0ba8dad0b0e0e92235c587010e13ec1cf846a8bf332fc34d8cc088d705d404385010c06065a1d2c5010c05065e20a8d7482eb20440ba865f082a0e942fc8197080610746b68cff015221146b8846b108e13cc93092d58c4a18843a7526189ea273c92d48479ada02a44228d71108e49342a685630aa24ccc68c84ad198d211e2c3884707e20f1c2a8917a908f15842b18cd0908b13b425d85172b2a163c24b446b882a197c07d8565108e2144422846b07b6338c441c061109700fcaaa48478cf215842b19757090a1284256812723ae34620cbc1970bf305d404385f902ea105442543a582ea10541d2884710952126148928e908f0e940ba80870bf3106420e91f9009634221d2c175082a021c2fc83cf07b635ac67284cf074917e64088175082a021c2fc8d6b099e107493045f982ea197c2018811082a16840438565070a172c1d9881d10361d6440c8763108e223423585f9083a03ec4418849099e4982424cd711ada33fc05488489107168425d92611ada33fc28b947f27ea4b543078d650d2e086c4415261a6464764a3797409a9f012c05480d290f721ec697417582ea49846a7574b8c3a166aba0ccf729cb0c7c67c5261810e204493091f9009e01449b084cf298b348ca03c31f1a71498604391f900a2013c025881124c2106c67b5261863e106c67c4d4f82ea021c40891f907460144263cd2707c70c7c69e4197810e53520bac197082e05d40cb8d4f102216841f184a9262e00ec6938d61082619a46d484d319310f8e1f183ff1b210f8e20983e31b4636a4bac85170b1e131cbb08d269a9f20446a7841708260b041ff92610c3a16842b28d09280e341c25493172eae00a4018803b10a2336c67b8819108a33f41d986691a0211ac03081a301f6023aa03c5172b2a007405680b109761264278820aa4c30b0420b8d029a9f021c20983ff248a48946c648918c3a5392050c5650ac2028430b8386832f35dc0ba819711224b6467f4891810e0af4448861d080a35b2448c8910c8a11549ad85610186106c5b7854f1ae522462b08c23080a106c6b68d730c3a153c322419782ea2044697889119c6353c914831b05220c7c6b28d19044604d4ba7804703ca586c7a381972886035a6a7cd2f04ca00bc40885a10f5a1ed43d787590ee61d741d98d6b1a9e35c4276857b1a82173402a85fb08ce020a6a7c7b50ee61eb442785610ac619e4242800524c2020a448cd2f02ea20444488d712e821304a629406912320442b085630cf20c7c68c88911ad60ecc40e87632eae12142508d4e9123018440886790ac2158c22a81a30082023c4488485024e5d2a448c0fb0aca21444228890ae97010403081a3011e0e340978d650446009ca21815f018e0482b98c5870c815316276849b2e95353e093958e82eb0f541e7808707b605d46b58ce310220184baa955482eb47e498f945b073e336c11e975a810f204404385b70b8a16f40ba8d4f1b5a34f41ed8cf1278a135cbae4d4f9a9e16dc2c094c51b420e7420c902d1b4d531625e83a1278a003c67792c507a213b46c14d4f87b60f3c2be94c51a9e5cc425e841d1a0d5d6e25e8ceaae630e849e2800b19ca520c6754d4f8b8a0e746a783a0a98b171402593851a9f353c8168419063e135c6914d4fa05a106469c4175810e20440ba8d4f298a5cc2ba2c0610125531632f94c4ae63353c2de8d610cd253162b18ca109f64e12a0cc13502c9353e2de85c51a9e34f420e8cf89a9f353ca0c83a1009e0c7c67b54198b7a343420c84cf1a11353e2de9731083a3582426c44516a905d604385b702ea342c2db85bd083a36b20bac0870b8a16dc69d85bd1b5a204418f8d250832369c26e9384810f15fc40885652832353c043975b1aee10742018cff1ada02a4a3f925b249a35c428f817510a22114a628d750b7234bc426974508d553164088d4f010e5d6c6bb841d19fe15fc2018d6d28fe35c4054925b249a147c0ba81eb10a22114a0c85650bce197c2e3846b00925312badd4190b6635d42df8d2f2e6a5d3e67f8d532e631594334953f020a5cc2b9ac73129a30b043215261820e354a448d73508d521eea9f8d52909307acbab80d3095a2122426c0fb015207acba780d2810f353c0438d750b6635dc425c4191ae521260238d18810f353c6b988110832106c6bb85bf1a5e354c67f94190b3a15942b081fd040219a4131884b0c0253446b5926119c6041c235884d10921dd443d80870d421a74b46854a909719a4a0c8565111a22443ac884b076611ac6b5810724c2338ab9ac6691aa5501e6b585cb07661d6444694cf1aa5) (q (ReplayFast.packedGroup 6 0x23be2c985850c7921c62c885830c7921b62be83c48f773c042b3889c84871eec1214865803a00340af45fb8b9a17ea423c393113e105c2098f1c90230d0c30547c98432026c3ab4745842e493a3a0c10124ad15c616385708e7728641858a1a8ddb04b4256867909051ac63588f7d09523dd2358c4b5095644ea355c04b01a515c604d85710ada15ac32ac7c904f515c6114862d0f5a15c43e3827a8ca3169413292292736548a316cf7b045117e656a814b1679113618586c50dfa50f43f887fd283d1006185944102aa561c40043f5ac2a03dc85341fd8e2e1cfc33641f790e221920bcc6b10d56166a043cdbd1b9a0c6c6da405188aa158c39d81f703fa15842b2874100a21a4c04381791972273c2818b0f07ea2ddc2b483bd0e5e33021fac56502f2021c2b085631972140427d805108aa4d6c35c4179998e021c02885650ac61534a3d81790a021bc464984011ba611320bcc54f0a9a05e20e1c1c30bf10fc601f9748874b4f6438c420199a6166c1f88530810f014466384d10402021c2b18c948403331c02884d1198e014428096f2810f11542b48201010e15842b1854f07e90afe46088ad201d080615f86db04010afe04384a10ac6115415f9409074a18b432888470a15194604385630a12118c58f462d810e0144250947b030e142c37486f108021134a3e857d0b12195431686bc874b0144349874103fa07dc39d856319462db42848b03077a0e921f9c5d728f90afe04385610ac6327c2b080870ac60fca043c0870ca203b42b082be889b1134bac8d748ca3128402884550a0215a42a786b88c5b1c143a7444d87aa0f6c67140878a02128402880870d710ef62a393cd26a1021e043845528a5080625081798d720142043c455077a1284028808702f2113c2268651071a08042e091fb0022166a100c5010a061584100881108c627fc2cd42018ac208020bcc0510942021ca3d85610a02140c0bc8201960a329c2b08ca90942014434987450e8207dc100873b08aa52ac370814d11562dbc445935b0ad21ad465585350b6a23bc38a43bd8caa0ef422841798a0205e40288443198a100637683d5079e35aa0bcc45508a213cc3a7862524c218b2043c051010e1bd439d820103ee15843a2886d02f215842318cd682f31cec10081f70ac21d14028886d0d2610040bc94ab08c62c820bcc68302f110060288683080205e60bc8cbf2e11100639d820103ee15843a2886d0b1e054492690c90801021e3a2856103ee080439d8455089e021c436c5030a022c144368ca8810f140404345d38b020e7a043c4a100a216042e98aa10b020e7c0434aa188c6158466b85f717cd27461c785bb2e9523be20a865f1ae9204602885bb0b8220446c883ff1aed204620184151ad91b4ea468c9c8bf30704013440188ca289215fc401057e329a200c46508c62aba15fc4671529065e225844d0e9a082427c4175838a4de2028c56302ea01442828197074a0afc64a43a588aa514c2b18ca508c6335215fc6a51021065e0ba86d2810f363c1ff8d7480a305d402880870aca158c66386d30a9e15341cf82bf19662a840cb9282857f0e94408869b057d0e962b285631976328c0cb846525062aaa15fc8110aca158c6528cbd08ca065c9418aac82eb0e94280850309f6021c1cf82bf00a220440ba84130952105c1ff84b51b1a340c68e8fd11b1505d60288175010e35d46b68403080235dc6b987252ded0afe477808709f60e7c1d2850100a205d440885650ac211541ca8d751ada100c20284011aee33fc6b98bd3057e157c0f38d19095a35c4276844b0bf10afe27d839f0a06502415f864516461c2c68c874f095a13bc6b842bf857e5d4469748ef9022140427d96dc874b140427d8051010e15942b08455198e0e946488c9713a2274c2a7839f032e112c27983bd1cad0e9627d8cc700a214041d28cb7010e0e7c2b0845508c6119447781970a9e3322477c4fb0ac2112c941838d09e60ef455188ef1caf1d3c669c7090e16166a65bc8110aca158465a854f0d3a32da0cbc175010e1d2ca1096f7032e36b21d2c463199501461d2817500a2369c66984131ae9334e0288175010e334c1d2817500a2106c6d34051810e204472b84130832106c028931b1aee1874991405199fe47f48fc8cf700a2539272bc3a5010e204472b91fd23f2348c02894069caf0e946b98415082e36a4684861d010e4c8a669d31f1a15331e22a8568908f1424651846319a51bb66c183c91ae9147e0768450888f013c8fd44458b5a4c5a1d2c3a50ac2158c1fa851f0a2e11141d28087102215942b1854d073e111c6598c93072a35ac6b883d1095a338c68c92532581111e1d284450a2e1534043839f108e204428e854f0aa2158c1f886ed088e540c31e85091cae325664a8463198d395e9998415083a35c467f84ad1a32011c72b53339aee12a46d146ed8ac6115422880ed0e9e1bb45508aad08ca329434d8ca2955b2ab434d8aaa954332542328aa0908f05d440885631b42360c6ba84a907923252222c8470a3e14741d29703088a110cb808cd1acbe082a423c3a50da715842b183f5993e0fce2318cd0874b05d40438455074a0fcc369933307ea0fec00680ad23f235d4423862d08a1211e3a58846a6670fcc1d292608da70fcc1d286d324c302c41fd4cbf8e9a110c27c46d38da6) (ReplayFast.packedGroup 6 0x480c7b985671eed0faea8b843723f2002c006949307850e7621b83c28207040c1f584d5253a0e721f5c4cf02050e76212900d063e4502081c103001e0e82081c5d30d8e01bca378145083a104421184250c5602d4081871d0fa61d141cf947b07420fac899839d22591c7608185d30d8e05142088423084a02d4037946f0c561f0c3a285e7073e51ec1d083eb226d040e2e986c700de51bc0a28411084a18ac05a87450e3a44dc3e185e702051c763638145083a104431580b50fa61f541cf85c1073a44d42569132873b15fca379517074200341ce83f92272449c21583d30e391f56037946f225a040e1cf947b02060e823a2d46f258a13b43a287c30d9244bc3e9c5b729a91f0e993913c8e8b1d141e991290d9244923a2c59f258a13943a286c90f8640323a2c59f200e1d1489247c3a2521d16132972d28d11c762cf900b224e0994b9693708e371d649b846c78822109436346c98a2e1272363c39f278a0e842bf8e3b1c6e00341ce95951c711a8e361966a8ce3083c05f93948cdb15048d4436388d24eaa1a6c57f0b1e1af21a5c26527f90d262d9863c86630b1ca9e432d8b12160430443278ea6537a191c5450fdd0b462c0863c859f06ac1a4426b86a60c5a089c0412e75043608681f3022509a6204885481cb089c6f740bb963209a458d80bb157a0394571826b15f20d041b98af3163a0c2ca2088010fea4f842808b14855b1cf41a6426b81ca0d9457140e595a2039451080bb157a02f410784670c6a09aa134cb1901ca28840d78ae304d202ec55e80bd041e18d4568826ba7562c02134c0e51442119c58c411f817e0e92072c0e51636047c57181af86e62c7419183650d3a2c6457c86fd256e2b4446085f31891047e0728b1b035e09bc05d8291023e03acae382e302c62c6404f8ad1068a0b3c11385f306663cac7fe8fef164207be18e9000823f06bc575827115f20da458e81ef0c6e0da458e832301ca2c6c34e875101762af438e88c30fae047c1138ad081cb2b440d7826f01ca2c741b98ae3044e2c6417b826901d6571c1a088c915e60da41678017064e0c3c7f7426981ca2c741b98ae3035e0da4575827115f1039605d8abd06460394571836506822be457981ab0dfa0c2c1a687fd11762c6411ac753290d03960728b18823f030c31b82ac81cb2b4411381af04de18cc17b834115e6047c46187d7055a02d40728aeb01d6571c91d805f1191039611a80e4823f2bcc56882f70c661d4c11380bb157a0c8c0d7826f289a1c6c96e8af90e7a1be458b81c506c60c2464a8aeb046a0cb43f987d32675039632682f70c66230445d88c30f8a1f6c3eb889504d20394156957100de2c3405a8455023d06be1358b1d064606bc05d8abd06822c6c35c869d2e162be41b28ad115c6089c3ff8b1c84d706bc1b9826b059e0d0458d8ad115c6089c58c82f70be6182c7fe42cfa3720aa6115923a84d706bc1a08b1b16320dcc5718ad115d60ba432687550be6089c31a82a90fb219b20d7cb19059e2c741b98ae315e602ec55e8ad105ee089c19381af0e860cc41358aeb06d22be40d583491002200c3e287d704da0a9c0378e0a84d708d416887c304d50cc62fa8b00864f0c2c19341af859e2c7405d8abd035e06ac193c36915f106be1678b1d06e62b8c56882f715e60c9c57580eb06d22be41a488010fea0cbc19681af0466053a193c64d046a1fdc16842cf96320b3c571832706461d4c1b2948715f10c9e05d8abd11761ff49c9836515f10b3e58c82cf05ee2b42191c0bb0a922af2167caf316322b4431980bb157a1d4c11382a90faa1f443eb87d30fda1fd43ed87fd118622649c98af9059e152438d873d0e7e22f43388aeb08aa497405d8abd0ea618cc2a492dd162e058c568822705221c441919663192a0d448dc972286472b4437a8330859f2c6c31987110d3a0c9c35c9427223240040e692d91dbd09e62d1827787b249aa0f7caeb05d22b420d7c16b041502ee1b88ad115c602ec17b8b1881770dd458e8a8716362b441b88ae306822bcc1b38af906160b3c57586fd044e0d2c137827704f24cac5868bd3069a07ec0fc81ef035206bc64a8a211632159418589150ea618cc32584672e0e48e444d88a1112e02ec3f687f510865154191832b2ade1b1c36486a30e89325607595c705c6082c32b8fea97a70dd458e8a8716362b441b88ae306822bcc1b38af906160b3c575834b04de4cac586822710061f5c44a8b190ea618cc3259707055a55c451080b508aa49f21a5c375163a2a1c58d8ad106e22b8c1a08af306ce2be418586fd044e0d2c40187d70c6e0aa2167c6fd05d208d413882cf06961d0c40187e105a12dde2be85890d792a1e1b88ae306ea2c7434e86db0d722b4411387ff96320cc617b86332002484488c42cf8dfa09c416781fb03fe0d3ca1b83308fbf0a1c3eec0ab09190b3e13886fd059e1f7c3ee87f50ffe2a1c19847f78fee0cb2590c74b2b1a496258fc519092d2abe5578f251dee105478a4b0f871621c43dd4b058836106477a4b0396064b448174b03880a105c80b4aaf955e105c21191c0955f45e420e9164955b2ab420b842323792ab68ba841d22c12aae30e83fa9547164c2c28644908f10544234aa191de2ffa50cc2251e5e448c18c8f8c93ff18d431b8ccc939f5074625863719b118162c685850c09)))) (q (q (ReplayFast.packedGroup 6 0x7242ca80250b06004c18a815f045e0d0449086b70ea21a74afb83a502021fdc800411f841e14d41a184ff067e26dc4dc89ad0ea21a7437e811e89ff06ac19f89ac84073f4427f8365071e0e441be8203035206b40d589c3139626f4487853306861be44e487510d8a4adc45d88850c96271a27fc5630aca244c28189e284070ca41b2820f0036162c27f87a10686080c89b82512271080e45a837d04061fe440288071396505c4e44807a662594450747a186fa083c491890f2aee16542c185910b160e341c8816b02e2246427c86cf089a248227fc37d06520d9410785950036160c2c8858b071a0e443cf88070f4205ac0b88251227213fc4878919272613e4137874d05c113fe00d83290b1609441a1912d0b06004c117801b0b16024430484ff1bd6256c3f78950a273006c2c1858b002625a44918343045e02443048deaa26f0d0c0b88503225b270422689fa91db236447680bf128e44b417d8986a25b3f444bd80e3131e083c4c384610c960c9a807c91d02ea243a47fc38f072226ec0ba89d691db23640e480210026034497e85830b2218fc05e88ed05f23a7476e8633044e25a2476d00f12c523a63208ebe91cf0724010801301a60dcc2c1859107160e3c32087ba91c749fcab848d99fa223b42c180210b22004c46c88e311ce236c2ae836703d6191447448e791c6160c01085910026072406888e711fe0da439888e9851a47dc75f48e78026072447188f90b2a00942c185910e2218cc89b863f11e2059c35e81552da5236647c8fd111da0dc41b2837311b623a447f81ab225a1d4c89b88f117e61a94106840111b20cfc47351378a9a4cbc47a51338c665132897c1ab170544b637e837311fd44a68268319228142061c5838d0722464c8a784a3231d38ee71d9080a24f1134486500d8b0616441c5838f06e207948064e3b86e20dd471d450f87160e3c1c8966121fa444c886850f13dd38ee2c180210b22004c06a86451c754206010801301a6420253dc9ad121e272453d89caa24b24c4a8c893aa23b1d54867c5f326d1432601085910e961c1c14682e2a10338ec2c1859110e240961b98640a0430e3c1c88f54a01f089c9db500d8c7e2272735c9391cd624d2805c56722a9401e0f284e297e705543528bf29faf15447b94fd18cb20e341c780f708a53f361c583911f9a459c2568f869f9b0e341c88fcd079646342558f949f9b470c2558fba9cd7240400d838b0026236c047807913ca378472584ab1bc5378625384a31bb127961c583911bc239ac2588e4890d30e2c1c883951eee21a44f289e30a6e3dee239916690d30e541c5838f075621a44fb4f7787160e341c8914d2296129c7bf4f75804a0e2c009838f072227344eb853707ca468c8ab84ab08e63e849d289d49ee706f49f44f2f872a3a6275cc5430a6e281274cc38b071a395e8b78e4b07a6453271dc38b071e22726fac38d071e03840718df49c730e341c8816d02de382a71bc0f723b9382e4d9951913d937d64f091dd1339374eb8f91d09b9b530c466813d242936f69c296bf03d9335eadc967699ab0fd41714cc186860252392c7250e9d022604490a7034e025403083052191022604480611912560c17280eb26bd29be1788a6e963b10dc74448bd963a2fb23f9c6870939177eb31835b0e1d02269af806101120c1486488bd011201841e185df0b12374c3f9809f23ca58543a783450ffe0d5418a48bd81121fccb0a91e500c20c1486483651ba6560c1a295750ffd113e1768b2c811333042368cc101da022c030838d0242140c1e285870b1a176c45e844f02e602249264cc9977211345e74cc586ca0a3a660c5031ba532fe7d884ab236d32ce48a8f008fe732cc23687f298130c2c1068549181132f63138359051d32ee03084370786161c0d3941307f132de03081a72835286665b8255143132de75c82631d3132ce03087f301da0d0c8c347f38a02374a30dcf2f0fe5186630c861b0e9d32a656382f314252eb62be94b694cf16c45d6483f907e299a651d64902aa2afa64fc57f2941325e801874e992b1b2c0b796a526e922f6030838d004e0fc445e4c498d0612725e9d6252c5240842cf901e975b00f45d64b31966219a4b294bada6fa0e6a598d1610cca45d2590cc8924192c765d682f314a12c6e36786d706892c5614b8b14962f0884030838d007e5d1a58ac2c70c265604001827a955b2ab47908aad162a3c4257cc41515f12c5655684151de52c36586825d04c63f5a586d04f04aa422a57cc40322b1187e03f96b08157187c0554af3856e500a56fc2c124592af655e8fcd04ba407a55ec26304aa41d2543ca8704c609548404a87a06a09747e74a1984ba3ab248ac0ed01ce0fe245ec0a3089d225e34189d0815754e414480ab05c921560b796a52889210e07582e4900740941d044e98c3e0ae4ab544338d8605bc230864b01c610cca5a84e8900320044018a3f00fa2852401c07b00f22b12400cb9114b601dc56f47ff8dae4faa3fbd0db06323db23f9ca1920451fb628b93f48fb711a4b7247d9966211345a047d7a2323b7c14e909e88f7015c1c487590eae11eca3447d5a19e51a23e1cdf514b51d0601587408a3b189428e83fa8e8b10dc853471d8afe181a363c0ad08760fda081c1030846107488d84250ace44722e9c51d2d65040e2128103083a) (q (ReplayFast.packedGroup 6 0xa2c2aa85950d6e162c1b388d9128e3dbc75f869112da26044ba87510d3a158422681b312e2306497d86c3284622a43fe9455069e0b241669068928f0e2c1c881eb200d15562aa8f72927b158c2b089f692670e3c1c8900e9263160c2c8838b071e1914493cf470f75246e1e983d9229505ae1c6839102de05b40b549138d8a05aa487c941125e24f449f88ed06fe1becb6a4901871a0e444ae9519129923b61c683910d861b1489248e78042004c2ad80d291c703b422948d98dfa1bec4e148b5998a0b0a3d0c0711339154e0f5922e8863158c2b08484875b49e411441d38b6208a20d7c5d12a6905ae4dc951913f9047e2368e1e80e301c408f855300261e840e9801b0b1605ac1a082512b8e0ad445a416b802600943d0815f0b2a074c1b283151fa2160c1c5838d07221adc0b589e91282283c4e4892106f606ac106814b075a26dc18593f902da3dc429a84e3035d0eb67e889e90b2a160c35b8013071a0e44a8c89fb045e3cc41d589dc835f15942ca85830d6e0e3cb8f8fa708624f420b5c5950b061adc00980250f42057c0e9838b072205acb8f81af127224049708151045e249c79f82612dfa24fa0d7d71f0b2a160c35b8365071a0e440d789cb137e243c3a88155041a52b453d9519138106be2ca802506ca0c540d783ad224e248a1d6c1ab041a052c7be830b136626e437e875117e506be0d5837b0b2a00941b283151fa20b142c18013071a0e3c1c89519045e3cc40d7820d02963e9c69483ad13d627f42188c0c875b052c10681ab0dfa1d445f994ad13d906be1c5861b071a3cc414885950b0616441c0858b071e0e444918913035e24642a381550d62438c1d6970b1f723e9c33e85b11c0505ae2ca85830d6e004c01287a102be074c1b28fd107160e341c7839109c605ac491890f089a2434a8c85670a9a246a0b5c5950b061adc00987a1003605ac45ac0932475201e4a1844d126105ae00980250f42057c1c5839109c614d40e983651fa202d416082b5269a1d340b58937127e250c318845903f31a74a23416b871a0e44106814b2bd205ac0fc816f09f227044fe89f90dfa1d4431895c48f43074c00d858b067e0944ae382b5034e48ea2ccce6d07160e34798861b2af60f2c3d089bb135e24d420089de83a7074c07582e50036162c128833f01d6074c17280132a6616620e9c01b0026074c5d48f472476066c04941d39e8e074a3d0c95b13e217cc4f941d381d60b7c2c196b1002647dc2c5923b1d7e01bc966892b1832251c4c3898f06520d043a981d32cde262a2a9c11f00e203ac0128583004216441c58013071e0e441b991f721920da4146934d0aba1e8481085530a661cbc0b3961b1d7e57c4468897c8f430da4010837301d64e0c012858b038e573c10545999e8e48ea2aec59106e6160c320450f8a9e408208fc11f00e1080e1138ffe823f03ac0108371287616641b8811f1ee60dd42ca8583004216441c5839106821adc1b3828d269a403404f84e32e3e143a08fc371023e03ac01085912876080cb05934c84071d343a5833903c64c0a08fc0eb0042162c1b8943b259a07ac91d40719c76047c03882030042004c2ae837101aa11861c78b0e840723642ca8329004a0c4c00d858b04a224fc49382fb0b06004c11784610686250473682030be637ac39786cf834255ea230c9270b06004c11780250b162404969815f00ee37ac92c95f68407250c493893f0b2a160c4a08e6d0d6e17cc0c8c69d222d03960688ebe80e3047c71d80710322080c072442f86760942101c5830b220dc431f8583002647dc010859103d60d9c1468ebf03a725c419f8906832301c41ba80e592020cfc498407180e206440e9834101c9074e1ba8940832301c446c8375124e01dc2ac893f2dfa24e2072c375126101c646c8fd10b2a160c00981d323ee039436d86b703221b6c0c392d3068a1d44108838d072254640388077124e25740ea855b12b501c634e8583002647dc2ca8025071a0e3c6798e611cb6380410a8071044e249c0f483670f4101c61c0897b183210bc2168070832308440c38fd1071a0e3c1c889eb131e26e4071951913fa4b4c4b4816f00ee089c17a819110aa37dc3c6842d268d039607289b90682283a072c1d3030e236429a8fd125a6039403b8959124e251c1b38bf512c6254423087530c96238c89940e58b06004c8fb80210b220394493894703d60d9c31f820312c503962c1801323ee1b3c17a80e48d9f25c41a0898a84070a343198ebc83a70d940e983711265074e0e98341040613fe1b889408407074c1c683912a32080c1b88942840714d437e87510d3a4adc46088ad06e2508c49d41d386e224c208fce3b11b214d47e88595004a004c1c683910392083c47388ed06ca047c0c38203062a057c27f8807136226b42b280e302960dec0d586fd03a61e543ce8769118a05ac0b792b7136a26dc36784f8900f16540c3820f1fa2160c1c683912a320d0496986b7100e01dc4ac895112ba1594071837b0356052c60648078b06004c11781c9030e00940af85950f430c54afb44ff830e16542c1801313720d049698969045e1adcb8d4203823e23640b6820f0a6a052c9b580bf03ad047e476836511b23f4410180e313d626f44898343023e11344f4420391da0d9446c85350406047c48692d3121e06ac49186fd041e) (ReplayFast.packedGroup 6 0x14ae1088c32859b15741c683910b3254644fe8563040a250c16685ed0a2205ac4fa837b071e1a443708a050a2611cc439882910ce50e4491852b141a1d54338888713d619242b3844a8dc315741028fd712851a4629a8f731d7119c61bd8755108116662ae820512863f5c2ae89b9040a250c2f68a050b321d54506459980e226ac2cc864d141916662b08747059b0e3c1c886f90dfe3d2450242058b321bf42ae81c902d608142af82cd0b2a160c35a85ed0ce21b84348879d13e2231411a46e1816a1182338c75107160e3c1c8869b2356471c8b98719081612ac99288c48b3315740e4816b040a157c166816b13ea0724012838b002614ac0b089232ce2277a295c16b13ea140c48789de840b081437e81c90b2a160c0b5855d0d6a00941c58013071e0e444fa82050df214ac0b3971f0ace05547d88fa707fe3e32166c5490a8a27d2102c5ed02d60e341c78391040a1d243a685330a56081c29a859908a6159c338959a840b0e3c1c8820527d214cc3a585990a6a0b342ae85ed02d61184338c0b50ce21d44348879d118a1c6411a869b13e11a462f687510aba05ac0eb971f0e32230445686e102aa239a338c55d06f617b40b589f50a2227ac50685650eaa192c444879714c516660e4855d0042004c0698460840b0e341c8820509f207240b5850b0aba0084009846101b20aec2ca858302d6157435a8347004a0694b8f8315067e16622aec50f0d221574416853f107a236c2378fd11cda008400981c901a614fc22a85ed02d60e2c1c785670f7618ac485891311e2267433889f09227006c009886b121e140c047490b93b6265c47586718eaa19c246dc5ed02d60e2c2368e6d139a279c4f085f1072a2fa241ec55d105a14fc348816b08560f94736838b071a0e3c2b3915722fe469c1e58f7513a520b62ae816b105a14dc485482d8d2211542ae86ff0ac20dec2f6807106ea23b4497883d126e11b446d893f126a1d5417985f10c9a20b2487c5ed02d60e2c1c8839522ce456c73685f122dd24361ca89348d231a442b448e78bda05ac1c6839111cd1a469ad838b071e1a443988f0092033bb44808f0c9083192c420455d80420e2c009838f121a4d6c2ae8f0106e60362486c90d0ace243c500816b13de17b41c5838f1cda275c1ca85f122b210348b7490f940205ac4f785ed071639b44eb83950be245d2486c5830b2219042b3890f05822432487ca0102d627bc2f6838b071e39b44eb83950be24564207916e921b28040b589ef0bda0e2c73689d7072a17c4779490b86ea24e247ec4732829239e36186c51c1523967d884a91f0510b61c6838f07223e7c7d4842d1f25236605f8eec8bdb05ac4f9859500420e2c009838f072228242f688d911ca283c9ad894111ce23f40698467017e3c047868eed294e24062548f1491cf2394507850f140617b4504816b13e60e2c1c6838f1c3e27a422c83e522aa0e544ee48e58bda28240b589f30b2a160c1c5838d071e0e4438886310d6a21c44728e1f13d211648e09163095246d2472c5950b0605ac38886b513e621c4504863108c223642f68021002623f4069846703ce4e1a46cc5690bdb05ac4f985950b06277473688e50d6a283c46c8a031fae25042a38567004a0e2c009838d072217b47e6816103464a3474c83d9079a420246cc16b13ba27cc46c89e90ace238a472c50f140623644f485670a1e280c4ee816b13e6238e1c5838f0a6e0f941ca915691b339b44ee816b13e6006c1c58013072211b429b839510d6023c28185671ef627ea435c5671e5d1a461b98f468aab168cab385cb24f50b361c6838f11c50b2e067923a82d705ac1ba82cb0b0600842c8838b00260e3c32080d90f750b2e1b9816a8593083410888da82d716542c186b70592141c491816b0596263c03889ab06fe13ec4fe85630d220b342ad85670a9a250c502814b0aaa06b493a89ea8d2300941c580130722138c1b8815e8a230e341c886c3122513fe7948f4f06363d62174c31b21410b2e14880210b2201c414582c91356160c00991f70a0e165435b8969068a0ba41138fdb052201c44d58583002647dc491802504e2272c165836702bd0b2e1c8838f00e226ac13889cb02ea28141c6951913fa158c4b4822725f605ac1c584e3059a0b2c0a5836712850b2e1bf838f07223ccc7938f370a220b2c9e842cd841a156c4a142c98a0e1a441bf85950b0616442c582c912420b343a8830d115213ec48c856309fe2214a2a886a89ff193448f42c985921a4446c84ff0ea20b142ca85830d6e00941c58013072223940af88ed09c60c3427d854d115224f448748e586e20b2246cc38b0b2a160c35b8391002600940e4815f09c61a4416292fb11ca004c01281c902be052c2c1822f041a0d1419488d891cb006c2c1838b0b16004c1c6856713ba18240498e4291b31d4434e8f6d295a300c480486b8df624ca348c6910a0e01c4485869d0ea20e341c7899709f626840b79423116621ac3c7968b15fa266408f88e48d2301c44d34555871a0e3c70f88e708c10b362ca85830b22162c1c683910d861b1448c951912190b2628385950b061adc01285910716162c00983910592057c27182cd120e1a44495820d0296255c2a68980859b160c00982c923ee00842c880710516160c009864501b23afa164c583002647dc010859100e2))) (q (ReplayFast.packedGroup 6 0x159c0d9838b02d6072c4788e3905f201e457e820504224ea20d9c0710a0a006c009811f011e059c2b3850103663f5c1644167802600940b281970b3224441cb89d2823f004c00d811f07ce059a08fc11f002600940388021052214140b28501090e160c2c8838d071e159c3208381071621a44f789e1230227b21c5c02105220e3c1c881751ee640841bc43818b06121c01082910b221904009802502ca0e2c1c7891113a6054431a971c832f01c428483e9090e065c23388ea832f0fa422a8167871a0e3c70f8071004a004c280850513aa24444e689d302ca0e040a8842d13ad00860cb802102ce16621f4c463090d0f9e0498598832f0e040cb439782a201c41c583911f521bd44724381890e01c42ca80250b06004c28485050a1e059448889d313be1af443881510c625b4a0cbc197004201c4012838b00260e44284850513aa275c4e981651222054423986711f0a0ffc7d441978a0201c2010c02102cf01c4284844a8043004c0388505004a14240b285670a02006c010816712ee25fc4be890702a2065c23989810a1e3f5c498416786e2059a164c013004a0594038838b0722275448889d313ae05442398f851f661bd42578fb883970e2c0a88197039601e4479847311e9072e6f08de2832f0e2c1c6839113ca3e4c1e68f8482d701c42ca85830b220e2c2c5838d0722245c48c891d08e6279437b86f5123625e20b3c01300e21414012850902ca159c28085950b0616442c5839102ce065c0d9816b122e24640aa853b123a143c35e93dd124505ae038850108aa0b240a5838102d627b471c88f10ac6063403c82050f1a378c0e593d087030e2cb3841b380e214242828197002600940b285010722275448889d302de0b240a5853b031a275c47f87890a1e06cc3cb935113bd059e00980710a0a009428481650ace14041c0838b071a0e4408f816713aa235c48889d3126a27340a885450ce2378c7c38fb31f2a0fa41f38031072e11dc23a8c1482cf047c00980710a0a009428481650a02059c37c891682cf047c00980710a0a009428481650a0216542c1838b072221a428793e90d7a081ca8586f712f20f4c0b346f987160e341c789e113da24e41d5814b1f2a3e3c2038f7e8dc317d4348c07d1bc919c6038838b071e0e447cf8f8109521bd47d3455d8c364b6cabd4487890e258c00d858b04a201c400d858300260d0c049855c8bdb382470683cb1c0d1666038838b071a1bdc721411181c20bac088455d8dee08bc6f54511ad9241e41e9906e890f0d04038442d88e610b2230c2b52005112e00d801301250f9636588fc86ff0d0c038416780e2141401280131986048c0b0856702ce3dda166cdb91d79094e1ec90b2836706cc0d589d71fae24d208fc38d071e047a102c0dd1be9065e012801302c239aa0b5c37f0f41059e1c6839102ce12bc254918c82cf0e341c8919109464652038c16707220e3c1028071138e05d412985ed02d616542c1838b032e456c166935b0d6a2834438869b239646dc20a916c859b0e441c7820500e2271c0ba819704a6280429b89db0ace243a0cbc07107ca279c166825307220e3c10289c702ea280429b801b00260e34281819713b639b4047886a87cb01c41c8838f040a271c0ba8a0104a60f941c5838f13b60e5447184572015059e129807107220e3c10289c702ea28040b5838d02ce279c1f2844b22b627e48be83ab13b5112e49f80250716004c2818161123e121c4ed416780e20e441c78205138e05d4129816b02ce0b36215825300e20e441c78205138e05d45008537071a236c70f4167927e00841c58013071e0e4406988f9017e059c166915b1dde3c0c1ff83998ace3c32166c38d071e0e442b3819682cf0e2cb4f89da80e301c42c1859107320b3431e838b04a60e44468816b004a004c1ba8166873305ac2ca85830d7509a6888826921f10b3612985ed0d420e2c1c790fd22321024875407184a608142f6816b0b2a160c1c5838f07220b3436186c5073205d40388eb90d6a21c4288869b0c6246c4370917887330e341c889c12a3226b2166c07108c2094c10285ed0042004c16689cb06ce0d9406c42cd8c620afe15f95a280e308141668071132a0bb41b9897486df45bc779840f22b10b362c1859107160e3c1b6836f0c82249a129c16b04a627d41028369137d094e0b58205137e094c1b3893884a705ac10289bf0b2a160c38886b507320e441c7817513de14f40e4855f10e2374a102c16b059a094c10283998c6227c2102c2cd04a605ac10289391fae27bc29e88e70bda1d4437e855d2e3e558c38a4317ab664b9c8ae84111ded094e2f6855d040a0b342258807068e00942ca83170a861a6c2c1816b0d6a006c010859107020e2c2c5838d071e0e44038828f04a619c48d591c722e646548a090cb211219f409783970732174430b960288970b342a185ed0d3608142ca858302d6157435a838b0d22112c7b9890d22e5112e37c8691071a0e44a8c82cd0a8617b434d87510dfa08142ca858302d6157435a837b1fae24ec2b18599110a19241c5838d071e159c2258937121a4af237cc6910bda08147eb88ec8dc3160c2c8840907fe18f4a234691859a150c2f6869b0b2a160c0b5855d0d6a16441c5838f0d2246ac8b984090c7a4742348c16b0aba157c338c1eb08c1166634d87512c4d) (q (ReplayFast.packedGroup 6 0x181c2c6459786e60dc447a438b8b2e0522175c0d102920e2c17982eb140e260c1b98365141611344e2438b8652034407288f911d2030405f838b12520dcc550438b86ea0dc41b3838a91f3007c008901506e2034a476d0d5220e0c6c7fb48e98446087474e8ecf06363b7a403c223043a087c47c459380f2164c84f87f702be05940f284a11dbe0a6453384d721d5164e03c831b063e42447ad815f02ca07942508ecf0532299c8fc90d28b1b088c10e88fc81a303941118023003208742c2801f0b2608840088343011a16341b9837501a2057cafb88e90c0f241403b89448b1b00640088343011a08742c2821f0b1a181c6f5895f12a611a447f459785e623b2072c5970e5a16341b9837501ca251492c880691ff05242c2859312be259c47f863f128a22bc0728367129d23fe46e814912be259c92a8371124923f66f793e31c4523e682d8fc9063641a247ad315154123ce7b68f5b06363caa478c605100d0e2e4c6838b12dd23b6177895e86ef0ddc550406980d255e2475c5412d81239e05f883a91cb21c40f648e3911207b2470c0b30c520a2a46dc0f5004d235ea06811c864f1bf4193463980c201c2235c0a72ac9110e30e85bd0bae47e4005800d07860f141fd844308d623543a744cd8b6a1334a7e43b7a9820eda0bad25b02e918063a9863125b917fe1088079265a576a2ecc5d90c0d15ae300856b0bfd0f962ed970083ef07dc1f24013802618e2089c013022505e6009817887e3004c1f842018026080246ac01319a511ae009846a8387004c0e148ab80264bd2444c01327610a060098280910f004ca21488580264e32439c013255921c600993c890d7004c9bb486980264ac2423c01323e1210600991ee8303004c0c040278026009a2cdc0130b3520f641e8293271d20f67f282951d4d20a641491e0905b0b6416195f090530a7c1508f2483df07bc7f74807843a087c6f581a7043a087cb4d8dea8b2f165c2c286f50d6d1fd618e81028fd341647934553807e154a3f1c455108d1a8e3aa86a28f4b1c1478247a1807a542223bcba908ed074e01e81d28d171a2c58f426b827a09aa3cac4d528f507060e0970488c3029c230405180a2347a3a3c0511ab11c660288d6e8e2b014467446ff80a2366237cc0511b2d1ba60288d428ce301446b3464f80a2352a2ccc0511a6916560288d048b2301446cd458b80a236222c1c0511b2914ee0288d9c8a1f01446be448780260b140a492fe87bb193c1ee44778c461f8a23ac29116f9112e132923485570ad4155427d8d0609f2216c37d0f490fa67ea906487cf4cac9344397ac263fda1c8c467018218d491c438f8a822e0a1c6d6ef1bd50e2e4c4844d12e50e063028dea864f06ac5f942ad843a087c6f540e58522087400f8221002203920fbc1f70a250526110821f02920b7ca2880dd0c923224b0c8597043a1614b1d82ad262a2a3c1c0855911de2a8475f8983125223840c7898d017e083c233832687030524b0c821f19120884a2882df0b2e1614b1d82ad151e4c5406e8649043a00448fd83810a9e23bc5508ebf1dd6260c49488e1031e490c4c64381802216148fd81492c32087c64494510b2e58ec1568a8f262a157c3988f010292586410f8c890ace2a3a156c46f0b0a00449ad856911de156c8fd81eb1e0108e67ff831f1ed5062627983c4829306244b5814906e626a20a4c18912d605241b8892c829308e44c881490702264c2268401134a14144cd4189855a08e40c48344847305241c089930b2e088c10e8585043e08843ff899f068226944a486c3047226a435b86fd0ea20c34455888b0e2e0e2c4b582271fda0a5c800438b8682269411c89a90ea205241c089930dfa088c10f87ff133e1b0c0c48909061a22ac44587170c5605bc1b88bff125a02d45f14239847206244848223043e1ffc4cf894902de0e044c98023043a0884008822706ea24b40af814b1e523cac14a957e8313062419f899086471d4c319871683130d0c4d281490702264c111821d043e2524185844d13520dcc4b582270fd23f2c12e8fee82a7084403b818882930524496815313521a744d282ad06e225aa156c949044e0e044c982230032087410f801106820d0c4c8830b1f963fbc12d80931be1054e0a48375125905260a48909071626a40e486930446008c10e82210022052c0af84ff02a60dcc4b58f2b052a577473e41538442088c349821d09fe0c6c1b9896b05263d6a0a4c149071626a41c08993067e26444a4830b02a6089c11cc37312d5054e111821d043e3cb47e58fef0342096c6f84149855a26941c589a90d3e1a641c0899311aa088c10e821f044205140a4831f02a60c748028fcb06e60cfc4b5899104722522156c3430a0a266c1c0899312120ab41068322855b1e543fe87990fea0e044c981ab12120d044c8816d06160ab4197438b8392008c008838b071a24240af83811326088c10e821f068226444a4830b02963cb47a182551eb50e361a1838b8d3a26921c0c36706d20d944b5821d044257745518ebe86ff0d0c35c42c989da15ea102d6ed2abe51120e5c6e90e9d06ce0f3819781524dba0b5c2972a21059e8838f63023f0c7c7fb4071808a0242012ced521be108c87d402188ce116450f401b8b5a0e6a009c37f00e214040cb8021090e009400d80130a0a059408f808f02ce) (ReplayFast.packedGroup 6 0x53c929820b0a0206120baca1905462c3204bc175067e025c91d89c5052205d423a89bb08ea0a444e591eb1912053c03482ab8a060f0204bc29102ea0d0c1628149014e125499484750ebe025c15588412c560d9c1ba85870b1e327c10583112e5203dc5aa475f892a271423a932908c2002c025898d23d632244cb449588c2029c14881750686027c075896d13a60b920bac29112a60d040ba923b138a20fc23a87eb0f261254373829114b2272417a82f70ebe289a4e4c29114b21b9c4e0875fa60208b434e814b0b861d7a4a9c17524762714148834508ea254c4ddd28f134e47ac644814f045a15f447a49a79392259e4dd8dc107b23bea4a9d23b138a11d414889cb23d632240a78501123301a41e047eba856484c2fb85f1138201e4527449586ce12523c9c369092b4824116800d2a4905d6148846102ea1fac9948341013e1e4c4a98495191203dc24647eb82ea0a440758341013e19b624682e48ca7032c4b3417588c205d416d8971068912564e28475132e26320bac9a7052205d405387ea82eb0a444d3814f1912118405380b5138a0b140a480eb05524974172943b01de082c6f5874d00fe194c1b4887312324c7c4c68bcb159a2f3c59987530c6608343368bc902ea124424a940d0309269e16b84610522269c4e9d40d1379269e1b381df2ad6082c2c38fea90c7218c15182a1134d272ea1589cb242525b6162814903be032c4b649cda41a1eea4e5c9c907a63aec1508ea293930a4414f82a30d664a3ca1593ef2425271e904822d001617824e2c2910fee1c9c1b49539002a3b3403f874f085e02aa4e1d0dd2d75270650982f915a926fe16b833c937b4b2c12849a7934e3a824ddcee91de60f4c6df49b986761d3a4dbd6b71fbd26d675182951fc126ce18c831f214926c62588906935f241c25a92e4935b485c149897b204e36d24d5c61b258e241c18c86b09157002c45549a98b1e0a324d3cea307963ab227bc50b09ee082a4d2c68709c50a5e12982970d6526862c3898a933f12fc94f499d895612d478c499b82764b124ccce871d2e12a4747499787ca0f0a4cac9951f1237941e68f96932b26541ec83cb1bb526566ec83d31efd0a161628149050a0d5c420820a93271c8c3a7499196e2052c58348df9eae237a4c7d32b214e14524c6c3b105421aca4c5c58f0db126265418e7d05463cf24c3c03f08d5260630d95f707b255ea4bfc6d90e9d25f605582e092f73fa414a8eac92f3482c0ee895892ef0d5c057953892eb592465180ba92e71c9c3a749718dde1d3a4b7c0af0df525b642089208d671accaf98e4f07963962129ce1512da094c70b496d87960f3470e496b8186030451b4969a41a3c022f0c57d04a110be2f0842e92cf09444448847041522ae00b88aa92cb58b44b28df307b6407a4b2c3d507ae37f24b1c1e1041525767948fed063a3f724adc3d3258525660c2820a89d30da42744957866e24da4a9c04b2b6d254627a83c0929f066c0ec494d80aa1734a69494b83b203523fbc2910c851bee0ce820a874b04d401341ad835a1bec1d241ef8fee07ba4a4c94902a2055450849499442052c51c4947a10e44124a1d00123be44624a0d5ad2bfa441249fc1c704151fde18f87f68c1f425487944838aea183c241850d07f924f692583fc92770c7c7b14397acca0e5a41ed373016a20f47fb8299213124e67cf831f206124de3448312910b221449b8efd053242d249bc29b054a3b0a293c5270e9d24d61b0828c9267235429849318e0a071a442cea320560a747f04195808e06540ec888501a624be0ed9252925b16cca3a492b9da2438420290de9253467caf290fb07fe43a2493cc0f1c4d05ee0bd81429247193417995da924303ac105491f88e212b494485671cd124762d996ae9237089447f826104c639e2442c01903b2011c44280d292331d3c0348f0880cf019c986491782821a3ca8e49138cf209d2488c5a123e9243e2d69312921b177466a9614921700740b244df89be475a484c2271ff9241e48389091f7212bc7c24909894612947c64907abb23efa45fc3430682504c80188be891b0cec19c848d192d24162f986e292070c0cb178c24860718d418148ffa002445c1328e3291f70fe41fb86250a5d0b6616c8cce91ef045447b820a91f35b5c35a48f783b657ea47ac069078523c626b946e91d31ebc3ae94ca91bb162435d48d3855e0d44ace822c900f133c40141b1836210b2367d623035d1a7e017805504ae0212158c2b104551a6600593de8cbb07a4a7846078016093a302c4d32b1d17a612d94e28b2f01040af45938016094224fc01d093d16362f885f5167d12062c785810c810e3e2de8640871b002ca74438b87420e7c005922087033b9418f865c85d704d4aa64275825a12ac24040e5884a43a2068c1ad071d00660728019043a087c00880d111ee0bac47d88dd0c0a09d40468dea85d703441a18019043a087c00888dd011a084e37b8dea81a3034410988f112c909d6111821d043e17cc3678dea84270bac0688213067e087410f8605071a252a109c0d10426006410e821f002202341c0890284270bac1c585970c0e039440380d10292088c0118019043a1614109821f0442004404686050b1a37ac2c9895f11a640047ed8ffd0d321a7c13a85e92a424f92303c0e5003200444b7833f011a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c240e04579ac3200621dec517098615fc1fd801d0b021272146c3510b020abc2bf8c690519090e10b8242872308341de42f985f20e4223dc57908f518ee0b7863a8d7f01c435f49ed8942328a0c7c071031d24ae8399071080a3ad224ac495125643dc2058ed693d73fc487482a51da127a60388f2b1ed60a9474149e7a1d63fc418f8f5c93cb107c88049e3a59627024f0c757101a0e6a147c2c30d1e0a3a4d8c4a7136245b2499c9331dba4d0476b49339266438421191049267107420b90e88d1f0d4416141bf8d1e06fc46645338a66130c49949df922a04820b5c0550b9a05aa4eed65b150e0ffc55e417d861e05f418849db8ea21a7436f49d793ae370c2048dca93af108c2058e5e935f4b944d792f7120d275609d87f293a74afcaeb936c9397046410541ef828a07ba4e4d1ed061d27169088dea86ab0d5418849c180ce093a4ddc3f90f7526de7b1831f220d24f649e859a936b031c0658026935b1d3c1aa9574934f0f3c72d49a5a59609324c8d585132106261f2818893235854a1f83be827b211c013820b027a0cf24c7c1c324c125ee581897b1d4125669298958931b0114ba249898a6214cc25d92c492f72c0cb36496f9ec60c7486a4953916e38924a8c0711da23fc414c9092929b01c482a8fc891bf100c78348bf85360a9476448638b4a218a455c4d50d71218e017886290e3097c4a64607845a48242be86068d6b15f42c486b490c7099496147eb9cce1fac8cb83db1cb11fae1e783d11ced1f5e0f5934289eb01c427a42898c4e0a223c9c6270e9d1d7e2e091f88e533ab414e8fe88dcf01a44a8820a8cdb0f6471844f589ea43a232bc0711c2518fe76d8ed107963b4a30fcdef07ae3fc228acdef1fe60f347f844f580e2578a24ac92b082e0ffc76a4475a1263b4414e90e8889f01c43eb435b80763caa17bc36927210bd6057960085db28b403c8b3285c3294403c8bcc85470d44188858f2ad50a7eb8489a480e301c437b860b00e10a4e0f289c284ef3cc430d83cd2bed027e2dc823080e3027c0d3829100e2027c0a7c03f2cd101c60388291029e29520bad21f0fbd053e0a781a7013d053e0a7809f00e20a448f294132d3609dc74d828b050e161c1ab936502ea0b841b38871054509de04f82912371053e13b8291013e4ef40448071033a053ca01897725e109de038809f01120a449de941315e6053e8cd8e9b013e5a3c0a78277079626d4149829f1d850aae2dd8c9f0c7d0a8e4c4814b089e17e2150c1d901b10a5e27e83c484ef26dc149829f1d81061634392c4829f25ec149829f1d91027e038965d0522053c1ba864306ce027c03895f92b6a55cc3ef81851d35053e038965d013e047407495b52bf255cc038829104ee0da43ef919b030a053a13bc09f023a03a4ada95f92ae601c4148864306f2466c0c289cb1d360d644cb418580e2466c04f8291251e08b42be85bf11ea269a0a7ce9b029e1c9c4cb409f80e25974148822b030a09dc04f80c70196071e0ef81eb108e02442b4409f830a09dc14890dd00e2466c151940d0682027c19f81c713860a5c1b495750ffe11b41e082a12896593a14bc071030a0a441a0809f04ee43748cd82a3281a071c1bc864308da0aac02582a1132e0f040c1829685570a44b0d80d90122029c0c195850a290a8e15181230096221a13bc149055a0bb44af41c7885e093c19c874f03b202441ad89310bbd0616038965d030a53ec02580710522554498f961b0afa15fcaa4919b0a2a303c0c484f5012106160c282910455062603483c4830b01c4b2e8071052206141b48375281a4374187919b05420a8c78481890686270c4c0872303950626148836906ea503486e83451e12067c0e3870507ca06243a7418580e2466c15082a3022e06140ef820b09ea11b4ac24185830a0a441bc418580e2466c15096151bd60a8c148864317a603ec1b3940d21ba3c2417a818505560d0c4e182e1126e1bd446f807302a2186c13b957a855711b4155834485eb0a441b3940d2a92161ca8342e195b62b52154c06704950a8e15080710522259460782930b0e552470d41c7812207640e342a180e20ec44c68293280a094a14bc74906aa0cf214ac8fb11390a1625e946e830b2d841509658812f1ca43a74091822e082a03fd693092d01c603f807105224d7c9a695c7013e195c1a092cc80ff025c038932b0522061423a807f052201c404b872701225bac046418586ea03ac9a695c72476027c1a0940e829f26b414f829512f626d41e98dec812f01c49958291029e11d43fb807f812e0b8416f809f0cae2d541a0807f0a29025e038932b0522429c04b414f80e20a44075934d2b8e0aa491d874d0e96027c32b861f0686573c4c78341260623240ef869911be59d417b8990812f263c9478296812301c414887270682027c4dc82e0811b0b841718063137901fe11692090afa01fc005825105c1022e031825080e3023419f8097052202341a1809f030a2714044808b012211d4038803f0086218a045c291011a0d0c04f809701d6022c14282e5259a161c4b7828c811b025c4e28291029e0d0404f8185011a03ac336408d852220fc046800d007e0104021898905460d9c1ba828d0dce327c34e882885470a8c148814b14b10a8e4e082f505ee289a0c2c0151155053e1488097012a47940758345117e) (ReplayFast.packedGroup 6 0x48600f8095060a494c02e8061022a046c8f294130ad20784090814f003d04861a281210a9a146ca8c850a8da3079436846cb929a419a31dc7232b19046603881188c0b077c10543138afa4c3a06ac0d306e203520e2c315189e55d208cc149128a0bc44c1401f803e5a6ca0991e50625024e9058164803f04649e2801f02320254a0d925300b60174a0980452a665a3c049808928e64a74236945b0afe16042e08dd1038a0a7e2828344838b0fe403887ff24ee210c45a81c52b823cc20e2ca87161a104450c41bf976233245e64119ab8604620c1c9af120e12cc4d84119838a024c08c86f50a160d1435c86d706e61c8c3024119803e159c04a941308da046495d934b0afe0fe444e4119803e159c04a91e5282611b40e2811901260224038818317520d142808959037e15745e28b9117622b345e3837113561b2c59984710c7506fe4b4945713ea0a7c90682b71139060e00f8567012a504c23681c50232024c044806f0682142c36b9519030606fc4e5833d0a4e063cb10882d146a0dc41b9862b2af6250c2ae96e32cea2b345e68ecb179d250e1318942837f060c0df951892d355ec131825d2c89071628281c4926b1f9c17e429f831e25c449a82e2838b007c04a9413038a4aec9a5857f08da26ea0e2c01f28260d1404a809309f611b414f8373038a327c1fc92370f7507162b3846d0c16128404484e3038a186cabd855d0b2e250c74489cc853f007c27d8567012a11b4a0983450c160464049808900e2063c14f896914124a541b487230e9e0cec9c18a01141e2e745cb8ac517362e4cb7896329413190c64f89ba92d3182c27181c512d127364e682c293e30dc40904969aaf61574472cb91184e17cc61241c5866a233493681c5139518160c7874e8b2f01c41318a668127504c04943138b2e07a45514093812647942cb969b0c0a2392049c09323ca4a74a2d85810b8225a418949df8d0a1a3c18849d5ab2a163c36440938126251c00f409381261bd44b491e52576024c377861916c21604189c31311e5149e29389d4837f06fc4e5498d9ed2445c18e90d692d30d04049493f9ebe2e8487a492b8afa161c5b0409381264f14049801f012a11b42b3892b01ca1cb435c492b81ca4aec744893e8127024ca2e809309a203942dd87650c3a2d82049c09328364a74929945b0b02374447940939256010c95d934b012615fc92980252ada0392495c01f1256251e2b380e49257007c04a892b127f18344f8831f150524ae2368e888e174d248874451a5aa0fea090c365127d03960908ed101ca4392090c121083e108476e4121a222108c76c40258e16009200fc121008a0254228801d003e2822228c121012a566c022898d12564f14b4d91e528b640b425e88870afe114447d412193be24ac6068bf3012a49f4090973301ce29ec4b485870afe4d949a58bf5183201c4556908517362e2c3308946983318843128c15a41e5c9a607c94905f625d2606c93317e7025409080e72e662fca601cca915a92a8e472859693fb592c55189fc97ff2c040a58b6a97e73a2449549df92562fcca2d80950afe277a228c45107f52fceae18bf32e6602525fac2c30c5222d25f9c92b241a2fcc93e812101ce245474485870afe24cc5569365269601c43348a0f05862e6a5f9c92b241a48c41fc8e890afe24cc556934b00e219a41618a6508b630c235ecbd30d792fa61b9818f12e52f8e470836529312f4e6279708975324dc1878365031d23960ee88e494c7052c0c949dd8a2e12624bdc2271e5524ae4ee969b012a47945048043008a00a4acd925324fa03eca0995c3175201c47808a6312f62f4c2d28263125608a43d887e705fa0b1c57990b91d8e102c85549ddad3602548f28a0900860114acd92532b862ea40448e1f1e022f4c4ee8b0f961e583a5e9d27d085e4abc9b2897317592ea604a969b23ca28240228494847308e488c4ba1863e3fca317c5a50c5d298e8b08a6323392df6468849b11e52c7e58f8ffc869b0d3491b4b61a04a18f258fcf69063e445a479c1ef11e51146acd93ad08a124d63138934961f118c22b8bd08e3b1c741a44b038be22efa551d64b1ca612c48e74aa1886e524cad44a839d3a3fc42058ff494f732cc0904a6388163c424a3c947218d283e5868abd08462862385c70b27423b72385c409141d0fde51a83f907ee1c2c0e5492b92563adc205907e941f10447684a0da6564ae471b471d8b0e1c72505c0611e1128264438120940f546cb4849f993f2439a500c07117ee567c5c8458d8b1a2e142fb8b3c917b280445e4a0585e62e82501ca0305e20bec53c4a0395660bbc6364a0194020bc417d8a76940331ac1778ab093fb45dc259916e93f71c3c96549f9a0ba09647f849f78afa5cc24fac05f28ae03ac46442d18b1e0b421f3d6150bc60f9a4f9cf691ffa0c6486b49f1a1d648ac87e49ef8b4654c41cd4943928627bc80e840f1d4127be203840b1d55250e7529017084240ca0bcc6eb0c3205e2414c8291285183e038860e8bd301542f444018d4a100231dc20d0c7525b603895f490c70f4c43142a3856a0a8a491c0c712d921a623489228c0314f430044eb88ba13aa346c0712ae115e62bc8868854f01c415342fd80e20bf2183c071060d0c06038830086ab1a341aa4977807a50c23d0c0710f411c2615b89768383)) (q (ReplayFast.packedGroup 6 0x3da41e98f5e98ef3d0418f8fc896434d840bc4a9d9e6a40e42569040943344247b384ad222524ae7319039230619448d948db874e05e23fdc00f1d6105e60c881788bdb077492945d58ff6114a293c00f259d115e231845708ca2a72288c4f109de149a1a9cc990be6326a14bc01929ce0fc20c8c1a7003d05e65908178831355cc48c417d94323b420bcc2c1032205e4878961102fa11b4ada892b11e905e6590817d058257e4ada957324760adc15e837301f606441488d7d11de2eb40bc8deb11ea04a41d882530b5e544c11487b10fce0bf416385110bd905f60be86f702fa16cc30185d506e60d4a0bec2bd0322236c7218c7706e60d941b8834306820a5c1aa8b5f02fa062263bc191056e236c72185792c22006445e837314061a740bc8d3491b70af40c8837311b631dc704836506e20d041888343003205e4b4382769c1331dc46d8373057a06441b2837106860d04188829780322eb40bc82971301236e0c888db21e231dc1b982d1117a4a54094869d1407280c5d78bef05e6294a46dcc77057a064446d857d0b0216ec237843f2c2a0d9441683711302069470449918ffe264246dc373056e0af40c88bad05a211bc31e843f1bc24a541b883650c3220b427986d9067e236a705ca43148a11345294e0991b60d1269acd351a87350c1ea83d71cf115e6995857881e75bfc07980f7078137e67c18fad07b2377a606d6cb221d15e62bc90a70afa59ea262c4c528ed2e0e728831b1c692db6800906904ae38ca0c8c19116430dcc38e4b098296572256ec25b04aa37e214fcb21293106461b882bd05820dcc1b28191247635f46f58bcb179e2ccc5dc81ab0a9208d446288bb0f3a1ff45c19441159a0c2c19f8bb083230dcc477836505820af41b8829f06820cfc7048e0b1bd60ccc27d8179086a051456e8b6d181a064403b80bf010d06465838b09128a0bec0c84c0d961632bc658911d19492db65ba8abb16e22dcc6068b6c95bb287454b8a9b153228dc549820d0ea62b72705ca4717962f3c5998bcd159a59d410787530d3a52b427d8bc69c13382435c81631c0337ac1998434853f3804283829e9c030dcc4778365057a0dc47048e011c160b746f54e0186860dfcb6e891b20a23a147004e0b86e60af41b8816302f210d2704ca4717962f3c5998bb9178a1d4c10783269c0702fc24442dda9365c9416e89c89beb50d45dc4435886a23ca6f6c4b521c1375e17d8dd6965f09741338e108fb32cbc3ec8b3e9bc315e4b0a4a05940a2ed26ebcb5b05de2cf26e9c5670305370e13382631be53706282929a9afb04740748d7c9b734cac3e78e369b6b3fc487382651c493676199949a82f30b445d681790699366eb5d9411026204cc0484d998ace07b22bcd32b214e15e4b6882de9b2f0694a0c4d959b2a4d148804d95acce3b442098ed69b1353b49f24d7d975a093a6b7ce651fee440c1328e2a9acf246c700826720a13566443811c8b1302b4744435f87b23802032c3bf13225c0cac283c10b1201941af4d4b866a0cdc1af874e91b726043ff88da82f305e49fb4d439ca20f6c8bb4063ac2a092cb2a806308a5236e34c83c481e303c446d4d35a37e45941ec8e6895474c146eb4013a596004a224d56d154505f6b92817d08922722694d13108163b9a68fc01b0b5a4c22485c00d121533561089656999f5634977435f84160d7c41649fb93f6093a619cccf18663352662c265198933269468ccf04ca3322188c30f2e4a0c448f68441189d341600b952699e750a45f74cd3a392334a674c5450a862d0266ad01b2045334e8b484a522ed333e8269043203933268e7916f0952470a662ce6f1c9212947284b0196022f1403b8a90996745bc78d840b234d328e2f9925098d33804828825f1fb130ce25784a3208d309e05f810c98330c446279724981b1d44867459b87ca166a5fac40b084646b25f9c62524b524c612692cb0e0e093412582a92596005400b893097934a2c72784251b7d04a6094963722a60f4c8bb499d86ce07424ccc999133a59f477b49af935e2e425d4c20b030a02b447d4ba189b251aa5b0c43f11e918ee31d9258961b439471683cd21dd2366232839511b105d6b6f8174960b1acc4b384250846395a4b5c3bf0782161ca8a47c392d61f0a556c417236a12ac7d74aa38876082a14bc1630d320a5a543d2d524990a76038829c95070f2472d4a7b8846392a50ccedb07b236ea14ecf6b1e9a0a747414a0f83ce4dba3c9c7932ad5282605683fa8d0f1a1c24b49f580160f124e6c5f5189526eeae98b9a9367030c0608a389363101c87d49af948e02f459949ab979618cc5e74969979e4cbc5e445278a4e082a4aec0c3018228b24acc65901ee0b9a4a6ce311bde0a946dd4945960e17cc5844943a41620220a9d37f02a5241e3218e3091ef019c9b144db8b82136a45ac0710c660c8c93f866e913f03acb6f482da3da0c523f1c6352b5d1f863f0878c89ff13fc4d9895c83a307441e24723913e1f8c5829171083a3bc21a9c61906910c1619a83530415074638783e4803f007c090c30500ba025401f88f7003e025408d814f2b860484994801e8243007c04a830524a6046c090856903c214d42828061007e54cca09806f0dea0d045af8adf11e615740d480b50e462b3459981d117891c8e8428b0d082a2af20a7d61f0ad1) (q (ReplayFast.packedGroup 6 0x4932491c5bd02f1248649083db134d24868cc83d11cf1221673491bf07a6462a3ffc12d04850e2e1c584fb273902be19a80af04151d9635096e48db32d442a28c3a88c31d2c230934c86031984180465baaf619841c046558ace5982278c4f11335111e75d8f5c84870e1402b969483130b1c02c865482b70e1416380590485046696a891480db570c0d3806d02b604640cf81df0a06062208cc1a50a0e046437a86b906ea01b208cc06d02b6033c11581190a0e4e1472181eb124628041a196610cb5056e0928119833e046475a806c823301b436c815b02ae141c08c84470b0a356208cc6d9023a03b408c46d980da56d46cc437786a2272208cc37700da055c0ad8d59023207a41b0437780da055c0ad806d019e0ddc6ac44e795ba139a35dc73d0dbd196e60f865b1789186eafb957b04ca097cb218c6887cb0f941e243c78ffe50fc1e3458993ae3912298cdc31b690dfe725914d1de245bc3a0917086df32cc942836e86c3047407285890ec909f622980b1180a1d3a036c34300d9060e377845312e202c44bf406d84fa01b4283837306fd01b613e8507164209f40c182bb030601b40cf81a50a0e4e140489573124209f419f83651832186a0c1c507034e140c0c1946f023a0cfc3dd86d91229060e0d385032bce047407483c1024a159c073819f00da2484305827d058632f490689e30e6614c46f58969067e0d941889728827b16345998b730be62dc2036c1a704fa01b415d95b480db081c0c191ed04fa04f411181a7247621ac0cf850301e601b4199835d86ca0c3a09ec183034e09f4ada93c7019203342368207033e069c281873700ca0ccc19b813c8307060c0d3846d278d060e30581a5034e09f42838503030649740798567067e0dcc1b2835d086a5ca43ec93dd179d0d7630586ba8307182c1ae85030a0e4e140d281a7278e159c1b081830d770a84abd4361840e26a21aec2071d310d4e6f98661228509f60d3827c85435b1cb1a835284fb0d0c1ae819f04fa0124150427d8c1609f49e3925d067e0aa41b0819f06ba37ac281856903122e44b0f8e4286c309f409180ed278e49740cf81a506ba141c03882a10096182cb08833f055237ac2818569178a1aec5be427d86ba08ac305835d022e067c0d28507067e0764048827d08da159c472940d16be0d846f5842f1cca23221b0cb95165615148a1427d86ba067c048833f0c16045c0d2850700e2140c2368567270a50341e08cd304fa37ac21788c92b760d8213ecbc51666151413e465b80e2326c64c85f3121109f6b30827d2d850d762848503024a159c30581a5023a03b407595f92b6a141c1ae928f26ae4824116800f0cb62ea444e435d823a03b407483c101d6039cada850718462214a01835d0c8612044fb8e892c9a093c24b8deb03063a141298bc4910b141c08e80e901d603b46118c4f1bd62214470889c910b3afc4728884989f047407595b5067e0aa2442cb91172a2cac442969e98470f049b0947b073e15f42bf824f2dbe37ac75f8e8486c31d3c1b087928c37186c804841507030e048a3905306323f124d4c13b135104f6036813c9843379c1328f3c982302c41fc4c058a520fea4d4c99b189e0612457cc1f18b231f464c88af193923762be88dc92ff14a422849378e0a5a4a35dd29117a61aec390857d0cb625fa1aec5071ca502be057835d135220b20fbcc11183e301461081f718451cde8f68936827b1cdc09e4ebda22a39dc12d908a9d773da41ec8dd4939b3c248784937ac1a313c49b46d98b0e163c36c92d491cb56fc47296f11399094e1d882530532259a5facbf50822456270dc1790585311670d888e85cf15ec173895918893ae64428ef31e42107c78d4885910a45d421091cc910b1094211916e8e531714a2d42cd8e520b341e988849d6b045c3024e7b9c7e37fc18d8e7a9d475a0473c4ea1ab6a48ec154428f8d1e53741474e85ab7e57047424e9ba37e40f418f8fac9d33069c08e48bf979618c45e74729a19a1ca445f90cc9d0f39e46f2831f1bf93a168cc8f97063e40a24b4cbc3179625a45994e7d984614f46144df3a0963ef418c913e9343446486c831d1ed506e60dc91db134211425d1cbbd17460bcc522410983fe04226e5c41321d1254e20a8dca916f254c45b8df304aa381a737d0af01363bd26e1cdc32d3139b620f84091f4139167278e45082236fa735d69d1ff9394e2dd8e529c2737547098e329ccf417c9354e65ab76325a730cea71e2a397e18f8e8c893f127c1fd4e5b8476235272cc8fb0a59166e30c859a9caf07740af4e5389021aea724c07116860bbc5954c13980e30f461f844d182506860d0801e9c7758fc61d4e399b76097c7594b898a9257221f7c7b707dd235602381648bcb1d3c2f288d48e3f098c1338dce8d5b1d543a98b8880271ab438f801293d701c44f5416b84b605aa58ac25d16290a5e8bd829697431bc45d04e1d8c4638721d2c223074938d61079366876f0e141db453391aa14ca0b5c66102d506b62a081ac91f316d447c45ff88d217fa669c1a721e115561c28554999347a4a204cc5986633246628cd29c3f02fc52f4c7798ee41a270ec2db2dbd05dea9691e702ee502a70dc71b1019385e6e2823d1cc538566ea8e13863e37ba708d1291f7d3836282839e9c13535c0bc4063a3d638dc0314d7d9baa) (ReplayFast.packedGroup 6 0x51fa1fac8890fae404c86d826100e22e44b0a83f50bba0ad41714889911244ac035842f2c2a0fd42ee82e32b120ad464b4889879a2222453ce411123017c4254195832a007a444d31b224520ae2d2826524520f4c47448278b4a09941e980571c951fa61e88e048faf1f5c15e82bb0f9e451a3ebd28f22461fa4773804925b2451c20f840922821f5c89847e9816a4a3c8918423084234a48a391410b7e22420e6c1cd02c91f8603890da8f9f040c77347c58a2e1f3a3c8c5b92d5d1c264a7923089ff51cc891435fa9f63b9a18bcb610c090ac6627812906be13fcb0a857905620acc9ab42b1856204a427f8d350e8a0c5a27fcb2f21190d7e48d853106be4142055c0672e19023604683690e1102361b4818f00e201b4562808d12fa02ac5c5837526ae1cb4393802302ca052c74284ff058e1fa2046c18f17d21c9c19d89bb011a2692384c18f14aa25f4393897313760cec046c70901191ce688a8e31188a43ca0dbc4d92b1d05de34281772831055e0ab81b68dc3015412b8e4a8477006400780170476238a36ec39f074215f44fa46c18b6e17622ffd71d1cda3e1c2068f8089e313c410544e784fa11ba1f0c13101210f7601a802f1b750d8637a9400867b352cb0642958b0215f4682951c84db010cb6640db89ce036a0b2cb5106c22d340c58ab702ca2d243a1873904da0a542848b530be24cf4350882711621b720b2c18b156e0cf40b285f1169105963aa818b156e0d845a6816504da0a54339889b104a4cf45a443618316141c55b429583162adc0368a2f052a2d2219ec50916a509b60c58ab700da0d82102c187003d07ce0b78afc83170cf410292a516924e7c5a48b51040a062c5a181f308c609b20f9cb5103e60d0459595e1168a064c3f088a684db0f845178b49067a2d3c1028b4d03162d0c13683dd169611b428f83a9192a0d045a243e1867a2d3c0c58b4302de08440708e4916a22d2403c8afd08d24ea2102cb4907c2062c5a18205145e2d44070864d05e617fa102cb2b040a0f862828b52840b2d442fa833d169e09b43aa87e5040a2d2c1d4846d0a3d062e1368b5103162d4c1f08a2f01d60b941718233091a2d148518b4887c32d440c58b53067a2d3c88e8b2a83172d4419e8b4f02de061c1368b2b0d8228bc10880770a0a2d2423485f5169a0e541f0882b0f2257840c546c192e203ac1a082e5003e0dbe2308ea0867b0cf42808b52867b2d2427d8b510be21b6c0c381631656182c00f807d2bc23792136c26d16a10a5603d8b2a84db1b041b78b53067a09b451786c1031e0dbc5a986491692576c450878300f208442ff922301c20a52136c6e10d82063c1b78b530c922d24aed889b0be201b455b87c50f162cac03e826d063e064a370c6c1031e0dbc5a986491692576c44d88ad120a2caa360cb4908c62d421b7c5090dee2adc2828b51169257840b18b2b003e1b821b0c467145d0cf655b8b51031e19242818b49169e576c44d88ad0d450a565a18659169505960368a5880470594011815d00da007c2b489a70556480c611811d247656d41b080e7140205e414a42bf80da007c091416580da4622032c06d003e0492011c06d231215a40368c23034256d42b492030046182c0d0806d02ba11b491d82bf068a13ec03282ab023a43c407388fb02c90afe15583451b2e142c4c8951885571304a2f416582ca05e43dd416580e2182c19e40238ad2480c236815d00da1414a4f81651216008c0b1945f1112482c1b888fb022e0dd40e2c643113905760ae81c500da010402395b52bf255cc0b194f1009e011c00684c10529084e39682aa838b0afc027817902ba01b41a2864300da058c250800d0082011c91d94032b6a57e4ab9804d009e003c00580fb06d21cb43939225038a333c4f183c71d12084c19ec8e506dd084e6f58212857f05745d4425382f2190a109c25312a105761ba83710c860134023804f0082084c0ae82bf0c1637aa15fd5b5023a48ec4e08587122a1624012826119ad0576109804700820134027837102ba0474007800b03d20afc217811911390afe1ba87e300da0d14ada95f92ae648ec1b387df038a3afc19e8b9d173e1b0415f4213808e0104026804f06e205741ba95b52bf255cc91d800d06820d9c60c8ea103d21f7c75f8213171a2e7c5c7889d0a861a9418583f722810576023815d00820134027923b06ea01b48c4836706e21f7c3218ebf17f62e5461d82f101c9008e008802302c93af690c84d9252d06262e881889d7701b400f4eb5a8ba011474cd02d22810c9618583252a8651021cec5d707393a163a783372e49399e18992ee9ccb00d41144e4b805e48ca722ca99017a2dca47cc6f111f137ce56e8b749b6b435c71182651fdd366655d85491615356619d824c997b3a746dd82651db532ce40088e51c5d26ee033842e8fbf57e408e80eb0fbd1f8e3f189ba9937587487448d781d2235a4dccc890cb226e263ed2a71d7931a62fa8cd8932358544c84c4fa1d638cc1ec911685270b041494c2383ca366a602c4d702c52ea603696868cdb19b4874495180e225448af8e6711f92d1e0b6820d0eaa2d1a5bec64d2dc90a2e313828a96df0dc40b14b0d9dbe108c8754add8a9214f45b749d7987617c461e47bda7320b1c49a87bc935301c458649a781da11b4091486d90da47e24bfc6250a46)))) (q (q (ReplayFast.packedGroup 6 0x299c0298057094242c40598f51241626d44a140b3895602ca180c39321720c0485f8415218205e45034301a1723aec84b8e1904ca00f407d80710cd20c1ca9d429f8842108c85e90c113ee190c1e284f30e4906ce75d8e1903660b2414f802f00aa03ec12b80830ede1ebc3d0909685930b2485f85b50de6180c2eb90b1079a0a7a0d9c1b52186386418083d9036642a2180ce1900aa03ec083c10708950b261ec829f8f2a42a212ac6f30c1506d6ae190be8367480c18f8f50820f01c484b4103aa46532c9b894690866528a059c2c92175000e3eb9013020641b400191350166451412c85cd020e390401783db0365041e08380b3228a000c89a81b507aa0f3c8918639225506d608387d7202606d401c80351efa065477341b5820641b405991450b9a1f5c8098259000606cc89a41079d7602cc8a28003226a39041ed81068367436c0abc0710c5e533a083c7d7202603ec081906d0166451472080550fc2112a059c1b3020e03ec05991ff224502ce3eb9013020641b4001913502ae390420b8ee707ae16c402a8257016649ac45c84a108260a44a869140836702cc0019135008e013c77384172245041e05981b3020e448a0d9d1fd0165055e27f80b31d76041e001913508260ffc20b9141226206cc77340b381661284083913102ae4c9c89141579efa000c89a86b10962450420a84170a2e451ca458ee6820f000c89a810707fe448a083d73d0167436c0598003226a040c83687d72026041c89185b10bd202247204107816651cc08391310b6e000c89a931f080a3b9a083c10320da39040019135020e16dc3eb901304aa4c7c77381250032110c8a38665060e5362059c7d720263df401c8003226a040c836912b0ba2016486d807104aa06d489181570b56451ca398e41020e0f44041876d0eb21ee4a959399226202cc85241578fae404c00191352256436c038810320da09540da912300b2055ca398e40836b0f24533415780e2041c3f44003a1b6040c83687d7202601c412a829f228e16ac00187ad0f4241f489192031ef9000e0ab913106be1f5c809829f228e16ac081906d04aa01c43e387b9109e06d489583eb290210dc89190a5007a184cacb827b1dce000c00392630c5a14344b5857309ca1214276913a82af0d7c0a487d720260a7c8a3810320da095403883f11dce1024891931b009645141fa87ad0f621f1c3dc87e7110206d4ac0953d0602429489580531c8203ec053955710da2c5c0ab808e87eb0a7c8a38409224610348a087d7202616ac081906d04aa01c483e94851ef90fc614f8411228d0d7e14f91470f9e040c83682c7214a0b141af9131056a23821afc29f228e1024891804b081a3a6214fc10320da0a7c1af82c5058e5014852435f820641b41f887d720260d7c89187a10f5a1ee412a81b5123a44aa1f8c7d72026040c836835f22461e843d687b9053e09548a283f11c82046c01f846b214a022416381b522550fc62e687a10f5e1d743d687b90b62095403883d92a7a569c45c435fa9f60a7e14f835f22450a7e3eb90131dce00d4081906d04aa01c42de968f29aa47e472093612282003402a84bd081e44c4555870d053e15c4852435f9dce34a421091410fae404c081906d0f421eb43dc861d04aa1cc405990a5058e06d489595170c7902ce90680b319122bca0c0c04103462ca2081d0db0d92040c773810103223902081d0db07ea45140818661228e1b2407d810529f605e2082d6a901ad040e36480fb0fae404c86d83f5228a040c8a3818122460d7c89a810507aa3b9c2cb841307fe450489881b30c3a51fc358435f83220fd48a287d72026169486d82630302448c03881d30f5e1d74975912b0206451c36480fb1c82040477387452262101cade914085730ae42bc41818206451c36490db2d1e3904080835e82071b2407d87d72026436c1fa914504c601c442081812256040c89a81050ef23b9c01c84031efa44c40f28d4e820721043eb901307ea451486d8071030244ac4158e41008a017c10f810328b64f14773857f091e44c42068eb4830321040c088892261060603586c901f6436c10f83eb226a04140838ee71c82012c05483f1052e023c436815783024f14245815690831f5c80990db07ea451413185a500e2448c0e987af0eba10249759131225610543a291348d931f5c80990db07ea451413185a500e21b2472088a7228e1984420912303a61ebc3ae92eb011244aa420c6c92aa63902247c11b01520fc4926937b052e123c4208156914f1b24720805f043e5a3c89188a72282108420384131dce44c489a803f295218744c7811b08761bec9bd48a78d923904b47912300be229c77388e90152029405191310df60ffc471937a91d31b24720803f15bd238e08d9134914f1b24720968f2246105c2b39134911310442068ee72c3e4502364c7d720260fd48a290db00e20d2c89592290f621f9c1319615058a0bf21fac3f50d82448a183c7b10fce0c1a1fad0db07ea3b9c0c88e4102021f5c809826100e2074c3da87731a52105c89a86c9225601ac1ce46c980ae0f34b9743f5914e436c03887d72026098444483f52256015c364914729f60b0491291232282299c25885451efa07940b246c98fae404c13080710b56381407d931b2246299c204841f094244c48a081eb0366539c35886c90b1e) (q (ReplayFast.packedGroup 6 0x7c044858120ee066c8a88dd10b9a0974105815b0312494c09392b3015a009a3ffc219006645d47278267020203143bb87b9066241dc48b926722d61acc3ff9150917302ec03b8300914f090c8a8488980da2b52442c38300ae0f344f047f389da1fca436c25f1221211621b925a9083015c2e8825b273120264d380d28fe712ec4ee801d10891f3e6798bce8e6b17cc54b46899bf243146fc83db0d111beea4a8f688d7700c41ec863510e1136e1878b5f183204e4ab943e18e6a1aea12cc25907c2516c6ea43e184b20f847b4929d0bb2497a12cc5c50b6e3cac12c8f6887c3096494e8f2a808b496c022811b0876353c8ed86fb24a6023a12cc26504b23754aa98f40875b005c007955482c3058494e8eac868f0ef426191fb001a003c4ea4161868e1e540b041e787c2102420881331de61fcc2f481e7068f480c74941e789b6058618f8f2282671fcc2f483e10806102440491610266003c01480471f1216ac18f831922ee447c34294c31dc637441a88335215a024414d81e682670f842048403101245843f985e90b5605848bb884102663e2401c8319223e209c34290ad03ce045c41683052c19079e34281eb044a539ca61951d068e1f3c1d6413383ce04cc26f484180e2439a0b0c3e1081220242f48161063e3e220b0c3e10812100c404916102c21fca413c0a703d60ad406c4809ac3e1fce2f483e108221024206916f1e364e1490184d51f760c7c8e74195823606523c0d17b04a117a61f08409081a17a48b7929d209117a61f084090bd2407c1f0840908224ca477945e987c21044204961f0f0253521f0c3e11e0e10948d3862b17ea52141f08f07084a469c3158bf51f464a7481a84cf28f61fca1f0c5e9233a20248ac841f0ace469a0ccc04702c3079c0cc8161026704cc1f094e68333079c0238198901320249018fa29013202494e90349013512c3f9c31f235d17a622a8af90bd24e1457c8419099e469a2f4c5e9083a237a2f4c5e91e2115c6202931887130e242b84013843e004a3a6c74d12ad1fa608d89868fc30e4c4944653843e194a3ebc42315591f3e55e89f88ef32b140368a3e8edf1c149ea474186e60d940df47258a924f5a370c95d02ca02fc51f46d59b9232f41308eac8d9b248444242f780da007c17b923b09d313a464542f785ee322a31ec9230c790bde1b982f68d931e540bc46c7899e15a2358c06d003e37ac91d95b513810e9643283a48d1337941ea8dd88cd30c7c8bb46518e4a15a231cca03117a11345d145fb952e316c1778bca8bc70a549a5408da8fe145c2c786c70276127202ec52b1f6202347e2805d082a3e32295c05d1f1a02347e2841f0ace3efa046c05d02f214ac7b6808d0c8514ae2958f3f1eda098413185fa8a5701740bc93568773178c3214201a496080202ec05d02af16dc1cf85050c1501760ab8de9008a0ee474b852b02364e1400c846f0a0e149c9bd948901e20174302452b9f620ee474b94fb1f8a587c20c8fbe8773055c6f4968f1f8a0ee42128fbe8773055cb508de882af3db41dc8e971f8653ec7e2866104ce01c494e8f3f10563e6c5e594fb1f8a0f6c0ab8fb10e8a3e9cb0f852a87733f0c31c8fc50b7a0ee43288fa687733f0c08080b500e219a41f58f9b06960ee2334c06f1f6204941ed8669152d18e63a08f9b083a104431c8fb08ca3103ca6a8fbe8c730fac7d345fb9bd217ec7e1462f867e515a316c05f2aa917ee30583ff9d7633020abc15707734a7479f41579e96055c31783b907fe3a5c1228f8d00960faca7d8fa71f8a40b4295c40d1f7d0ffe7a5862f0772055c2958fc507fe108c7c643ff87d610447d343b984be173402a802f2a761eb43ac806f1f360ffc1e9865110560ee466a834a8a5700bc7a5825f0c5e54ec3d687b900aa17342958f6d27320adc7ac452b9e9618bc2d282451f1a5c4c006802f04be54ec3d687b90b9a015431682c5280618e2122c25f0b9a0154017953b0f5a1ee412287af0eba1ed43b985a507b251e404185fb0dc21d542954157805e3ec41ed8f4b04be17340ab8f6c8ccb10dca5446399eb24e647b6462f80e23db2301c61d0a2e5654847801d0fe517a6208919c80b74deca44805b00ba258a2f1c3750f8515ee18f8ede85cf15ec4ac96e105cd15c610d94b289ff107c4d8448f83ca122e15d80d6890b2814521446b83ce134ca7391d68887079c02391f282c3134c0b044338346149c9bd892f1011101607582be87ff37a44138f9a87eb434c7ae831d21d50fc67c884ad23150f268b59179095a3e2a1c7c1331cad0d7e21781b5281a48ea19ec68906790c1e30e838e8603052cb6c42e982de4d62164c20d18350a7e2a1823483eb1b3436a8344836b1d249658d5883670da4506419980da041e0cc974c816712d4487406b80d63f8c94e932921523b1408393570165041e15d82bd1d8a02ce21190c080d706cc82b80b321523aec70c81070d8242fc1e990b10592178c03590c32a4e0ba2083c1b320ae06d405990a90366415c07d80570d82041c85f41b5921a42c2059c301016642c40da83cd03e906d60da81f59d7638620dac0b3216216c407d8057212e01c41308e04816706cc82b80b31d8a108c86081f500d60e4c0bc829e81673aec70c80b307b206d2059cebb1c320c0484b826100e2045c2d881b320ae087c03680fb1c0a) (ReplayFast.packedGroup 6 0x1c439694c31ffe0c6486c418b91c6062c4878c3a831703ac488837511ee01c40c78893031630f49a68843168e123460349118d720174af6890f80e223de30582a11ed123a64c28cca91c70dcc35c805d2dba238c036801f056a48ea471c0eb00da15e400f811d270a182c4ca48e180fa298a46fd37100ae551a467c60b0d7522ae1a88e84913f286444f8f65094a0172453c7dd2005227e50c84a70966443241ec83d299a2502275cb9717362e4c2758b9c89c312c42704489841e1222449c9d7183d21c6038887090c7218c612487197ee296c1798c2489f32ccc5e68a4717962f1c5669675041e595a1e1c87109f2082cabe83c290e308249dc4863817a2dc2430c21127111ffe2b391108fa3251c49947cb8e12513a3d5c20d2d091ea61388f4c8f3f03b415f477781ba27223b8c247056a571a209c7711c563264209812508ce2a42209c4130ee31dc436987711c624d8471285671c5a1084a688dba8ee30dd49d98b6b0ee236ec05f8425081e2a4471884c91c511dc69c28e25080e107c7148e3109921f2a3b6c37301ad104e71593851c4a104c20a8e2d2e6a38c239ad5ab086e1b2c5f984f30e9d1b2e21b896a82b305646f245d5a93217522fdc5fb05f629ba35dc19104bb37ac2ee85fd04ba48442118c7c84bb17746f5825d04ce096c94e907484bb17746f586bb04ba4a7470346bb9bd64a7472645fd8bfa17746f586bb04ba4ca46db46bb9bd64ca46e445fd8bba37ac99492a88bbb37ac2fe85dd26523b6a2eec5fd0bba37ac94e92a32422108c88a45fd8bba37ac12f85fd26523aca2fec5dd1bd64a74951825f0846484483345e38d06267a2eec9c51c6238bc6f585e30092177471c45e39bd648242f182bb1b75178e6f5822f0b7e38c42eed29d084638922e6c1a50555169614a822e89bf04d426f45778a0203ca270c4af00b9132630e89a7122a52a408e410980f21e3c3c1810915f9121e107933503ad100e59e80bd17350fe6472813d017a26bc39a8e4487c34d7cb08439787c21c5a169c9b31c3e0592153caa70c622a92145cf3d1e56198479d42578266413a110c04b2e99050e3cf8860812f025c1bc4115a206172c87640d9852203ac07382571c3a227c1458c1504ae01c408a8117016a03647fb8fff1ffa197c07380eb01d20a441cb826f00e203b415387d117560b4c5e840d98522095c44f857f0b0e03ac0738287044201c408a81170412081c06c892723b2012c44384d7097a0d440a140d980e20e2407581150522095c470811701b238c471584031c510e262d585a5222903661488257113e161c038811707120fe406c80550ae2419a06cc11700e2095c1c483f9220a00bc07380eb022a03a4148839701f6020c06c876c87f303ac14880e7050e01c408b806d01f6121c1a883f921aa418c35d831911da43847b181e509c2058a243c02f01f6197c43880eb0522238403883f9080641821fcc89f0b0e15c21c4c0e701d60a4412b828700e2045c88a910306a20e221cbc8cf1bd50e2686b806d082a27cc18d90e703ca058c270911681b31d641488257113e161c07588e100e203b408b89290096036487d87a916aa43ca06cc29101d6238403880e70832100c06c81eb21f1095e038811501da03ac08b80fb072e195c12b896d07b60e242b896150b0e183c02b83f9005e099443180830cbe1db43ac87a924b643ea1fcc389022e15c42c3839700e203b40738fff08060fe47fa4389822a195c08b839704ae25b41ed807100da03ec6f583e7042e17341c48fff1fb6105432f859f2a3e184c27a896112be21c4446804b0f56221c0168f2b05d604dc7f7867d1ff10e2602a85cd00da03ec01785a501061db43ba87b911264f942fe83290db60d1212bc1150cae045c1cb807101da03ac073820701f623dc1f3805513a6183c1e88389090e00bc12b80830eda1d64a959097053643ea243cfff08063fd21f3c0710d950e265f983f9146a3052198c0bb02aa2ad2146c683259109ee27694c6848701c482091c11cd246fc8c586611055086e26496f483370694602415b8dea22aa095c4d106c1009e01382af260208b47c5819b2cf1009e01381911c9d009e9948ef5005601bc85782191cde009c0e495c322ea086c83b90e904ce04040ad930b2c2a0ccc35991512242090c095812f1f1645ac02691f282b7570c8ba821b20ee43a413393291dea0404015806f1cde009c162827b051a056c2ee86b282b743a4080802b02b6020a146c9350ee109ee8ba90e904ce01bc8578219269a0b8c1468f8b009a121c093890d04f50a360aa814b1496141c509421ba6523bd4ae190e922ea097c2e68055215e04043de419b851a0c7489040338d3a29a2013d5c322ea4ca477a80271f164c04026927305220abc0d090e92cf242bc7378e4f020200ac06287770f72213c1989077052a44840d29189055645c48b584a50712518402b84e507ce4542013c191004e448401982af045a0c74b3c40339c9e009c890812b04364ca477a80332b8645d48578e6f21d201c41338101018a1ddc3dc833120ee066c162961504f71acc453419ba2ea43a485787b9066241dc3e38071006609ec2bb87c902b7015c4869150804f4ca477a95c3004e46e4116828d215e39bc87480710ffd009e9948ef50066570c8ba821d05220abc87490af1cde1ffc021934b0bc6))) (q (ReplayFast.packedGroup 6 0x8fc67a83cd05bd08fea3982cc80a708fc67a805328e635e41e184231a1d014e11f8cf5008a34fc0298759111a0ed46a385d11b5e358c2cf86bb292d0ed60228d3f047e33d4021862c80a7010c2b28563076a014caaa43c3847e33d40228d3f0a7615942b1811b091e01741e1880d0eb20ed4029880a878700ec2d4853b0736102420f84a10956364c6d5808d1b4908fe0ec83c31a1e15942b18057076a1d644468d79263636bc2e5823f1ac50f0e0228d3f08460b7e94e8d78859715942b18057079a0ed2022c53b008a35e420f85671b5509de038826104510116022802f0b560b2c687931b1b5e099416f87ad04ee08a216fc53b263636bc2b285610ac61d6440b884f26e2361c1f58d93270a18441c384a1081a001c6d5847f09863692165c2cb1b5e4c9c8fe84a100ba0b7c3d6884f2e720c8625e8da485bf0114b558d6285970a94022853b0aca48a43d6875926e210446c383eb1b25011667a80451a1e0b2c166c4231af10b2e0228d0f084a5a846d54045859635e40228d93059a10346d542cd8596587c6bc40458a76046c01f80452c2d0b2e29d84091b2602a420f85531b5509de0388d62847701c401e85650ac6098402b83cd0452207c1da41d9883e36ac0e2c5670a75011629d931b1b5e0fac6c38291057634fc6b18661105633d498f857f008906ee9a6824c833b17a48354173a4764c2a034c06d06ea141c28181a500d205cc22a856706420e341e1819d270a4f1494e879507420e7c99393611b7a124c006857f040e06ec1fd8e3708a60b2c32481c5031e227c45782cd05bd07161e180690a0e05cc2b3819d1b7a081c0dd81a5270a124c19083a1001a0e7c2bf83fb059606e69b0929d058506761b88173078601b4283850306420e342b3845500d2069428483750476190c35c8dd303720cfc0ce8367061e304c0e28e37115e09dc4ff92650b721aca0e2d24d0b0e11020cec19d03b256c20dcc1a502e6140c19083750a12159c0f681b903891106926898b150d0f0e0b9806d08dd0e36aef8687088211ba190c1730ace0694281850700da06f4b738321033e3a040ec838d030a0dc411d438d8a5a10ec72c43218e9656ac9aa42778d7209dc45742d186e2252a0b9c1a71022502403485030a0e05cc0fbce4304a60746a7983a082e705cc03885030a0e0dd41b88e7d06ce0cfc0fb41738a12141c1ba81730f2a52c4a778929249a24ca0b9c5030a0e0dd40b98499092e003c00e858f05a20e841fd892882e701a40d285090a0e0dd40b981d104a7390c4018e5483a35b7488691191006234436941738a0e0dd49b0825280d3140c0e8817306ea1544034899c83c3017434496dc83a305cc28185510a1207440dcc33f037107460b9850306ea15440dd81d1001640b40f082530f7505ce281856902e6081c21f891882e7140c2b486cb0a0e0dd4190820b0dce01a40b9843d030a14b44ce43218ad2140c1ba81bb037a074436583750a0e002c1d08253113a01b41b8838c85bf30e461f928118750b2e71b85d4835b083c0d6422f819208bc51c8b3705f62dea117c0c906ca0d0c05d814b02c6007c36d8341045e0b2c5258a8b1502098412d830b0642581c79c42cb80f22c02117c14b19ba08bc1248a4a845f379435d8263045e373a124c14b177630d45d9422fa3d6379494e8dd9132a08bc33081791bcd08be8f58ddb0b9627bc0148037045e36cc2be8780848f0b2c0388bfb0192091c1b88b590492058c575814b06ca31545388ba7003e01dc66e80fd068205b462842cb84922bac0648a71048e316403c84650a0231840f9878d0c8e309c0868b5901820dc45fd42498686091e6318c59019229c45d3807b05f6182c63285f1032238ba0f7c5e70d7503be1858f5a8193008c0648ba7048e1aec03680ef03de0d141998c6518c617ccabd89f30d7201c41b98bfa848f03bc30541ef81de182c064806d01de31945d3801f253a1aecb0a860706e61ae4633869d02523162077c06d003e03245d38c6301de0dc45fd8071044e0d041ba836718a2136c6338c55061618cc9f340ef81922e9c07780b506823a840c5c6f70d7503be064806d01762d640a58163174e0d0462880ef1d423a0c6d9825b1cfd03be064806d01762d640a58163174e4ca40778bfb00e225ea077c0c900da02ec0a5820d06e60d94633872518a9032603680bb01d6024c0648341080a007c08e932901de0d941b9837105820ad44e482e32b56062c4ba83011466052c5bf8b650c620c2c86c8e3f04c240420c5d3850ace17fa077c0ef01d601b400f811d08c20d040a4d5eb2c3604ee03389bc81df03ac036801f023a4ca423083410126002c06680cb137a210c16f80ef031e0bdc1b4813b06021bdc2ee413b9baa3dac92f87e2812701b40498041008e0472064c06d017605240c581ef1d7603ac08e80c9019a0b2c1b2806d068a0c043b8884710d64f6c09d884701d6047405a925d00da182c2fe833b049211b41e1850a83df062c44986b901d601b475d811d068a08ac123884305be063c05781ee848f03ac08e822b00da0ce419982470492076432996f900e207ba449c06d11261a4c00f837300da0dd4b7c807106d203ac08e88d701de4374758822b03dd224e036801f06e601b41ba96f912ea0da4075811d21ba08ac31a889300da5be403891190602281c47f48938c6a) (q (ReplayFast.packedGroup 6 0x2c42cc81b30e32102c2c587ed063619c20d9c0c50b060d1c208858a8163027400480350b2203142c184bb036602c4a378718816303142c184bb016a0e4c05887ed063a19c20d9c09d006a164406285830976014409b9590818b108c38c8425100e1be204ec1b3084602741358245036600240e9823d018a109469140c580120914135929d013a11c40ec831f018908f626596be83a74a742388535290a0d1c062831f1a3902761358245036600240e984251b1a521494e809c83a709ac12281d3036600241f582b3047a4a7421284cf09ae531211ec563264e4f144018da1047a33aa159d29d103a1d8cbab8425018a367c18f94851a410a662b38d7284d706cc2b384251ae5091620881b283a7159c0e9423f80e2354a10ec5650ac64eba0e9c1d303b206cc2118d7283a71284a3781d9001206cc901821d298a11c4a379203068e08fc18f81d2847f1044062421d80121284a379203043a12b4ba7423da8d235fa10ec8031a41076621281b283a7104468e41b3806a06cc6bb800924064a7426341c58ace36a20d9c0350ace06562108da8818b34cc69c83471a6d014e1529228808b35240508d6c806f35d41e98ce2806b00dc01a8053008a03140ca8d6d244a10846c64195808a014c01a8037018a102c20792251ae5031667f8d03080e489468440b18b2a162c2058718806f16f401a8045074e00dc68e8cf7081e535469140378012011401a929d29ae539418f8d33081e34e201ac053008a002401a8595006e0c1c38c4037a48e1bfc01b84210e621be201bc0370c3a108437c86452a9616fc2cc80c50102143c3a380b10f6654fa062c4b509520144a82858281631d8cbab80c4806b1874029804500125a4405892450b7e16f4a8b8cfd1abe34b46a98d55006a0f2c0408445094212bc6ad86031ab902c6029861d0c82545c03885650ac202c46178db908da2952058c0530c3a1904a8b85bd0b7e16040c780712d22158c32187050ace1d3c058843b08da06545308c4105e606cc5fe419588da063c382874f06ea159c27d85010a061b5c27784f70e1a09ac5068871279e1572058c5650ac630b42778aa280a705e402985bd0161014e0bc8009008a0e9c94e974102f2002494e83a700a6027668e831f1a65014e0bc800900a64d84b8985bd28b6103c04e823d19d6130c676409d881e16f41d3929d26c2128404e84bd29aa367a04ec09d052215942b0975710b2214c3db883101420e1c2b681951a2209847324195863e0adc6954105863e1662062c7f30b0502e62ca86f908421c62058c37328e902b627686ca80a70af402940818796006c02cd2270765014e022800919fa34b47048d5d0842354c2de83a32ebd011616081050c860114a54948b08da514a022c1050c8653ec036804500a6354c038837501022c8cb7c8d1880a7041402281170012159402c8d5700e20204029846d185502062b2856308da13ec6164059820a011408d80090c8653ec02c89f70aca158c236855909f614146168c9325de01c42038c0c80b3045c08d864313ee15942b0805306ea50342369507196a3244615854f080e26a2029c481012612d42548d151a42063c288899a808b53ec2c58719080e5cd437c4043895e12d4691402b87960eca004c0451b62002468784e91aa25d0c29d80451b6200246878d6300e253ec6bc804319ea16c4130823b03a6361c3d68665102e02846c9400980b2364c0228db10a76014c69f929d1af210846d580091b0e2c7421b80150ba6265a004c0531a7e4a746bc84211b560e0c02c8d93008633d401580451b62015c1e682cb10421dd43bd80ad1aa2086404d800901620a440ca8d631b4a0404096812f0102031402e8003030e07249a940b1808a36c42df9244815b16fc30e82f705661f0c2ab864480a701146d880591b26010c67a853b042a014c6a894811b0e02b46bc80b1016e02e41a58daf056e491a056c0591b2614ec0298d512902361c0218cf50b6208fa029c09b0532085402c8d93008633d40588d79084216c46d581951b4a014c166804319ea01146d8853b0e8a2c7421b8d47002a4afc1228dae80a70e0c02c8d93008633d4015853b095604b4056888500aa014c6c34195808a36c429d84bb0c0502c602c8d93008633d401580451b6214ec1d3936107d601742508d87070a015c19080adae7204b43b04059808a36c42058d79074e16f49b0805d0942103c6d597111b4a5ce442988311dfe0762021c1950a7601146d88059016236bc0568d932d1e35e40218d3f007a1fa46a880a11ac60fbc41a41959a1e01146d880ad1b265a3c2058d788163175c1f9850125dd02b602c80451b6214ec58e8437015a02c4373404380b2018429d80451b62087402181951b26187458e8437131e02b43734059808a36c402c92bb1a7d06560228db12d1e35e420592d91a1d01666c380451b625a3c6bc85650ac606546d785b30bb2351c02c85d1077620843db87a11ac506566c380451b625a3c6bc83cb07661d644068977008a36c429d968f1af207146d5842109c2065468742cd9b0e08fe11d8d6283b302846a840538e8a351a022c53b00a601146c983eb03b235e2022c0451a7e102416f4053808a34fc6c38053047e36bc1e583d31af21ca467a423f9b0e014c0228d3f0b7208fc687931f1af20f349a58cf4847f361c02980451a7e) (ReplayFast.packedGroup 6 0x16442dd809d0e56102ca3a858a813b006c1c980b8803700243ca8009013a35d42da812f1ae6004c0588425003635da058c013025e03146b9409d825e35cc0098009013a02c46bb85bb03b21ecc2078d6d0c3a065c32041d99ae61d8c00484d9097e34640d98d70816318ac058409d802604bc6b9809d00121cb41a641b3894e5ce2058c013025e02c20cbc2bd10f504be2b3871882271544b7340c5881e35b2058cd73013b10946bb401b8e5a51d2009c009002633dc00d883319fd006e2ca801b1a1a107c2b38d0880b319f40978430803700240098cf709b20d3439680088027006c250800900261d8cb9c84bf1a0d004e02c8cff0162342420f8d0d0f66031467e805919fe16c404e8d030c3a00242dd801b00e219043d0907d19f6098c00983491a150316004809d1a0618742dd8cf9057a1902058c01b09a2002204ec01b001202742688d08813b01642038cfe80b3006c26a80088037002400d8d0900b2342c47c872d1a1a107c04e40598036342402c8d01010233fc258803481031e540044059803634240048059094e12c46838cff0d0613b4950875e80b3020466d801b1a12002402c809d8f2a33fa02cc3d900b1020600d8d0900121654a328cff080e32ec68140598b2a15946488407086e340a022c4ef08a100d61e580592acd006e2b385948013027401a804519ee0024a72929d003500d600d81d900364c6c004961f270a4a7425e8081018a5d3c00480350162501a01ac03507c60022058c0090cf2006c05885610ac60c7c2068d3b1a661f541f58d30818b020400d80b1270a12f4b0f8045263600d400485610ac6349c6928d211a4619e420687d51a3a0fac68d4081803602c49c284bd2c3e011401a80090ac2020466e8d271a42348c08d97570e26103442980c51a39020600d80b1253a020408d823d00364e1425e929d2c3e00d400485611a6e34f469c97570e2610344298d33018b21e46a781c90a950206004831f19bd0116901801a808715942b197368037027400480c5003612840218cff1ae612cc0228d188087006c25080c5013a002425780431a1201160d295fe8037006c062803501020acc0228113083e0b341224113818a0204159801b008a00d41838da8808b031404080450012044c0d982df109e065cbab80b1006a076c20f8da3015a09162038d9083b702c401a8da91b3e10240568d8c836703140408045006200242d6801b016200d4406839b079a065c0d98da90812536c6c641b38102006c0588035083e101ca6d8d90832f00d46c08181883e3612089c0350127091469140818036031404e80350012158467f8d771ae61c4c2068d6d0152020443b80928103027467f8009006a35dc0628d73081a35b405487130036158404080938a9607240cb80d303663462040c0351aee03146b9840d1ada027467f801b10fa22941668009109e5d5c6b88759016200d46bb80c51ae610346b680451a3202040568d6a810315942b1805726e20eec6ba85c90ae61a9c18f86db276a34ba022c01b00320314058809d006a00242b0808119fe35dc6b98ce30e26024c2068d6d01522a8414b8d6b039201142a58d1910ee1d6410e831f1a825cac69740458ac207240ed854b24a621dc40b884f008a5d5c0898d708127020467180c51ae6027467f801b001212cc2528d19030235c2040c01b018a00240498081095e12a40218ced1b3e0606a57892f03010206049801b018a00d41558da919da0204691830788123634166c1e5032d020601a80c51b5202c4004803b081236340548aa11b0202046d3831f267234e2155c035083e06446784245883e349a049c0c50565006e0628245059a01b4062809d006a006c67f8d771ae634640238093060e0aac6b8430780121c4c05885612eae214c43c854b0392366a155c06d0555024e06282cd003602c404e8cff1a32045c2508092803701b404e8009060e006c25784a9008634246cf80470555006e01880b100120acc204841f1b1a1cd46c083cd0596489c00d4307806a349c01a80b1013a34346b08071001236a42578047022e01bc03685610ac60c1c6d18b290982076c66184f11872124461b4307801200d404e8d0d006211141e68306859b0b34062803500120c846bb8d730966354c1d195c31ae90e8e2b1866104ce2f6c1a3c4fb17c10c86058800905660b7c1838409083e363439a8d80860f02c401a8da91b0a101c39a8d9085bf0f34165922701650b360628245816200d412282b3023609aa159c09d006a343420f8d0884d733b420f8cf0848b02c404e8cff0236338a022c0a9014e011211ec31f001106ce0249752820b10246bd405b8236016c0348296818b159c058c09d0012165406281050366160c0588719096a110c02841d989424e120d9c4a92c3e1c62082c0c5013a165400481b30e32012c0ec85832eae214c418938509ba014441381eb0c9e02842c59599057604120ecc0c5013a16540d987190096130c1d041b3818a002401a8591013a16540d9859908120c7c2c58051063602a4507867100da0baa0d9c09d0b2a031401a81b30b21074e204858b1d760a5a0d9c0490812162c05482bb2459031601a85910df202c420f87188163002404e85950162014498f85c5020902c626b8803047a160a04ec09d006a164405884250df102c604e8009006a164406285830976))))) (q (q (q (ReplayFast.packedGroup 6 0xc7c7d2412f9d1e3aa418f8f18824f412c8e88105863e3ef207fc5ed02bd03f6038894c818b187c7fb40b184c2096c793401d81621a146e8801d0172024409c960481731cbc2b4401d8f2a1cbc396889d0e460da405886851ba21cbc4668315003a04e447d89cb134d02c639680b901620314397868506d258146e6801d066e03c6228889c818b0da4a3640b98d0a0da418a800f0ebd02c61ba80b106da035a058c68506ea3072056c43d077d028686c8fff06323daa04ec6d7132500060008248812700049e8408d800219d2040c00128a9018600080fe80b7000407e405980021e8a01ec0010ed100e601c835b1fe100e601e80391eb9014602891051b964442028c05121c210648724051882a2792022c8cd11e5010e19988f2807f2c04209403792ba02fc0b2402b9e2219847894013a58e4a6461940099d223aac18f8f1e800f15ec741400583be0c5a000c0b90002004c0048007000a512c6b54005807e00040038d311b06143c015801307b200dc68d8047033206946c085cd000a128c6bf40378002001c6c1802b001200dc6bf84bf00863604a7a872d0301010e0008007001212fc34186f50a1e004ca53808d020a361201ac4bf04f5001e015803f0012001c37a80810e3235d46978567253235cc68c80431ae206cc42c87b70069010e2b380090d0612fc276827b015a125c00b813f267e1ad41e24007805600fc00480070b321bfc0218051006e160c25f84ed09360c6433840438056001c37f83d9007e16640098009034a0a34002955d0b06128c37c40078ace001c6d38013083e101c6d686651b1d001e00492990ace1bd401583d90086011401b8d230946001a022c02b07b200fc6908d371b3e12c42cb8d5a8087004c00485650ac612fc276827b1926142c007801d08da01a4069402b8056010c0008013008a04bc28740459106004a021c715000233942b38ced002609ac203866519cd00ae00080130012010ca2e8719005635aa021c0130012512c671402b82361c24015403789565cfc447402b823600ac034944e806b08fc914402b80c24dea003c0090ac2158c447880d0f72213c23f8059024e345c7718329066600d2002c5a300620e6c406884f002615842b185971ab611fc093954c800300040038005005600dc1e583cd19dd00de04080368057002425f94fe800b05dc0024001800e00140408001002635c41e583cd1b4233ac04e8da30812362c02d841f1b3d001e04080010026001c6b880431b1610246d184e9013a35346d080a1105e00aa021c013000e000401f8d37010235c46ad85b1047633ac002800900b6367c20f94f91b4500fe00995290011001e0408007000a00fc671804310421dac40d8831008a35dc0498d6d081a0a62049c01312fe002425f80050102001c01f8ce30086206c41880132b561d6444688210ed601146bb8d531c1e35d434181cb28d5011604080090d06004c6a984e91a9221040508d411ada087ca4589d10a464b2a01fc0050026046c384803f001212fc34180d300d24dec29396e924a5001e0038009097e1a0ca7b4007801216ec00280450126001c6c84093880e0712022c0050812107c0628007801215fc25f8683000a004c926925b0a4a10ec27840058102000400980090e32160c002857f0b761644204858b083e51fc37c40058002160c0408719008a1c5400283cb01261bfa002c0450e2a001c3ac888d002600042c180810e32024c37f85cb01624ad436d80048163224435d4005801212fca3b80050e5a1642002c009097e1a0c00984090009024e00484bf00261bc4a3b872d0b220dd40e94045801200042c184bf01021c6402286ff0de251dc3968591083e1be439096f6808b020438c82cb0eb222341e680090002160c25f86830b9652f400482650bc61662003c0810e32002410e802b032900162c5841f01521be428b804529490006009800100961d7c0044001800200240028d1909b2001a002c00500025ce44288819043a35042b280b11aea024c9b881a719c502c69768008812715946ba9371003e338a002c0010e3212840038005094e0a62003c0010e32004c003805910a2206410e8d41012607646714093801215942b1805728d20eec6ba85c924b1001e0098047028a359409a955b00d2001a01ad3e51a25001e00988d5000b004c00495591a31000600084a309561284238800500b2214440c8196800b0ea40028013001215942b08563008e001c0cc8d6904461f0409a952f0162546438680f11971001e00980090ce2137c37c400580a2159c6914001800220343ac884f2e72065a000c0090aca15842b180352e7211fc23e80070002001409385750ade15cc33b839b07760f2c1e6881b10620e1c0498cdd174233ba049c013036e01446928d1d013a016c04941b7836e002201ac851103200d40cbc02b043a004c004819703b64bb475d8d1309b210ca0edc0131a4a1bfc6a281d9823653220cbc2cb19ba4a64004403590a2206410e82cb001200d40cb8cef25da33820cbc03510a2206410e800902ee065637492ed0dfd05de009812f82364d7a04ec09d001102e612a8008813b1bc43968e6680370abc99540138172027400d801308161084062c5671b1902e606280b900121cb4004861d246d03162b3809c8173006c0098423032902c60bb955a813b004c00d80090846) (q (ReplayFast.packedGroup 6 0x1b8406e811c806f1a9402e40338066018c02c803705f6063c038860b11ca1aec04b883f142a296c19f8a57138e47ac0458a5d08ba3de4362817110460eac0e5409780da4d34075848d0689018e02c8a5500da2b6a019c059006e0bc40c78071030e007c0318033134e233c47284fb068a0ce419d874f114e4d345008bf917fa58cc600403380c6025c02c803705f601c452a883f006602761b484fb2ba203cc506846e80c7025c01b8063107e1a84122406380c6061c00f8059006e0bc403880c902a2182c472809d0196008c0ac40cba51e4c044fe409d803e0164b04815926ae321204bc063006e182c0c3801f00b20bec03886bb1ace4a3c303822b056248ec52d4063831e061c1a2803700b2095435d833b1326327c18986b906721d3c4538213277e007c17d807109f62394a19866300c6295441f8a5b14c24cac3f28a5c80c7269c358925b026500de0388b9d006e2e7c031801f012e2e5434d809d0d72182c47288011cf102760388b9d006e2e7c04b8b950d36018c00f8059134e2e4c3258b9d172211743f18fc6812f01c40318ac5003e01645ce8755012e269c5c98b9111ca1f94b3f409780e2018c02c8b9d0eaa2b1451f8211173a13ec4728801243a2e5a031c50700e200dc5cf8b9d00d205940368059172a05542a393bb0dc2075a01bc071173a0dd41b48165171e018c0c3806d067e141c3bc8037171a12240ed406380e20dd40b28059173a1d540c7801f158a0d14106814b00c628fc4d3802311ae025c5ca84fb0c1657041e088e51f2d025e35081d500ba02745cb406380e20dd40b28ac502960da45c7818f01f6016c06b816f172e1b5c27d8993172a058c572405980e22e6c038818f00360164625836906ce31340b2869d0ea2018c19f8ae714fe052c1068c47295a48fc58d8c4080c7006c038805918960d9c0b28369189a302c1a286c500da2994107860b11ca309435d89db00f6022c4598c310f06038c22f810a80b301c402c816506ea006c6258c17189a1d440318a65012e1134605833f15ce01dc108921b1882312c626875109f630ec47296fa812f0dd40388c4d00365752031c01b00c6032c063807100da260c0e3834480c701c40368ae7003e0dd4321801b023a03a430588e5184a233c03e842f0232397202cc059003601c441f806315ce01c4532820f182e072419f83791816141c70181da80c701c402c8a65041e305c0d58a55039201dc03192071862038c0388c1706f6063c2b48097007b00f423c406394aa063c0a482e305ca4ae4246806308dd05269ff8a5480b3072400d807100da007c5738059023a48ec074860b11ca3094467835f00fa093c08c89f71cb90166036801f00e22b9c00d80b5265201643058c230296056202cc07100da2b9c1068c1703560dec0e4818f057e15a406e853500b2025e0b6816f1816310436b80968027004c0c5408b829247ac0458a0c8293060c1ba8930802704ec0098367138e1bd400d83432d0e23ca09dc35516be04ea009c9c700360b7400980ab8dea23ca009c6f500360d0c0a481dd00ce094409d874b03d2007c4e380ab05ba36d415481e5247632f48f588fd11fe05cc18d867b1fe60e141038979241613f42889491002600fa103cffd0b4217241628375003e478c7ed88cb297258e20a4c2dd138e087c00f83791262081c47988fd0d3205244de91e301d61c9cb1e8ebf1001081e37589930d521abc43941498d3221944de90031191006e0a486f70d76006c1a091eb031e022c506824d055206d42c3820704f9022e031836901164cac0c1c24d0552177c4d2408b8c520bd41ac813a80370d0437b86bb02920d0c00f806301164b2c1b983650e1e14a400d82a906de060a00dc01b2615060e282834306e21bdc0dd408b8dee052435d824d0cb2094404591eb0306019a122c0711c7506ee00f93cf048905ce03e807b0e750526ae1817302920dc41a1801f049206ec2828245981e056638f81588377092435d90a702e60d040a4837103760d0c00f83731d420d9416e8505270a370c12280c9058a0bc41268c9916ee593a122c01f072a09ac12e824484d705440aa8aba84bb0564131828a849726f4230824a849305241b8822f86865a1a0b9c34102920dc41a195c30d7605cc93986990bc105ce0a495c30d760d0c00f817306e60d049858365058a429c94e8371045e26542828c0e845f1414117824505f629f451b8a9b08022a22122cb7118fe31c42008cae82e70d04994817282930d0c00f81492b8609720a4c24508de0d040c78343003e3a8408b81490e9e118412582a903be235a0a4c749036a10bc0058148848b0d040c78343003e15a437a86f712e2462435d8355138e10d20ddc1bb048a063c32186ef0ca109160ec81bb8682484423781bb06e60b045d6871d0d6106ee17b8a0713ee063c0dd86ba82ef05dc1eb8a82847f12d4873423dacbe001202cd3c300b108ee03e8dd483fb1d4c0fe88ad072e1b7c46187432b9907f63a9889b118207f2030c37b0356018210ecbc700ee2a4a0edc07100da0dccb2041d99c1215a20e9c01f1c5d072e13082672051071652a8365036f18e424241b38b6e38320ccc301066100060008b36832f4b544224107808e041ca08401d803a55820cac4091fe906066ec831f1ca105de8b2915307a2394209fceaf1d2a0c7c7924139a06e) (ReplayFast.packedGroup 6 0x129c08f4115822a4a647b1411786e61ae208ac1150b6a4c9c08b952905aa365208ac1450322440c0958099022904ae2e0946f022f3fdc18c836121a9045637a950101ff43847fb8f6322020c6486a8685252a107c882408faa025b6a00bc041011e068c00b804101fd026604c8f630cba15a204cc145025e38ac8708117111e2034427875907b2179c0189107026643b408a805728ce21fc09590ff0dda19e404c82170432418c4699098813304b4215884f075e155404c83ed090643da095c5e7247a245c19490630d761b3a08bc5c30256045a097c96f025d04ce44788150eea203442787b90062179c1c1830924ce04cc83186bb21fe085c09380552a7a04b4376891304f21d5c04280e1042206c2099d23d24ce0ca49f29062822f54a408b412fa20e54042b441279b12223a08bd1011dae365494782bd022d047ea809100807743fc883811f025a064471590e100760e0c0b485b90f2208c471390ed1dae02cc02b880d0f920abc84c4117884a4412085c0bf01820592082c66f0f0a309a07ac26b17fd035632d88f281a31ae401b40cf92e6190a063c17727a502965928cad00f22ac2051c41d02c1024636393c5264e00143ca83a104a60e7c9b086cd001e16043f592c5093a14043b7809101461a6c23284631561028e23282a6812311942318ab2809717dc3484015863e4702008c0091d760024025870901a90026025875f01460024a7d876e80130024051804b2636004422a93c724ba0afc04880a50d76087c2b882a9110e15f4b238014814b00244d38b0f0021024622a82bf00da012c00284d70da2221c09b865d0149004690180090022028c025875f253a01b407d931b000a0d14700809100e200cc06783650582031c98f81170b0220b479895f72af6593c1a58bcb2cea0a2a063c6c72dc6090a048c04311e605fc1118335038602440b340a58a5e14b43a580a90a3e23ea051c04b0ebe002494e806d263600140088345029e480c98f81170b02161405280c701460dcc01988f2818f031c4238604814701b41a289a7253a028c03540a5860a20b2051d29d1c0101aeb278968802b0ccc0bd40118a0a4e12004d31f0afa53ec901929d00961d7c98d800906ea0dc416895cf0d7600cc3f1823880134e142828507263e15f425e94fb2c3e480c94e804b0ebe4c6c0028d4f00121aecae780108013034c05280a3068a2a3c229820b25e60cd4b278bcf179618c4004401185a25d32004c52d024e002429f8df280132b7465540058716001498f857d270a13ec1e280f5002a0564b2f804b0c0a2022002c795253a00140048011099e200c9b0920301a1004603585bd23f2002c00881050e4e0f94279859b06e61202082c06b0b7a47e40059361175a13ec1e2406ba4060024002929d0f2a01ac068d1cb208a0c7c7db406b9006135c002929d0f2a04fc3ca929d000a01ac40184d701a2103c09c91b081a30014035929d020a0fac20d80d0820b3abc207903707d6106c81f406b8012001494e8795209647448e2880309ae0412004c4ed097a1b72002ccb70f2a4a74085800510060e7c2be83a100160f1427696bf02e21e5494e810b000a4e14401839f0afa0e8400583c509da0024b5f83eb025e104449c4009a36e3c641f584112349001603584cf253a060c7fd810b20760e2c21f8dfb02664124004931f0afa597c025800519a2586c11082b501f63f9c486816b1fa501ae004931f0afa597c03583eb02e501ae0c1810b253a01ac206902e80d70024025931f0afa597c0c18133253a0e2c002843f19a21034b0d8df7206a3fd411082b501f601ac486816b1f9d060e004804b02664c7c2be87950216135c267965f03060e2c21f8cd12c360ad448686bb05220fac2ce818b031e017483e87ad0f8e1ee420691af21fa430c58a9082831f062c004804b02664c7c2be87950216135c267965f03060e2c21f8cd12c360ad4486829107d6160418f840d1f46377491487ad06361f1c3dc8dd11e863d3c58a8f5a83171e5408584d7099e04cc004931f0afa597c0c1804b071610fc668961b056a0014110929d121a03ec2c0818b063e3eec6f18f671ea605ac7a2418ba48238420c1d29d1f56060c0c5840d2341062e98f857d02e5060e94e931f1f5615f418f840d1f3a05ce42686050246353a0b8cfa920720c7c8db412fa53a04ba004c795253a135c267810b02e60024208817103060fac7d541839f420c7c8d54173881a10940b98183063e3a941f58ea683073c541f58f0a82e73a341f58e8a82e340ec1f5903282b3516c2be947c8217042c0a4c4550d8d04ce2db85d723fe182400584fd28c5042e94e8795270a0e7c1d088032d7e15f400583c509da042c20e8ea88217107478c831f1d1d03463ca91c101a2135c18f8fae81a30e7c1d088030afa002ca4191b481970b04ada402180422c4422d8a2681930d3c522409783ee390c129902d073e0ef428d800f0b022622049cad90c622b52045ce8d1f06108c7d740638e6224b202cc6b92dc6058c02e403380e2063c019834300362b141a08b8d02da01641b3836902ca2e7c106814b031a1e243cb80d117321bbc91f40598066006c0388341171a063c5c79725061601641ba8505173e2e5435280038dea000a02cc0710066006c5c78343158a0d045c6816d06fa007c0b2820d03565a340a580b50126))) (q (ReplayFast.packedGroup 6 0x2f3c4d385f301b101d6053800906e60dc4025800300ea052c036801f134e04545ea8bf119e60164b19808389f62f9203ac06d003e2d045ba89a7022901ce03683450007012c053800906e20dcc041834106ca03ac0018c8316ea2f3c639812d0296006c0774003868203ac1ff800316c62d045b4830b003601f47114003868203ac1ff80fb0296047c0118bb71782269c1858bd51eb63cb400181ab061605b41be814b041a023403a80730b5e08a43d887e705fa0b243fc880506560cbc16785cf0f7903ae26d80eb1391023671087770119047e1ff806d003617d403e81351c5e0574aa0825511f9012e053800906e20dcc08f8caf170e052c02583ff025a04d45f7404b80120dcc1b88b8702960d946478caf00da3364305813318f6007c5f78deb0bee01f4025833325323a8a099c14b02da1b1418593fb0f55047e053800906e2047c1ff834106ca04b40998137003601f409a8def1c2a0c64719946d1c4504de5da8b3d18122ef209ac01b047504ce63f8b71181231c2096c00906e22ea208fc00906ca047c053412b8dfa231c97c411f823e01b400f89a700da0d1400f860b167a04f45c28b7116f201f446781d30ea21a743f281f1214e359c5c094252c91047e0a58549023e2ef46468c7f00fa17dc9c5411f8296083437e92f90f321e743c588c5256e32b44708bec814f00241b9806d014e047c593837106ca2afc57d85490dfa04ac592869d256e230444488ad0bee1b8a095c06d06822bd4200812a823f029c004837300da047c1a0837106ca048c00d812d158614140b180bb02aa0e5412c8f5c825b006c31896a71132222c318875300da5b3c095c5050175048e56c8ac9156a2b2c2a4830b199208d208dc6310ea61a740918ae90cd61cf408d41238d3a1d0c39f968913b5047e036801f014e00241b98365134e01b408a8ad915ae2b3c0498acb0ea61a742f8864b0cd61bf408dd27f0e2d045603683450c16007c2fa80d99bd60ce419d80af2866079c08c92d51822082a057c6190c79029e004837300da2c1c58587530c620dc41b28abb1b322bdc37e82351176230c3fe8895014e2bc41a0801f159a269c4a292d715fd029e0d593f28013029c00483410026020c011806d158a2e44057816502961bd402e40a780120d040098083004601b45628b9100660ffc34988f306aa029c057816511ae052c4cb95c31af902be5cd83750a0a2e7c3f18b950ea6217a004c0831d76182c00488e500663ff46f5806d068a0ccc6da831b11fe37ac0368345066600cc75e89f28013002404181252b6a159c01988e500463da476d910f03da0732004c0af0236029c0418009006623945c890e72d4613aa057c0830ad2587c75d80332c222e42053c46d0f3d020e08f8083022a029c17b80d9052201b41a280af2b26568424640af81060a4408a82f701b201b408f8345015e007c0918c230c1601c41ab836904160ce435d87e30141047e04181150682008c151811e822b01b400f808300e20a44afc923b0fbe229c23b817506a20da40118971193e23ca07fc3191ba9020e75d81151d7e03640918071052201b4095860b184603fc09695c707ce020c3f1863506ea0da45d585f90f522ef2041c65700aa085c4b6807100da03ec7ff8f6b213a04cc0178955159a2e940418273028e1d6a096c60b12da195c75f806d184601c407d812d0c6a3dac0998acd121a002430784f500ae054413c41339d7e01c4004866c825b182c4b68bcb07a6243430740ff822a04ac305896d1d76195c75f80d9024601b461180712c720fa412f82650c6a3f6c096934d068a56ac07f8ff52896102427a412d8522585430783d31206316c1b4827118fd04ae75d81151d7e0364091806d18460d044d3811f0e6e04ecae3411f80e202aa08acebb0522190c393872d06d21204038806d022a48ec08e80ed0046512474288f2822b1cb41ba807105220a4c86e960511e503fe0218c76811f4834314844880c700cc01a403b8b82086a01ac0ff006a00ec04785e31ec600d488380631bd9023e7fb89b71ec61284095808e81ff00d494c9107022a013c87084af0cba440204cc04d0b9900d601a8f6301fe026402781158b9a00ea04cd1030076130409b819121c20264b088ff71ade4a640d28a67121623544768291107903fe0c880351ec647f401d84c1099a1bdc88380ff1c4e06940b183752db903fe19692c8806b570c0c88145220603fc01a81911c56440c87683d31ade3fdc01d89b7097e2f1207fd29d013100d60a2803521aa0c647fb4035807613b488181910282126c01a84bd0132059a031c2850077018c01d910709aa03fc2688d9525b2014207fc0630076441c26c84d509a21bd407f403b80c600ec7fb811509ae24ea06dc6c101b5045601d8ff70d26018c4db84d3034a1a4c47682eb1b2900ee34980630942064494e8099220600ec7b18191013249c48814063822a047c7fb89b7032238ac08f8ff7005e04548838063220635bc0d2812d063654ec86a8291026a242c46a883c825b018c8818115220e43fc0c88e2b0f6a204c901953721c1018e08f811511da04b48fe89331b2a018c24a412d808e365a08fc12d023e18ac097d3291265047e882811f1d3e3d8a096c11f11e23d8a08fc115023e51bc01d411f822a441c87f84ad0322440ca378098822b045487f92991ec6) (q (ReplayFast.packedGroup 6 0x24c97c812b0f322944a878bcc8157008c019836506e60dc43e7813d004e052c10686610cce5724049cb031771009e5f68ad50bf22ef4106812a8047182c011801f1c5e00cc1b88373004e39c407580ef01263a1c34c80470749024ead2815b1cee107c72640278066007c948930701d63a1a011c01f0006182c04986bb019202ac1b2837101da0d14011833b01c202bc01382bb253a04562b38eb8804f1aec19d80af04c20ce400f81152866009c2b382212092107c29840278d760cec05786bb06760ccc19c82c30fba0b643a78627272e009c273804c822b098435d890d0e8a0ad415b90350daa1044a1940e18c16024c35d80ab068a0ccc08e40ab8126000c40080330c161aec1a283330155032630580930d76000c1a28373066600cc40080ab844e02ac7fe93011319024e0648003023e038404940c980060b84001811f0c16032403c821101c204b45d28033100204cc1ba809d02c659d47b440c9868a000c52380c9023e0384520811514921174b198a4d09f603b452580330ec90456001932b191203dc32c89b9091a0d6409b40c98006047c3aa87430e7e1924325864d0dca22a43f887fd022a291c5208a492656322413782332146290c4dc804d06b206a4064411580f208445d28bc32656322407b8233285e2ec4096848c81270d1456b8ac701261d543a1873f0c961b9456788a9265632244dc87fd04de0d6402693a71595024e0018a13159a11a456b809301da02ec01986a10fb5024e3aa84fb15a61b0c35195cb11622254339803306e6024a070c003058a045408f864d01c232a45098ad7159a21a4234889b2dca22b435086a32d7103860018115023e19340708a51026a0d9409bc37301da291452990d109f6293209ac003022a0384528811f058a182c0198801026a1a74529836906ea291451682710296426c7b48865050d04d65238a510c16445c5be9293198d03860018115023e1934070807904222f343aa812d05f22002099cbcf13561a740fe412d8006047c5e6875506e60dc40768bcf2cea13ec34e94ad0439047e56a8a4f00f22f2a08ac2c50006047c1788114823f182c35d83450666000c08e88010c0e242208ec60b21ae0dc408d8ffd13e60c6c90c911682370aec15e929d222a046676d842321cd045616282ef0bf601f451340ef9c7a37f475183191d7a3792011c00306e6008c077807b160e2c2c96f82fb0d3a445c268856881df000c50e8a2b14521a742b486c7252234d2011c00306e201dc03e8a37152e052c01181d90df503b600f837106e6182c0778569023203b42b48003022a252445c826b02aa054403d8ab4822b058c35c8115068904660b186b9068a182c150813d02aa04560f080592b163802077c37102c60dcc35c856701de0a8409e815527ba016429596dd0d4231a2077c37306e2007c076856702c61ae4001860b01de445c7b496dd2dc601ec4a440ef86e60dc4077819900b103be1b881630376303c15d82bd1d263eec2128fc081db058c35c80030c1638bc73c8de5181e5b8a075c2bb057a4a746e48e7701d3108c72640e780f203ec0c386b902a20174a4f92e901b300cc71940cd83920a4431980bd16cd032e06b8edc815709549df8ffc814f0eac8c2408f9e1a40e449582a52369013e2e083608097012c7214047801a013c02380a7011d01ae03580e4814f013c0bc408f8cba0392046c9cd2c2101fe7f88def07b23ff2035c933011e0092026c33905ae082a013c209137d0036019804d009e011c0bc8e1b001a2f8c035400d808e00cc0278179004e057403f800f001a11bc4dc80f719120ce410589f10a52148444e407f8066013c0bc8047009e01d632e872280e70adc2bc406b8cba2272013c03306e208bc0d28344804746242b440098d0601fa001c00300120aec00180091d760dcc032923b08da008c2e18bd31b821af2011c0270006002475d806508da4a740bc811d06ca008cae180e701d21eec48a8a350c4a265c74289670d6604a43fa8994804f000c0048ebb253a05e491d811d06ca0dc41b9822500da009cae1806b0d7606d408c858904ce0672035cbcb159a2f3c5998bb92cea0232013d5c300060024032929d02f201cc035802680e7000c0048ebb253a05e491d811d06e622fc35d81b502320092035d29d02f2480421087fe8013000c11593570011012e87889670d66159c212842306fd002600191b9024a4a7401989468007000c0048455057e03b4587400980061154004837300da007c0328405057e4f1c06680e906ca15a4ae1865d1bd60ab46ce824b13c627ec443851902f5000e039834100120d9407583ff00960dc41b9812d134e000c2f380750156198437a8381124605e42648bad019623bc9b0853311ea01aa03ac0030bce01cc096834100120d9407583ff0dea10d2001c073001204b41a0836501d6000c02580a706e20dcc03a801b11e61bcc4f940758ea618c403a885f19d22ec46fa8b3280eb01d42828b3680eb08340a580750a0a2eea039c0030096029c004837106e601b4039801f06ca269c08a80ef0236036459f40ef8be204f406ccbbf0296023610680758ea618c45c440738096000c3a980a700120dc4036836500e632045b986310a920834584407380e659d45998bb9041a152409540738be6046a001c0030c16012c004837300da01cc00f80751962) (ReplayFast.packedGroup 6 0x191c61340cd82ca048c09f8ae7019a30ec0738c4102de309442e8211027903360668505189503360b28375189a1d4409f8ae701ce31040018a6504220334612413f827e01b45328465184904fe09f806902c904fe09f8c4d00da29940e4814101ae042c01985671dad050628381c90db201b406b8a65021630ec2848c4b184a1a6cb4f87951e3d04fe0738507039201b4532810b01ae1b6409f8c3b1882311c2398141184a0e641c681d111b105060368569071a3c5a09fc1c900da035c532810b0a0e30ec2a78c25028e5a7a094c54911cd039e073850315cd039e09484fb06ea1404073813d80062992073cc3b189a312c34d80e7184904a627d818702c605940a580030066299406b810b1d05048e1ba8c4c821327fc3188c3e81c302f403c848681930d941b9897501920ffc1a080031292042400d81230176052c070412384d60e5403d85f51c4a055c71741098602048a070c0c901760c0400d83ff12ea0dcc5bf863101c201f45b540e1964238c2064c97506ca0dcc06480bb029646ec3568b7f16ca1a7431886fd0e2e23044568905060103261b9897506ca05540a88ab915862b04621829f118222b44828ab4801300241ba8009019201a400185350ad211541b88367006603842a18ad114962e545dd863701821bf40848501178a4e045eb41098422024cb7187510e2e23140848bc481c303245ef800900d22b6429a80e102a2000c5298371173e0304019801f037a53d409484af1b7a2f3c03c8e248253017472d8ede81c303240708bdf0a6e2faa070c5430a7a2f62064c0090a0a0322066c69d291d020e1b880328013000c041800919d22cdc2a48bde8107020c516813f0a0e2ccc28281411569020e004854914a6083c0418507179e141456c807901264d743c788b30d462fba004c003015a00242a2853f01c2292c5e28147017e0334284809515a20c040b180791bb236cc20f80d71642379a066c60b0542008c19f80cc81c32f64056c5070a0a008a004c535027a2cdc29b8b3b001214240b18ab506021c1459b8b33072a15a400f80ad05da11b42808147166a5c0cb418b38815b051c6ec40099666024c09e8b370a6e2cec4928535028a2ad435081a7028e140c2b4870501c23d5449b81c10012061419680ad025103860a385030ad201b436580e10ede18ec3b6804a81c30384305812881c3237444b80e108722a8a0a3c79526c21dba0a2cb37072a024c0c38003012a0bb40c38b370602058c350805d0f2a376209ec507156a14140498b33028a574427d8b3d027a11b459c87550fca2cd20a2cb330a0e2ad451684fb167205060498b3d0eaa084403c858d243904fe27d8b388273598446884a10c1604e40a0805d02aa04f409f855127e904fe3058141027e23cc9948edf242205120a0c60b027204fcb3086a10d4a12d404986bb026e050447993290e623a0c0a2c42319350506b3088d1094248f43f680432652183209fc8d121d60fd4350923d01260ccc35d4139a22e08fc7b4413798d232c209ad63904ce098c6ff41339792371c53d8e72825b01a406b409188aa0242095c3d31c1d04763aa8ca282233aec3e540ad8bb602b2017c02f04ed03be00f8cb281db01c473540eb80e20622058c0b124bd0386b8489d0819b0334036834301260384019836506e606dc0758e0b037e0694076846520f503b61b98343265603dc28382af06ee1ae4abd40eb8126382c05f87d881c301b406683431db61b841b980ab0d725b8c88b40cd80da035c1a180e129ce0d941b9971905820aec187810713e655ec0db8c9f2656496c06640e180da035ca73917b109603841b282bb061e141c9e794f508690386036876c819b035ca73836505760c3c0f38257020e553a055c5070045024e01180ab173a2fb431a8bcd08c6032459f80c3019a2fc42838bdd01261514214920503ad03360648b3f00da29440558b9d17da18d45e68463018600cc2a487530a0e20ec5ee88c52d9d032603480228157008c1b98bf100da01a45288b3f17da083c3a9850717ba0c9c1b28bbe81270dd459f815501de141c5ee40279f6e197c7da40238006008c070802717da293c5e5811f0422032407583750f9e05443a8869d0542486c1a34027822203ac011813d01c2000c0138a5105c2298c04987890f1a1e5c32380ab0a921f3a013c0030222008c2f8802706e603b43e7869d09f613e2013c003004617c4523809501c2044409e820d01d6182c0198cb307f203341b48bb90356009cb4681cf0a6a07fc3cd8647198e043a066c13d019a1f3a088c02301c2182c001809506e20d9c1ba803319661f3c31981110d3a17c45238bb90dfa0c8c46088c3115a2254186874308ce1a32088c03306ea0b8448340eb81d6008a066c033000617c40668a4681c3038456a40ef953e2b5a075c5f9027a052c070cad70be22b32064c003030e008c2f88a4f023e53ac3c4878d0f1e1e5c32388b3012614d405587cf0ea215a422a80c901da13ecaa28be08193000c5278211030e047c0118095006623946ea88612446044475e930101ba2f445d588fd0cb20cf2055c37506e604f435f88e48127000c0c38095015637548c48e2c804f008c09e820d0296009c0558003035644bc3cc878b0326063408f81ff05c217c41fc8a4708ce38d2013c02300060d941b983710f9e04f4013814b041a)))) (q (q (ReplayFast.packedGroup 6 0x1974787412580e602cc18e880f1dc21d7443681231d6d024e6e292710dee05a47468093024a052c03b8371147900ae03982551e22168c1c996b51b8a00c401f92991d1a05441cd880f0eba00d47888267005615aa039c1391dda01cc94e8ea680e73c540398e5e82731e54776410b827a04e2084c10b194e04246568003152e1d4434e80bf035904f600180bf152d04e609c81ab06ca31fa09cc003152e083c09c80df06ca0dcc63f8caf064e10043a88c71068232b209cc4fb0a0e3284583816f2d19032e06580fb80062a5a065c1c90e22033c07d88630c86240c065413589f615342838ca10a0a1c345838837195904ae27d8ca4823f16bc09e40f1851e0b0c14194e0819f000c06780f1021b0d04080c33f004503c60678033148e0d945dc8bb101e20dc41a18b33159a05b402d40f180661d04067c033019e006c17d810106ca0dcc0784101819e0bec08040cf80e203345e5801b06ca31fc1b98caf195a1d445e58a9713b20dc45b8844d041e31c4193833f019e2c1c01e84fb1941042e1b98cae82130dc45b84101867e0d040388a5b06ca2a2454b8a990eaa2874080837306e22a6c51b869d0dfa08340a58391295a2a4427d8a92820306ac1b88a3680b7052c02d40f194fa2a64544844d153503b6611886501e103ae018839a81c730847e040db826a50ca04fc5f10bea024a044c01121e101ce901802e80c700bc94e802f0322036c6b7402fab8600bc0318035013e02240398b308113027c017916101123bb42bc82c5006a038c17f901881c70abc0314089813e45840178063006a0ae4598802f006a022402c82671c8d027e01780352c2a1aec02c803f166100be01781911c8d00be01f8035005e03ac8b0402f805e018c12a916524e23e0c04f8eed007e458c18e911b02460abc07190aa805f452401a90190322391c01f91630b5600bc3d7875d0256458437b860b22c103ae598826700b1038e8398613013609bc05a803500ca040412d80eb058e45242bc8a408193240c2f889ce817746fc8d984ad1f5902bea65895b111a116c38d409587e2460a01bc151006d02060b1814080f3011cafd400180020dc404080df015e0d0c3218109019202ec60f8079183e2e5404a85f50dee39da064c071012a047c71840818682004c525400181c62dac1a180bb0002252407180df015e02041088b370c620d8c064810a81c70d0c05d814b000102060a58b7e80030d0c0b180af01be00045538a4b0036038a000c3410686058c05780bb01be02045ef80e300660d9400040e3807e18c47b5408180360202057c3430176037c1ba834101c60dcc01982d314be02bcaf08b95180e119c086816d02a5038e01f837501be0a4403889b30c6a032a06fc0cf0686033c02c801b00062a9407680de819f033c09c83730285033e0678ccb06e633341b28c87089a0cfc63a40df963225d40b1808180ee0ffc6ea403d83560dec03b8751041e1b0c0b7935d26d2215490d803d0f0e17dc2f585ef0d2a037c07187fd01020edc30a939282870334076800301ae033c0768b7b00062a9405e807102c625d4741413981da23a435c816312ea0172096c01300b1033e0668071019d03b607683711875033e067805900062a94034850916f632641508ccb0c1601ec613877f104a5b141ef83930752334a067c003019e2a92076c003154a0304038829106ea27fc3218edd00b201c4148822b0405033e2328c98815f55a4571403f815e0dcc0198143015e0dd40018a07007e033c9b0814502c6394c09c40cf815e1cb401f814d140e050c057837501da15641a29211025a138c067802306761aea096c3690066011201fc505015e0dd40a18003029a058c9b080d70066025490885010dea159c0a7812d0caa00fa096c9f7140e00cc096414fa6c2281c1dc86e105a6331424d8980829b5ab4057414581ae025408f82a105a637220a1c509000602bc2838b211ca60dd49b08a070066050c0d281388287035c01982a105a63b6a057c6431642141c32180af0a0a2c82057c0af0d92190a057c0af11b6190a057c643068a182c0018095242202bc19d83370c36008a0a0d6e303320172067d631019d03b60d28e7513861a644328a07006627dc321850500060da4237953901de4cac01180ed049e07ba096c5010a0a4d840be947d0c7d034638880d0823f2c0408f807d00f6288208fca4b00f22b4206cc68912ca0c7c69a406d80da04b2056c26909fe5c5202cc143028202b45ed8059167a000c352871129ea007c08f837101b1050e5f7837500b22cf20a0c05900d22cf2070c0d71db101660e48003149e0164066840301c2024c0a0814317de1d4406b86430fc600244758f1d0a9a2f9a0a1c003149e100c283855901ae007c08f80091b8d05065ed80e1012607240018a4f00b2100c5e58009072a1a840aa81d7028612e2070c003149e016406680330a0a2f6c0048bcb0282053407040598006293c107837306ca2fbc5de805915aa05140498751064e141c5ed414580b205061a18ad480b30d945de837317de000c527820f030e052c02c85050a02047c5ed8be10a8e0ba43f740598296061c5f78003149e083c0e4809300b21d4434e94ad068d04fe0c88e42827b16ac8e941238b4a002c3fd40e79b7e254c92440cd819a04fc57380e7188200cc0018a65184a01e40f984650f1a) (q (ReplayFast.packedGroup 6 0xae233816a80330dd406b40038032020c0014019ab860044001837503be07ac01f80690242013c03a804500561ae464f831300721284926801900a210aca8b837112060152022d61121e210dc087402b8006079400881eb2cc201d403481212b860dd404084e30056240c1b582bb008900ae01f90e9222a38c44d08917247a00ac8334081807e1b4cb6e911880eb000c0348121009e570c008837503d6079401f86f50a0a1bbc2b49661032e043c044842b0da6015639c90e8809f00fc00181eb002202b201cc0a907ee327c92d402d821e073c0174003ab860204088810701ae0aec00180112a02159c06c4003819e0204088810701ae0aec148803f000600b4ae18389002200e4114804f011254044f38e13163e24fc533877d1935013e00180d7005a570c08382bb0022020402785670399013e148803f2a02279c5338c9b11a210243f98f61063e43f2016c0030102044408380d70576068c795804f04aa4c6c01680ab1f9100b67f88def00aa00b42b380c4805b0954800802d016620543ba96730109013e06b82bb0222041c7958081033a068c0088def1fe201d425a804e80eb3fc401f8ffd111e20343dc950120020c747f78eb11f9201d4a9e93e5006a0d9419482c50621000e04080d70576030c001804faa024002001c10701ae0aec0618f2b033a068c00186bb063a3ac47f7400381ae0aec01f80c31ffe04440838f2b03523f6c04081a301aa000c0548ff5009e4c6c058404f809e10247f8400381ae0aec08880c3034602040d48fdb020e3cac06a803f1ffe000c7f880b1032a51fc28e8621182902c67f883830d2637bc0588fc9007e3ffc2d3861304323cac1488ff90cf203ac3e687a7046e17444408ff31fea0e7420a803481d73fc46f78857102609d4075840909ca145406286cb1fe9035685b97208187035c15d81070102540406140b1816222dc25a8b6c8187068c0888e1304ca030c58f80aba16e23ca040c11101ae0aec0ce803f020e02ac0e980810dee0d0418780d48103182c0e980ab020e004408880d7057606740d1803f06e6035418788cd1d620cfc27186bb0101035621a80d500b1074e1b280d68007000c35541cf8006115a000c0030001005e001801681f3000c07c40918006024204ec0030139029600180a4820f000c08341c580060712010c0030041073600183e08397000c16941c9800612120e3c00308d5070e001848e8033006410041c1800658f2077c00301dd06fe0018ba2837b00642f241bb8006300a0dbc003140506d600194108363000c45e41af803224f20d6c003129106a600197188347000c8bd419d8006539a069c00301a5035e00180d6831f000c510418d8006289a0c5c00314d906260018a4c830b000c5164183800628520bfc003151905ee0018a8882f3000c50d4177800628c20bac00314d505ce0018a7882e3000c50f416f800628aa0b5c0031521059e0018a9a82c3000c50e415d80062a520adc003152505660018aa882a7000c509414f80062a620a6c00314e505160018a168287000c53b41418006288a09fc003145104f60018a3a8273000c5084135800628da096c0031561049e0018a84824b000c5594117800629d2087c00308dd042e0018a248157000c37a80d7022e02ac0018a8e8213000c3b640ab8006035cb8c917b06e64cac37a82550626093c35d80aa8033000c00c4097812e1a2c12940fb8cbe028a070d56b0c461e4a065d1b9251e170ca5d808c81872db4709831f0161026605f8b6a80c3018406f809901860dc45b8800306e60d941a18341152e03d46578c7f266e31c2061c099068204b204cc06101be033c65686a1018632bc35c80cb01322dc40aa800301a22a5cb1e88631dbd02660658c2500c2030c35c8caf195a037c350803f019e01a458380372c1207740f2890b222620a422785390132400c2978ca681970dc40858b7081870dcc1ba8b71195a018406f86a1019e000c3e180d70a8a3b64b798ede80c314140308ca70212030c2ad8375195e033c32189030a7a4442061c50500c204246128ca7019e2dc40658caf0ab2000c29f80c301c1018607d810f195e0dd45b880bf09f632842838b0702de0844a29845500c207ecb46410f89f63284388810f0a0a32b43a8836706e231fc48186fd0d3a5a24aa2410f96e2042c0654061819e043c3bf8867026a018463f41238006122a049d0f1047a5842045c08b096a2aba03acfff082a3fc2039c07108e9019665f84a9096a3ea2027c4c328e100c626a804e805300fc03a802900e60e4c0498722805300d403280cf005201cc1c996b504da04fa015c329024d00a601492711d1a095478a926f001e05a418e835d1dc100a62dc934b1b8a00c475b805524de00a4015807306525c3c01a8ec704b60b1c12087bf0ee602141e687911df100c69388e8d04aa3c54091831d1dc100ae0398393005600fc01884d30e4500c6018818700562dbc980402b9d1a00ac0398393007e1c8a015c03100561b6c0c38073040a37141a283292a023c5425a81251dc2048c75b81271e221e4477c83cd016620343dc81af04b600d2092c31d1e29024e32e8e608057081401580318062398403ac03f00e60e4ca808722806300fc039839300e900ae0398dc500620e4c0158f15007e3c4c0498f112d6a049474680991e1a240433c8d1f0e26) (ReplayFast.packedGroup 6 0x6404493110522005a012c08d015a27ac75f807100920a4405f80bd2796009205fc08d00e2108c18c8e9c80db141c284803f00e201240d2808d00da27a475f8291033e11dc3ee88a7115602f418e882927824e8c35c406d852201b2046c2912602023400c87f700e201240468019060602fc0388849012502fe01f808d0b86006414894bf01121adc33f868100e2012412a830301961d3a046c08d05224efa046c19105224a3c05f4017802e023205fc29102d200fc283807101a201c402486550119022637a80ad00e201240398088817b01c405e40a189b2005a039c0730c5601c4050407380e218acb3088d100e61f1401240bd9fde0a9476740ad80e2001a046c63501bd02160038932803300fc046837505220064042897500e218d4024408d86ea01c4148803f011a012400c80ad21ba048c79588f305361d347a6835101c102b6038803f00920a4474189e9251e108c7ae401980e21cbc0268291003102361ba9219010a058a02ac5670265004e0308bcf00262c2c1a18cb10be620440348b7502ce033c05f80d28027023464180550322059c067801316ea0d940a58c291baa02f40e08dba811b01540b38211015a32740628c7326420232062c16700c20d045e78cb1223a04aa056c05500c205440c987870fe202341a08bcf2dfa32c2046cc73061621d4b4b8ca50a0232c2026c007007e0392009c08306ea0dc401f80490026000c1ba808300d2007c06a86b900460dc405680c5068a182c35d833b007e01241b380f1260208b4904860702264a1c005804d0e9e023464e404d807e01ccb3081e3009903c641480fd285a27ac1ec96dc818b182c01f929d0022031441482a10d4204da06ac069003e0dc404183750ab6141427d95c3015a00fc02483030006001c06a40ed800e0392068c03f0092034401a80ed0cbe0182076c007007e012401a841521cd034e0018eda81a300d40688255006a01bc069809281af18c402440af813e0162051c037003632241e3834480a31aec011400781f2001c02880a281570a9410a85cb0b3e014c415949d0f59028e00380ab0022028c2cf929d0ace0014b508e9d197a00d47698dbb07ba03ec04880ae80a3107402840a38156001c051805081571f4c003c0110f2a02ac94e862b1d3a028400340aba53a10947fd879501560c7c0548f66818b004401f80491db60314212910e818b562c008803f01422c7a060c31f01e102ae76f84252225005e042803f018a01c40248013000602ac48180170c6a049408180c1251e3b7c74e831f09ae3a0a00bc00300e21a740788829034a005c9478169189d03160198085007e012406680130006040c947815709ae032458f40138682004c3f1408586ea035c2838559007e1ccc38380850a0a0a2407680c5006602b2076c1070a0e156401f92e306ea15a439980ed09f61c0c38080d7251e138c24f889c81db0dd426b80ec820f00fc3d24103807e1f42080c4231d05024eae1809311e6279c58f83d507b20f2c01a8e13127e282c0d391e50e9a26b2049c1912c2200fc024809302fa10942b38c0c8127064409182310afa024a07cc03f009103c6078803f0092000c58640f182ae03c401a80111dbe159c889803f084a0122078d29d007e012488b865f00c20f6c1e78e33196e24fa077c68f01d5010e021813b11e503ae19982dc81b710ec07c406f816600fc01e806e815300fc05980a1a4061f42037d1fd0fa101462b38034809301240c88e30809301bc024805111e201be02892030fa2028403780db00a2071c00491108143014405080b30fa102868fe805180a24a747ff8f6b063e0284018911880a3000c3e8404981d601248748947038654a4b0e4049894243a449987e100a2070c0248f6b2c3a02a425585c306ea442c34184c50a025292075c06f025e43a408787ff085613fc21b95c30e71034e0a49326815302a406940e788ce1a840a740dd88c61194350812c81b30184233815b02ba11cc25b885b10de144c1b4817a818f350ca3180c681ab2c1444e86cb0e450346048961080e701cc14e84b5089d031601f8ebe8187128406840b383ca041a058c3d3020502b630580ee81570a444e7409d87a6237a042c37301390206161808501e101e64f684690359016e2dd801d0a0a0d8201ec01b0c1500de01b803306e20dcc1b281b7007a016c0bb82f10279016e00d81b10ea21a7402d82f102fe113437e81ab024e0cfc0c6814b041a0e44a5680df09f6056202dc18b089a1bf40d5817500b60cfc0a2405b8ea21a740a5820d072252b412384fb029900f600d81b10ea20bec1778dd7041e268c62b844d064e314c06f833f15da00f45894037803600cc1b981010389006e04080330686006c0dd80ab02960d040e480370d260dcc1b281b7064a06fa01bc037006602041b8834302c613f400d81bb068207240b680ab041a0d9403c81bf01ba0c2c02d81ab085a0622055c081003601640198371165a0bcc0c2403781020d0c00d81bb00660dcc0db8037011314140004081811200cc37b83ff06e20d0c00d850503324f3c2bb808081130d04ae1803306e2066c37a836507fe001494e803f00220b0c067964f010b272416d97248103265406740759e025294391404f809e039c20e8e4e80ab2f3c03b8166809f039c20b9248808b0954344403988ce00d2013c0271f51))) (q (ReplayFast.packedGroup 6 0x8411280030586001c0cf806a803b009c12a802504c2098c00e4025804e095400c8023044a00946da826501fd009e00c8023044a23cc13093f0802b0054010402580320894479825513e5007600c802327d9006600c8011003200c400680170032055c0118225003a00cc7098b1f04ca48a401087b5030e0cfc1a18773027602bc34f8c76803b00fc00c8157044a0d9401280810d76043200cc00d00060064a8086f504aa1a146e881ed003a016c112829500a20cfc4ef80268033000c00c4029819e0184024800500550066ae18019007e00a4067804901820402014c019007e089401483d907ae045474d4029804600a200cd5c3044a279c067802d04c20064017c01b015d00b601181808053015402792488047069c0118020804b00fc0774023844e007c11283430046098c0f7802511c9008e00f8343044a0eb430586bb00be55540208eb113e6008c0194025803e06841a1833f06e64b3418980428047068400f833f06e60d9416e92cd062655ea010c0010045004e0178001002600dc6358005002e317460085f506e200a2009c013004200ec01b803f009218c400280388043009401b8021000a05cc31880f88043004c03d802100d22d5a010c025002601ec01b8021000a317a012c013022e01ec0304013806e004c01286db003e182c030800f1c5d004e00986db00d200945ad8507048e055400680c2804b00fc0168013800a31b40b985f3004a2bbc01a8012804b001463685f30db600dc0c3801f004900ee08b807715d900e60b9807715dd00d6000802f006e01ec30586bb0c5e38ba017c03f000a2ebc02c802d806e035a012c60b1c5d00360548033034a01bc016802f06e200fc8c480a9180a0b0c44e8629001a057c09883652932550434c886502c648641c785c72bf6009416b82db035e0ff405181f5037900be1b881b4805b00b405080a9005a134c26b81c3007e2274391800d24de06940c884fb019e0dc495595fb01b603cc582402d815206940418162805718c4009402982862d74637807b0051005603d807d002900863a984670c621524010402988ce18c4082400f8db6003a010c129114223149a7401580420054014818d000a05bc3188001027e00ac2b4855f09a20584231803f03f100ae22a800502de005c0c18001027e0634318875300420054085802902724cbc3008171118622540b085f10cd61934015814480430054085802902721504002816e802b0054014837302de00840c781ad02c600040614021804211542a6856880430dcc0b78021028a054c0c68001027e04742f9869d11450086010837302dd0086010836502f100860b08029027215240c6863100421d4c162850d15c209bc01684fb0a9a0504173932b02e2043c053402d805204e42a4818d046a231441c87530c622b8413781610522063c1ca96bd084e02d404d861711021f343b38387085606e40164021805204e40c680210c621524015c65901ee06343a9802902724cac13f826f15c205e2014c001000a00bc35c816f027e1a74014818d02c200fc2f880350ad2115401540358a6a18c42319446805f00140b78001027e1a74014818d0ab615a40b084550be200ae45a8371030500a6002816f0dfa0d9c0bc4015802e060a000c01b06861414000803f000603b40039501010a582432a4005800a159c00a4027802e00cc0b288e50e1500561b9800300660132007c5f7015d0016ae881912d5a0dd401a800f002a009ca378011000a4c9c030816323aa116423380fb035a379c7cc8fc101c60272013c3752d5a009c015800f002a02e40848aaf01ce018200ac375006a058c0158015005e00a405c806480530054b56802900721cbc391403986ea0674a298c48805300541ba803502c600acb568109011600ba00ac375006a058c013946f28a600549fa803b20110056008802906ea00d40b1819128de47549938005001e00acb5680390b822a7405d8095008a005448f8dde802b0e1402b801500a602ac15287ad08f602dc2254045870a00a404791b51cc646dc34b80aa807300440148375006a058c0c8946f23aa0e4c0319327000a003c01596ad23f602e454e80bb012a385c08f838500ae0054208805301560a943d687b50f5e112c3ac87730eba02dc23d80b0802b00547d7400f806a00ac013819106ea0e5401c802f073e0e8499380050b02003c1298147093900e60b180dd012201e4022805c806b00ac01381912d5a0dd42818569034a153c01a8039072a011c04b80050d1200bc0aa846508c604f201cc061019e00e40a740358ad2153c29a81a50a0600ac01381912d5a0dd403380cf006a018423381350d42055406c4067872a019c0238097000a00bc344846502aa04f2023c395264e0954017804701ba068c0634067872a118c2f8802f28f64c9c0e880ba80570dd406f80670056118c0148373039500ae06f802b00ce0dd4014809902d5019e1ba8108804f000401383750a12058cb5686f50ede14040848046804f0dd428481632d5a1bd43b78501032206cc401800503a2094c03080f5004d011e780804700ea577c2c78a08808f26643eb802f083a0f22012c0470cb203dc644920b00ce0a0200cc6691f11005e148806d0032190c0018089011a01b400c80170942009435c8828804b02b403880490d2601ca00bc08d004a27a403680710092) (q (ReplayFast.packedGroup 4 0x516419f8592801f0044006800b019e003c000809f06ca3234305802f0d76099c075833f003a0c2c63c40118012000400580cf001a0dcc189860b005e1aec19f92cc801b003494e80090b86002c067802f2532007c000860b0d76003c04f82af06e2378400c8994801b000400580cf00124a6400f800f013e0dc400d400b801a0004305811b00120034a2c800b0002182c00886bb00260dcc19f831304a1004e01f8029001a4a74004931d03220004305809f001e111c1b880188023000401f80af0051003601f80290002182c01380af013e003c096807b03220092004c037001a0024157929d0576064401f80010c16024c018801300950026006819100560084004803f00221a3c19f8080805700043058435015e55ea010c0010c1600d401040098002182c01580091302499c01886bb005a140c0104037807e00a201ace01068900c616280368013002403f40138af2004a016c0f3002500ae00483b0804f00247fe4025801237ba011c0091bf900760048df0803700240528dcf00332c940a58b84801300fc012803d004a0074004805900360064112802325324a4c1a94023801a007402c80250032089432d401d804a0064011822504c2098c00e929901663a8c73d808702ae108c5c14025804a003400e40258092009400287e2804b) (ReplayFast.packedGroup 2 0x15c3000a003c000800b00060462002c00b000d00060028001001a0024007c00b01f1003600b800c80130024064400d80120332005c03300130024000800b06e657ba005c00d0016033c01f80010c16007c00a80231cee0aec94e80e91b91003600580cf00120004305802f0d7600341b98313001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40229 : (runProg 6 (evenMask 217) (s40229,get4 s40229 0) p40229).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h84 h88 h90 h94 h96 h100 h102 h108 h112 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u96 (R u79 Z794 79) 96) 112)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u92 := (R (R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96) u128 128)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have u28 := (R u92 Z1394 92)
  have good : Claims4 f s40229 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3593,(R Z7214 u88 88),(R u1 Z5 1)⟩,⟨(R u15 Z737 15),(R Z4700 u120 120),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u38 Z1926 38),Z5325,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2673,Z6763,Z2673,Z2673⟩⟩,⟨⟨Z163,Z3763,Z7374,Z163⟩,⟨Z1052,Z4831,Z1052,Z1052⟩,⟨Z2107,(R Z5670 u100 100),Z2107,Z2107⟩,⟨(R u113 Z2943 113),Z6886,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z365,Z4052,(R Z7548 u88 88),Z365⟩,⟨Z1205,(R Z5014 u100 100),Z1205,Z1205⟩,⟨(R u112 (R u108 Z2274 108) 112),Z6067,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨(R u127 Z3151 127),Z7009,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4296,Z7774,(R u79 Z556 79)⟩,⟨Z1659,(R Z5180 u120 120),Z1659,Z1659⟩,⟨(R u113 Z2527 113),Z6587,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3395,Z7129,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,Z7255,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4744,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1942 38),(R Z5376 u100 100),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2738 113),Z6792,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3831,Z7415,(R u1 Z213 1)⟩,⟨Z1089,Z4883,Z1089,Z1089⟩,⟨Z2136,(R (R Z5776 u100 100) u120 120),Z2136,Z2136⟩,⟨(R u26 Z2981 26),Z6907,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4116,Z7595,(R (R Z403 u80 80) u88 88)⟩,⟨(R (R (R u26 Z1309 26) u28 28) u30 30),(R Z5048 u120 120),(R (R (R u26 Z1309 26) u28 28) u30 30),(R (R (R u26 Z1309 26) u28 28) u30 30)⟩,⟨Z2331,Z6147,Z2331,Z2331⟩,⟨Z3209,Z7034,Z3209,Z3209⟩⟩,⟨⟨(R u92 Z605 92),Z4348,Z7802,(R u92 Z605 92)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5209 u84 84),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2543 49),Z6663,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3460,Z7148,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3684,Z7277,(R u65 Z63 65)⟩,⟨Z938,(R Z4769 u84 84),Z938,Z938⟩,⟨Z2013,(R Z5405 u120 120),Z2013,Z2013⟩,⟨(R (R Z2802 u102 102) u120 120),Z6817,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R u38 Z263 38),Z3876,Z7466,(R u38 Z263 38)⟩,⟨(R u94 Z1122 94),Z4919,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨(R u108 Z2166 108),Z5831,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3018,Z6936,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z452 65),Z4184,Z7629,(R u65 Z452 65)⟩,⟨(R u96 (R u92 Z1427 92) 96),(R Z5072 u84 84),(R u96 (R u92 Z1427 92) 96),(R u96 (R u92 Z1427 92) 96)⟩,⟨Z2358,Z6255,Z2358,Z2358⟩,⟨(R u63 Z3239 63),(R Z7054 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4492,Z7832,(R u79 Z657 79)⟩,⟨(R Z1813 u100 100),(R Z5257 u84 84),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2575 113),Z6722,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3506,Z7170,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3715,(R Z7312 u88 88),(R u65 Z118 65)⟩,⟨Z982,Z4793,Z982,Z982⟩,⟨Z2040,Z5488,Z2040,Z2040⟩,⟨Z2872,Z6862,Z2872,Z2872⟩⟩,⟨⟨(R u15 Z308 15),Z3986,(R Z7524 u88 88),(R u15 Z308 15)⟩,⟨(R (R Z1177 u88 88) u95 95),Z4944,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2182,Z5967,Z2182,Z2182⟩,⟨(R (R Z3094 u28 28) u44 44),Z6964,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨Z507,(R (R Z4243 u84 84) u120 120),Z7751,Z507⟩,⟨Z1493,Z5125,Z1493,Z1493⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6395 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3323,(R Z7087 u88 88),Z3323,Z3323⟩⟩,⟨⟨Z706,Z4624,Z706,Z706⟩,⟨(R Z1844 u44 44),(R (R Z5300 u84 84) u120 120),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2635 113),Z6742,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3540,Z7193,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,Z7220,(R u1 Z18 1)⟩,⟨(R u79 Z751 79),(R Z4724 u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1930 38),Z5346,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6770,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨Z172,Z3773,Z7394,Z172⟩,⟨Z1071,(R Z4839 u100 100),Z1071,Z1071⟩,⟨Z2112,Z5691,Z2112,Z2112⟩,⟨(R u113 Z2953 113),Z6892,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z374,Z4062,(R Z7553 u88 88),Z374⟩,⟨Z1235,(R Z5019 u100 100),Z1235,Z1235⟩,⟨(R u112 (R u108 Z2287 108) 112),Z6087,(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,⟨(R u127 Z3162 127),Z7014,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z586 u28 28),Z4306,Z7780,(R Z586 u28 28)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5192,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2531 113),Z6603,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3433,Z7134,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z35,Z3658,Z7262,Z35⟩,⟨Z887,Z4749,Z887,Z887⟩,⟨(R u38 Z1950 38),(R Z5381 u100 100),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u113 Z2745 113),(R Z6798 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3858,Z7445,(R u65 Z227 65)⟩,⟨(R Z1098 u30 30),(R Z4891 u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2144,(R Z5781 u100 100),Z2144,Z2144⟩,⟨Z2992,Z6911,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z411 1),Z4126,Z7601,(R u1 Z411 1)⟩,⟨Z1341,Z5056,Z1341,Z1341⟩,⟨Z2341,Z6167,Z2341,Z2341⟩,⟨(R u94 Z3213 94),Z7038,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z618,Z4366,Z7813,Z618⟩,⟨Z1765,(R Z5216 u84 84),Z1765,Z1765⟩,⟨(R u49 Z2547 49),Z6695,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3465,Z7152,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3692,Z7287,(R u65 Z67 65)⟩,⟨Z961,(R Z4776 u84 84),Z961,Z961⟩,⟨Z2022,Z5410,Z2022,Z2022⟩,⟨Z2806,Z6842,Z2806,Z2806⟩⟩,⟨⟨Z276,Z3880,Z7484,Z276⟩,⟨Z1133,(R Z4924 u84 84),Z1133,Z1133⟩,⟨Z2170,(R Z5844 u120 120),Z2170,Z2170⟩,⟨(R u63 Z3036 63),Z6943,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4194 u84 84),Z7734,(R u26 Z465 26)⟩,⟨(R Z1468 u30 30),(R Z5078 u100 100),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u38 Z2368 38),Z6311,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3253 127),Z7066,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z671,Z4508,Z7841,Z671⟩,⟨Z1819,(R (R Z5272 u84 84) u100 100),Z1819,Z1819⟩,⟨Z2594,Z6728,Z2594,Z2594⟩,⟨Z3519,(R Z7174 u88 88),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3721,(R Z7319 u88 88),(R u65 Z129 65)⟩,⟨(R Z991 u28 28),Z4798,(R Z991 u28 28),(R Z991 u28 28)⟩,⟨Z2049,(R Z5496 u120 120),Z2049,Z2049⟩,⟨Z2878,Z6868,Z2878,Z2878⟩⟩,⟨⟨(R u79 Z331 79),Z4004,(R Z7529 u88 88),(R u79 Z331 79)⟩,⟨Z1183,Z4950,Z1183,Z1183⟩,⟨(R Z2212 u44 44),Z6003,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3100 108),Z6992,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z511 u90 90),(R Z4252 u84 84),Z7756,(R Z511 u90 90)⟩,⟨(R u96 (R u94 Z1530 94) 96),Z5137,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R (R u112 (R (R Z2504 u80 80) u111 111) 112) u128 128),Z6435,(R (R u112 (R (R Z2504 u80 80) u111 111) 112) u128 128),(R (R u112 (R (R Z2504 u80 80) u111 111) 112) u128 128)⟩,⟨Z3327,(R Z7092 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u94 Z716 94),Z4644,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u38 Z1875 38),(R Z5305 u84 84),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z2652,Z6747,Z2652,Z2652⟩,⟨Z3563,Z7199,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3637,Z7225,(R u65 Z22 65)⟩,⟨(R u15 Z763 15),Z4733,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1934 38),(R Z5353 u100 100),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u49 Z2706 49),Z6778,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3799,(R Z7398 u88 88),(R (R Z190 u84 84) u100 100)⟩,⟨Z1076,(R Z4861 u100 100),Z1076,Z1076⟩,⟨Z2121,(R Z5761 u100 100),Z2121,Z2121⟩,⟨Z2961,Z6897,Z2961,Z2961⟩⟩,⟨⟨Z378,(R Z4084 u100 100),(R Z7562 u88 88),Z378⟩,⟨(R Z1283 u90 90),(R Z5033 u120 120),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2313,Z6103,Z2313,Z2313⟩,⟨Z3177,Z7019,Z3177,Z3177⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4318,Z7786,(R (R Z590 u28 28) u44 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5198 u84 84) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2535 113),Z6623,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3439,Z7138,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3665,Z7266,(R u1 Z39 1)⟩,⟨(R Z915 u90 90),Z4753,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1990,(R Z5394 u120 120),Z1990,Z1990⟩,⟨(R u38 Z2767 38),(R Z6804 u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u65 Z238 65),Z3862,Z7453,(R u65 Z238 65)⟩,⟨Z1108,(R Z4901 u120 120),Z1108,Z1108⟩,⟨Z2154,(R Z5788 u100 100),Z2154,Z2154⟩,⟨Z3005,Z6916,Z3005,Z3005⟩⟩,⟨⟨(R u65 Z434 65),Z4140,Z7611,(R u65 Z434 65)⟩,⟨(R Z1366 u28 28),(R Z5061 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2345 u111 111),Z6199,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u94 Z3223 94),Z7044,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u15 Z633 15),Z4440,Z7817,(R u15 Z633 15)⟩,⟨Z1785,(R (R Z5237 u84 84) u100 100),Z1785,Z1785⟩,⟨(R u49 Z2551 49),Z6711,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3491,Z7157,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3699,Z7291,(R u65 Z71 65)⟩,⟨(R Z967 u84 84),(R Z4782 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2028 u111 111),Z5436,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u127 Z2846 127),Z6847,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z294,Z3886,Z7488,Z294⟩,⟨Z1151,(R Z4930 u84 84),Z1151,Z1151⟩,⟨(R u108 Z2174 108),(R Z5854 u120 120),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3056 127),(R Z6949 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4208 u84 84),Z7739,(R u26 Z475 26)⟩,⟨(R u94 Z1478 94),(R Z5085 u120 120),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u112 Z2378 112),Z6347,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u63 Z3265 63),Z7074,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z693,(R Z4562 u100 100),Z7851,Z693⟩,⟨Z1825,(R (R Z5289 u84 84) u120 120),Z1825,Z1825⟩,⟨(R u49 Z2610 49),Z6732,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3527,Z7181,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z146,Z3735,Z7354,Z146⟩,⟨Z1025,Z4806,Z1025,Z1025⟩,⟨Z2083,(R (R Z5614 u100 100) u120 120),Z2083,Z2083⟩,⟨Z2883,Z6878,Z2883,Z2883⟩⟩,⟨⟨(R u79 Z341 79),Z4024,(R Z7536 u88 88),(R u79 Z341 79)⟩,⟨Z1189,(R Z4981 u100 100),Z1189,Z1189⟩,⟨(R u108 Z2219 108),Z6023,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 Z3111 108),Z6997,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z531 15),Z4264,Z7764,(R u15 Z531 15)⟩,⟨(R u96 (R u94 Z1540 94) 96),(R (R Z5154 u100 100) u120 120),(R u96 (R u94 Z1540 94) 96),(R u96 (R u94 Z1540 94) 96)⟩,⟨(R u49 Z2514 49),Z6547,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3353,Z7098,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z727 15),(R Z4664 u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1911,(R Z5312 u84 84),Z1911,Z1911⟩,⟨Z2664,Z6751,Z2664,Z2664⟩,⟨Z3572,(R Z7205 u88 88),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3644,Z7250,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4738,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1938 38),Z5361,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u113 Z2727 113),Z6785,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z194,Z3827,(R Z7404 u88 88),Z194⟩,⟨Z1082,(R Z4866 u100 100),Z1082,Z1082⟩,⟨Z2131,(R (R Z5771 u100 100) u120 120),Z2131,Z2131⟩,⟨(R u26 Z2969 26),Z6901,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨Z386,Z4098,(R Z7566 u88 88),Z386⟩,⟨(R u26 Z1296 26),(R Z5039 u120 120),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2327,Z6131,Z2327,Z2327⟩,⟨(R Z3200 u30 30),Z7026,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u108 Z595 108),Z4340,Z7795,(R u108 Z595 108)⟩,⟨(R u38 Z1730 38),(R Z5203 u84 84),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2539 113),Z6643,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3454,Z7143,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3677,Z7272,(R u1 Z43 1)⟩,⟨Z925,Z4761,Z925,Z925⟩,⟨Z2006,Z5398,Z2006,Z2006⟩,⟨Z2788,Z6812,Z2788,Z2788⟩⟩,⟨⟨(R u38 Z257 38),Z3868,Z7461,(R u38 Z257 38)⟩,⟨Z1112,Z4909,Z1112,Z1112⟩,⟨(R Z2162 u44 44),Z5823,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z3014 u90 90),Z6929,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u65 Z446 65),Z4164,Z7620,(R u65 Z446 65)⟩,⟨(R u92 Z1375 92),(R Z5067 u84 84),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2354,Z6219,Z2354,Z2354⟩,⟨(R u63 Z3234 63),Z7049,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4468,Z7828,(R u79 Z646 79)⟩,⟨Z1789,(R (R Z5248 u84 84) u100 100),Z1789,Z1789⟩,⟨(R u113 Z2571 113),Z6716,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3498,Z7162,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3706,Z7305,(R u1 Z104 1)⟩,⟨Z974,Z4787,Z974,Z974⟩,⟨(R u38 Z2033 38),(R Z5466 u100 100),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z2852 127),Z6854,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z298 u102 102),Z3976,(R Z7499 u88 88),(R Z298 u102 102)⟩,⟨Z1168,(R Z4936 u84 84),Z1168,Z1168⟩,⟨(R u108 Z2178 108),(R Z5872 u120 120),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3068,(R Z6955 u88 88),Z3068,Z3068⟩⟩,⟨⟨Z492,(R Z4224 u84 84),Z7745,Z492⟩,⟨(R u94 Z1482 94),Z5095,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u112 Z2386 112),(R Z6375 u88 88),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3318,Z7081,Z3318,Z3318⟩⟩,⟨⟨(R Z697 u30 30),(R (R Z4577 u100 100) u120 120),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1834,(R Z5293 u84 84),Z1834,Z1834⟩,⟨(R u113 Z2624 113),Z6738,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3534,Z7187,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z159,Z3745,Z7367,Z159⟩,⟨Z1032,Z4812,Z1032,Z1032⟩,⟨Z2096,(R Z5650 u120 120),Z2096,Z2096⟩,⟨(R u49 Z2920 49),Z6882,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z349,(R Z4040 u120 120),(R Z7542 u88 88),Z349⟩,⟨Z1198,Z4995,Z1198,Z1198⟩,⟨(R Z2241 u111 111),Z6035,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3124,Z7002,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z545 79),(R Z4276 u100 100),Z7768,(R u79 Z545 79)⟩,⟨(R u94 (R Z1551 u90 90) 94),(R Z5169 u120 120),(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨(R u49 Z2522 49),Z6567,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3378,Z7104,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z731 15),(R Z4684 u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1920 u102 102),Z5319,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2668,Z6757,Z2668,Z2668⟩,⟨Z3578,(R Z7209 u88 88),Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3594,Z7217,(R u1 Z8 1)⟩,⟨(R u15 Z741 15),Z4704,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z1927 38),Z5326,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R (R Z2694 u100 100) u120 120),(R Z6765 u88 88),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩⟩,⟨⟨Z164,Z3765,Z7376,Z164⟩,⟨Z1057,Z4832,Z1057,Z1057⟩,⟨Z2108,(R Z5671 u100 100),Z2108,Z2108⟩,⟨(R u113 Z2946 113),(R Z6887 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z366,(R Z4054 u84 84),(R Z7549 u88 88),Z366⟩,⟨(R Z1206 u32 32),(R Z5015 u100 100),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u112 (R u108 Z2275 108) 112),Z6071,(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,⟨(R u127 Z3152 127),Z7010,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4302 u120 120),Z7776,(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5181,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2528 113),Z6591,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3397,Z7130,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3652,Z7256,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4745,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1943 38),(R Z5377 u100 100),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2739 113),(R Z6793 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3832,Z7421,(R u65 Z221 65)⟩,⟨Z1092,Z4884,Z1092,Z1092⟩,⟨Z2141,(R Z5777 u100 100),Z2141,Z2141⟩,⟨(R u26 Z2983 26),Z6908,(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4120,Z7596,(R (R Z404 u80 80) u88 88)⟩,⟨(R (R (R u26 Z1310 26) u28 28) u30 30),Z5049,(R (R (R u26 Z1310 26) u28 28) u30 30),(R (R (R u26 Z1310 26) u28 28) u30 30)⟩,⟨Z2338,Z6155,Z2338,Z2338⟩,⟨(R u94 Z3210 94),Z7035,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4357 u120 120),Z7804,(R u108 Z606 108)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5210 u84 84),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2544 49),Z6667,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3462,Z7149,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3686,Z7279,(R u65 Z64 65)⟩,⟨Z940,(R Z4771 u84 84),Z940,Z940⟩,⟨Z2015,Z5406,Z2015,Z2015⟩,⟨(R (R Z2803 u102 102) u120 120),Z6839,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R u38 Z267 38),Z3877,Z7467,(R u38 Z267 38)⟩,⟨(R Z1125 u88 88),Z4920,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2167,(R Z5835 u120 120),Z2167,Z2167⟩,⟨(R u63 Z3024 63),Z6937,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z455,Z4188,Z7630,Z455⟩,⟨(R u96 (R u92 Z1439 92) 96),Z5073,(R u96 (R u92 Z1439 92) 96),(R u96 (R u92 Z1439 92) 96)⟩,⟨(R u38 Z2365 38),Z6267,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3241 63),Z7055,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4496,Z7837,(R u79 Z659 79)⟩,⟨(R Z1814 u100 100),(R (R Z5269 u84 84) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2576 113),Z6723,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3508,Z7171,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,(R Z7313 u88 88),(R u65 Z126 65)⟩,⟨Z983,Z4794,Z983,Z983⟩,⟨(R u38 Z2042 38),(R Z5491 u120 120),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2874,Z6863,Z2874,Z2874⟩⟩,⟨⟨(R u15 Z309 15),Z3988,(R Z7525 u88 88),(R u15 Z309 15)⟩,⟨(R (R Z1179 u88 88) u95 95),Z4945,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2187,Z5991,Z2187,Z2187⟩,⟨(R (R Z3095 u28 28) u44 44),Z6968,(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R Z508 u90 90),(R (R Z4244 u84 84) u120 120),Z7752,(R Z508 u90 90)⟩,⟨(R Z1499 u95 95),Z5126,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6399 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3324,(R Z7088 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u94 Z707 94),Z4628,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1871,(R Z5301 u84 84),Z1871,Z1871⟩,⟨(R u113 Z2636 113),Z6744,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3545,Z7194,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,Z7221,(R u65 Z19 65)⟩,⟨(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R Z4726 u120 120),(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111)⟩,⟨(R u38 Z1931 38),(R Z5349 u120 120),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R (R Z2698 u84 84) u100 100) u120 120),Z6772,(R (R (R Z2698 u84 84) u100 100) u120 120),(R (R (R Z2698 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z178,Z3774,Z7395,Z178⟩,⟨Z1072,Z4842,Z1072,Z1072⟩,⟨Z2113,Z5696,Z2113,Z2113⟩,⟨(R u113 Z2955 113),Z6893,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z375,Z4064,(R Z7555 u88 88),Z375⟩,⟨(R u26 Z1236 26),(R Z5020 u100 100),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6091,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R u127 Z3164 127),Z7015,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4308,Z7781,(R Z587 u44 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5193 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2532 113),Z6607,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3434,Z7135,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3660,Z7263,(R u1 Z36 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z4750,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1977,Z5390,Z1977,Z1977⟩,⟨Z2753,(R Z6799 u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z232 65),Z3859,Z7446,(R u65 Z232 65)⟩,⟨(R Z1101 u30 30),Z4892,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2145,(R Z5782 u100 100),Z2145,Z2145⟩,⟨Z2994,Z6913,Z2994,Z2994⟩⟩,⟨⟨(R u1 Z414 1),Z4128,Z7604,(R u1 Z414 1)⟩,⟨(R Z1362 u28 28),(R Z5057 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2342 u111 111),Z6175,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3220,(R Z7039 u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z621 15),Z4368,Z7814,(R u15 Z621 15)⟩,⟨Z1770,(R (R Z5219 u84 84) u120 120),Z1770,Z1770⟩,⟨(R u49 Z2548 49),Z6699,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3467,Z7154,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3694,Z7288,(R u65 Z68 65)⟩,⟨(R Z964 u84 84),(R Z4777 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2024 u111 111),(R Z5415 u120 120),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u63 Z2814 63),Z6844,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z284,Z3881,Z7485,Z284⟩,⟨Z1141,(R Z4925 u84 84),Z1141,Z1141⟩,⟨Z2171,(R Z5850 u120 120),Z2171,Z2171⟩,⟨(R u63 Z3037 63),Z6944,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4202 u84 84),Z7735,(R u26 Z471 26)⟩,⟨(R Z1469 u30 30),Z5080,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2371 u48 48),Z6323,(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨(R u127 Z3254 127),Z7067,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z680,Z4512,Z7842,Z680⟩,⟨Z1821,(R (R (R Z5274 u84 84) u100 100) u120 120),Z1821,Z1821⟩,⟨(R u49 Z2597 49),Z6729,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3521,Z7175,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3722,Z7329,(R u65 Z130 65)⟩,⟨(R Z992 u28 28),Z4800,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z2055 u48 48),(R Z5506 u120 120),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2880,Z6870,Z2880,Z2880⟩⟩,⟨⟨(R u79 Z334 79),(R Z4012 u100 100),(R Z7530 u88 88),(R u79 Z334 79)⟩,⟨Z1185,Z4959,Z1185,Z1185⟩,⟨(R Z2214 u44 44),Z6007,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u92 Z3101 92),Z6993,(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨Z512,Z4254,Z7757,Z512⟩,⟨(R u94 Z1534 94),(R Z5150 u100 100),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u49 Z2509 49),Z6535,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3328,(R Z7093 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u94 Z717 94),Z4648,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u38 Z1879 38),(R Z5306 u84 84),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2656,Z6748,Z2656,Z2656⟩,⟨Z3564,Z7200,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,Z7226,(R u65 Z23 65)⟩,⟨Z811,(R Z4734 u84 84),Z811,Z811⟩,⟨(R u38 Z1935 38),Z5356,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u49 Z2707 49),(R Z6779 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3800,(R Z7401 u88 88),(R (R Z191 u84 84) u100 100)⟩,⟨Z1077,(R Z4862 u100 100),Z1077,Z1077⟩,⟨Z2125,(R Z5762 u100 100),Z2125,Z2125⟩,⟨Z2965,Z6898,Z2965,Z2965⟩⟩,⟨⟨Z379,Z4092,(R Z7563 u88 88),Z379⟩,⟨(R Z1285 u90 90),Z5034,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2318,Z6107,Z2318,Z2318⟩,⟨Z3194,Z7020,Z3194,Z3194⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4322,Z7791,(R (R Z591 u28 28) u44 44)⟩,⟨Z1712,(R Z5200 u84 84),Z1712,Z1712⟩,⟨(R u113 Z2536 113),Z6627,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3445,Z7139,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3668,Z7268,(R u1 Z40 1)⟩,⟨Z917,Z4755,Z917,Z917⟩,⟨Z2001,Z5395,Z2001,Z2001⟩,⟨Z2768,(R Z6805 u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z239 65),Z3863,Z7458,(R u65 Z239 65)⟩,⟨Z1109,(R Z4902 u120 120),Z1109,Z1109⟩,⟨Z2155,Z5817,Z2155,Z2155⟩,⟨Z3008,(R Z6918 u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u65 Z437 65),Z4144,Z7612,(R u65 Z437 65)⟩,⟨(R u92 Z1369 92),(R (R Z5063 u84 84) u100 100),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R Z2347 u111 111),Z6203,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R Z3224 u128 128),Z7045,(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨(R u15 Z634 15),Z4444,Z7820,(R u15 Z634 15)⟩,⟨Z1786,(R Z5240 u84 84),Z1786,Z1786⟩,⟨(R u113 Z2568 113),Z6713,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3493,Z7159,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z88,Z3701,Z7292,Z88⟩,⟨Z969,(R Z4783 u84 84),Z969,Z969⟩,⟨(R Z2029 u111 111),(R Z5440 u120 120),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u127 Z2847 127),Z6849,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z295 u102 102),(R Z3907 u84 84),(R Z7491 u88 88),(R Z295 u102 102)⟩,⟨Z1153,(R Z4931 u84 84),Z1153,Z1153⟩,⟨(R u108 Z2175 108),(R Z5860 u120 120),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3061 127),(R Z6950 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u26 Z476 26),(R (R Z4214 u84 84) u100 100),Z7740,(R u26 Z476 26)⟩,⟨(R u94 Z1479 94),Z5086,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2380,(R Z6363 u88 88),Z2380,Z2380⟩,⟨(R u63 Z3266 63),Z7078,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4564 u100 100),Z7852,(R Z694 u30 30)⟩,⟨Z1828,(R Z5290 u84 84),Z1828,Z1828⟩,⟨(R u113 Z2621 113),Z6733,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3528,Z7184,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z150,Z3737,Z7355,Z150⟩,⟨Z1026,Z4807,Z1026,Z1026⟩,⟨Z2084,(R Z5616 u100 100),Z2084,Z2084⟩,⟨Z2884,Z6879,Z2884,Z2884⟩⟩,⟨⟨(R u79 Z343 79),Z4028,(R Z7537 u88 88),(R u79 Z343 79)⟩,⟨Z1192,Z4984,Z1192,Z1192⟩,⟨(R u108 Z2223 108),Z6025,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u92 Z3112 92),Z6998,(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨(R u79 Z539 79),Z4266,Z7765,(R u79 Z539 79)⟩,⟨(R u96 (R u94 Z1541 94) 96),(R Z5155 u100 100),(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨(R u49 Z2515 49),Z6555,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3357,Z7100,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z728 15),Z4668,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1912,Z5314,Z1912,Z1912⟩,⟨Z2665,Z6754,Z2665,Z2665⟩,⟨Z3574,(R Z7206 u88 88),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3645,Z7251,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4739,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1939 38),Z5362,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u113 Z2731 113),Z6786,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3828,(R Z7408 u88 88),(R u1 Z200 1)⟩,⟨Z1083,(R Z4867 u100 100),Z1083,Z1083⟩,⟨Z2133,(R Z5772 u100 100),Z2133,Z2133⟩,⟨Z2977,Z6902,Z2977,Z2977⟩⟩,⟨⟨Z392,Z4100,Z7590,Z392⟩,⟨(R u26 Z1297 26),Z5040,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2328,Z6135,Z2328,Z2328⟩,⟨(R Z3201 u30 30),Z7031,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u92 Z599 92),Z4342,Z7796,(R u92 Z599 92)⟩,⟨Z1736,(R (R Z5205 u84 84) u120 120),Z1736,Z1736⟩,⟨(R u113 Z2540 113),Z6647,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3455,Z7144,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3680,Z7274,(R u1 Z44 1)⟩,⟨Z926,(R Z4765 u120 120),Z926,Z926⟩,⟨Z2007,(R Z5400 u120 120),Z2007,Z2007⟩,⟨Z2797,Z6814,Z2797,Z2797⟩⟩,⟨⟨Z259,Z3873,Z7462,Z259⟩,⟨(R u94 Z1119 94),(R Z4911 u100 100),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u108 Z2163 108),Z5826,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R Z3015 u90 90),Z6930,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u65 Z447 65),Z4168,Z7622,(R u65 Z447 65)⟩,⟨(R u92 Z1376 92),(R Z5068 u84 84),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2355,Z6223,Z2355,Z2355⟩,⟨(R u63 Z3235 63),Z7050,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4476 u100 100),Z7829,(R u79 Z647 79)⟩,⟨Z1791,(R Z5251 u84 84),Z1791,Z1791⟩,⟨(R u113 Z2572 113),(R Z6717 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3500,Z7167,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3707,(R Z7307 u88 88),(R u65 Z115 65)⟩,⟨Z976,(R Z4789 u100 100),Z976,Z976⟩,⟨(R u38 Z2034 38),(R (R Z5470 u100 100) u120 120),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R Z2855 u120 120),Z6855,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R Z299 u102 102),Z3980,(R Z7500 u88 88),(R Z299 u102 102)⟩,⟨Z1171,Z4937,Z1171,Z1171⟩,⟨Z2179,Z5955,Z2179,Z2179⟩,⟨Z3071,(R Z6956 u88 88),Z3071,Z3071⟩⟩,⟨⟨Z496,(R Z4228 u84 84),Z7746,Z496⟩,⟨(R u94 Z1483 94),(R Z5099 u120 120),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u112 Z2387 112),(R Z6379 u88 88),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3319,(R Z7082 u88 88),Z3319,Z3319⟩⟩,⟨⟨Z702,(R (R Z4580 u100 100) u120 120),Z702,Z702⟩,⟨Z1837,(R (R Z5295 u84 84) u120 120),Z1837,Z1837⟩,⟨(R u113 Z2632 113),Z6739,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3536,(R Z7188 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z160,Z3746,Z7368,Z160⟩,⟨Z1046,Z4826,Z1046,Z1046⟩,⟨Z2099,(R Z5651 u120 120),Z2099,Z2099⟩,⟨(R u49 Z2921 49),Z6883,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z353,Z4042,(R Z7544 u88 88),Z353⟩,⟨Z1201,(R Z4999 u120 120),Z1201,Z1201⟩,⟨(R u112 (R u108 Z2269 108) 112),Z6039,(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨(R u63 Z3127 63),Z7006,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4284,Z7769,(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5175 u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2524 49),Z6571,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3380,Z7105,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z732 15),Z4688,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1922 u102 102),Z5320,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2670,Z6760,Z2670,Z2670⟩,⟨Z3579,(R Z7211 u88 88),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3595,Z7218,(R u1 Z9 1)⟩,⟨(R u79 Z747 79),Z4708,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1928 38),(R Z5342 u100 100),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R (R Z2695 u84 84) u120 120),Z6766,(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩⟩,⟨⟨Z165,Z3767,Z7380,Z165⟩,⟨Z1063,(R Z4835 u120 120),Z1063,Z1063⟩,⟨Z2109,Z5682,Z2109,Z2109⟩,⟨(R u113 Z2947 113),Z6888,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z369,Z4058,(R Z7550 u88 88),Z369⟩,⟨(R Z1207 u32 32),(R Z5016 u100 100),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u112 (R u108 Z2280 108) 112),Z6075,(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨(R u127 Z3153 127),Z7012,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z562,(R Z4303 u120 120),Z7778,Z562⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5190 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2529 113),Z6595,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3399,Z7131,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3654,Z7257,(R u65 Z32 65)⟩,⟨Z864,Z4746,Z864,Z864⟩,⟨(R u38 Z1944 38),(R (R Z5379 u100 100) u120 120),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2743 113),(R Z6796 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3848,Z7422,(R u65 Z225 65)⟩,⟨Z1095,(R Z4886 u120 120),Z1095,Z1095⟩,⟨Z2142,(R Z5778 u100 100),Z2142,Z2142⟩,⟨(R u26 Z2984 26),Z6909,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z4122 u84 84),Z7597,(R (R Z405 u80 80) u88 88)⟩,⟨(R (R (R u26 Z1311 26) u28 28) u30 30),(R Z5054 u120 120),(R (R (R u26 Z1311 26) u28 28) u30 30),(R (R (R u26 Z1311 26) u28 28) u30 30)⟩,⟨Z2339,Z6159,Z2339,Z2339⟩,⟨Z3211,Z7036,Z3211,Z3211⟩⟩,⟨⟨(R u108 (R u92 Z607 92) 108),Z4362,Z7807,(R u108 (R u92 Z607 92) 108)⟩,⟨(R Z1762 u100 100),(R (R Z5212 u84 84) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2545 49),Z6671,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3463,Z7150,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3690,Z7281,(R u65 Z65 65)⟩,⟨Z941,(R Z4772 u84 84),Z941,Z941⟩,⟨Z2016,Z5407,Z2016,Z2016⟩,⟨(R Z2804 u102 102),Z6840,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z268,Z3878,Z7471,Z268⟩,⟨Z1129,(R Z4921 u84 84),Z1129,Z1129⟩,⟨Z2168,(R Z5836 u120 120),Z2168,Z2168⟩,⟨(R u63 Z3025 63),Z6938,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z459,(R Z4190 u84 84),Z7631,Z459⟩,⟨(R u92 (R (R Z1444 u84 84) u90 90) 92),Z5075,(R u92 (R (R Z1444 u84 84) u90 90) 92),(R u92 (R (R Z1444 u84 84) u90 90) 92)⟩,⟨(R u38 Z2366 38),Z6283,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3242 63),Z7064,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4502 u120 120),Z7838,(R u79 Z660 79)⟩,⟨(R Z1815 u100 100),(R (R Z5270 u84 84) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2577 113),Z6724,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3510,Z7172,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3718,(R Z7317 u88 88),(R u65 Z127 65)⟩,⟨Z986,(R Z4796 u120 120),Z986,Z986⟩,⟨(R u38 Z2043 38),Z5492,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2875,Z6866,Z2875,Z2875⟩⟩,⟨⟨(R u15 Z320 15),Z3992,(R Z7527 u88 88),(R u15 Z320 15)⟩,⟨(R (R Z1180 u88 88) u95 95),Z4946,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2189,Z5995,Z2189,Z2189⟩,⟨(R (R Z3096 u28 28) u44 44),Z6969,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R Z509 u90 90),(R Z4246 u84 84),Z7753,(R Z509 u90 90)⟩,⟨(R u96 (R u94 Z1528 94) 96),Z5131,(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6411,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3325,(R Z7089 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u94 Z714 94),Z4632,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u38 Z1873 38),(R Z5302 u84 84),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2645,Z6745,Z2645,Z2645⟩,⟨Z3546,Z7195,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,Z7223,(R u65 Z20 65)⟩,⟨(R u15 Z759 15),(R Z4728 u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1932 38),Z5350,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R (R (R Z2699 u84 84) u100 100) u120 120),Z6776,(R (R (R Z2699 u84 84) u100 100) u120 120),(R (R (R Z2699 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R Z188 u84 84),Z3793,Z7396,(R Z188 u84 84)⟩,⟨Z1074,(R Z4846 u120 120),Z1074,Z1074⟩,⟨Z2115,(R Z5705 u120 120),Z2115,Z2115⟩,⟨(R u113 Z2956 113),Z6894,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z376,Z4072,(R Z7556 u88 88),Z376⟩,⟨(R u26 Z1239 26),Z5029,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2295,Z6095,Z2295,Z2295⟩,⟨(R u127 Z3166 127),Z7016,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4310,Z7783,(R (R Z588 u28 28) u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5195 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2533 113),Z6615,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3436,Z7136,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3661,Z7264,(R u1 Z37 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4751 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1978,Z5391,Z1978,Z1978⟩,⟨(R u38 Z2756 38),(R Z6802 u88 88),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u65 Z233 65),Z3860,Z7450,(R u65 Z233 65)⟩,⟨(R Z1102 u30 30),Z4893,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2146,(R (R Z5786 u100 100) u120 120),Z2146,Z2146⟩,⟨Z2997,Z6914,Z2997,Z2997⟩⟩,⟨⟨(R u1 Z415 1),Z4130,Z7606,(R u1 Z415 1)⟩,⟨(R Z1363 u28 28),(R Z5058 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2343 u111 111),(R Z6179 u88 88),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u94 Z3221 94),Z7040,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u15 Z622 15),Z4424,Z7815,(R u15 Z622 15)⟩,⟨Z1782,(R Z5220 u84 84),Z1782,Z1782⟩,⟨(R u49 Z2549 49),Z6703,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3488,Z7155,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3696,Z7289,(R u65 Z69 65)⟩,⟨(R Z965 u84 84),(R Z4778 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2025 u111 111),(R Z5416 u120 120),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u63 Z2815 63),Z6845,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z285,Z3882,Z7486,Z285⟩,⟨Z1142,(R (R Z4927 u84 84) u100 100),Z1142,Z1142⟩,⟨Z2172,(R Z5851 u120 120),Z2172,Z2172⟩,⟨(R u127 Z3049 127),Z6945,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z472,(R Z4204 u84 84),Z7737,Z472⟩,⟨(R Z1470 u30 30),Z5081,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u112 Z2375 112),Z6327,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u127 Z3257 127),(R Z7068 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z689,(R Z4560 u100 100),Z7849,Z689⟩,⟨Z1822,(R (R Z5275 u84 84) u100 100),Z1822,Z1822⟩,⟨(R u49 Z2598 49),Z6730,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3524,Z7178,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z139,Z3724,Z7331,Z139⟩,⟨(R Z996 u28 28),Z4801,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u112 Z2065 112),(R Z5507 u120 120),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2881,Z6871,Z2881,Z2881⟩⟩,⟨⟨(R u79 Z335 79),Z4020,(R Z7532 u88 88),(R u79 Z335 79)⟩,⟨Z1186,(R Z4963 u120 120),Z1186,Z1186⟩,⟨(R u108 Z2217 108),Z6015,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3105 108),Z6994,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z518 15),Z4256,Z7758,(R u15 Z518 15)⟩,⟨(R u94 Z1535 94),(R Z5151 u100 100),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u49 Z2510 49),Z6539,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3351,(R Z7094 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R Z719 u80 80),Z4652,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1886,(R (R Z5310 u84 84) u120 120),Z1886,Z1886⟩,⟨Z2657,Z6749,Z2657,Z2657⟩,⟨Z3566,Z7201,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,Z7248,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4735,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1936 38),Z5357,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u49 Z2713 49),Z6783,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3823,(R Z7402 u88 88),(R (R Z192 u84 84) u100 100)⟩,⟨Z1079,(R Z4863 u100 100),Z1079,Z1079⟩,⟨Z2128,(R Z5768 u100 100),Z2128,Z2128⟩,⟨Z2966,Z6899,Z2966,Z2966⟩⟩,⟨⟨Z380,Z4095,(R Z7564 u88 88),Z380⟩,⟨(R Z1286 u90 90),Z5036,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2319,(R Z6115 u88 88),Z2319,Z2319⟩,⟨Z3198,Z7021,Z3198,Z3198⟩⟩,⟨⟨Z593,Z4324,Z7793,Z593⟩,⟨(R u38 Z1723 38),(R Z5201 u84 84),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2537 113),Z6631,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3451,Z7141,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3670,Z7269,(R u1 Z41 1)⟩,⟨Z922,Z4756,Z922,Z922⟩,⟨Z2002,Z5396,Z2002,Z2002⟩,⟨(R u38 Z2769 38),Z6808,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨Z247,Z3864,Z7459,Z247⟩,⟨(R u94 Z1110 94),(R Z4904 u84 84),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2156,Z5818,Z2156,Z2156⟩,⟨Z3012,Z6922,Z3012,Z3012⟩⟩,⟨⟨(R u65 Z440 65),(R Z4152 u100 100),Z7617,(R u65 Z440 65)⟩,⟨(R u92 Z1370 92),(R Z5065 u84 84),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2348,Z6207,Z2348,Z2348⟩,⟨(R u63 Z3232 63),Z7046,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z643,Z4448,Z7821,Z643⟩,⟨Z1787,(R (R Z5244 u84 84) u120 120),Z1787,Z1787⟩,⟨(R u113 Z2569 113),Z6714,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3495,Z7160,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3703,(R Z7293 u88 88),(R u1 Z91 1)⟩,⟨Z971,Z4784,Z971,Z971⟩,⟨Z2030,Z5447,Z2030,Z2030⟩,⟨(R u127 Z2849 127),Z6850,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z296 u102 102),Z3915,(R Z7494 u88 88),(R Z296 u102 102)⟩,⟨Z1154,(R (R Z4934 u84 84) u120 120),Z1154,Z1154⟩,⟨(R u108 Z2176 108),(R Z5861 u120 120),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3062 127),(R Z6951 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4215 u84 84) u100 100),Z7741,(R u26 Z478 26)⟩,⟨(R u94 Z1480 94),Z5087,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2381,(R Z6367 u88 88),Z2381,Z2381⟩,⟨(R u63 Z3269 63),Z7079,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4568 u100 100),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1830,(R Z5291 u84 84),Z1830,Z1830⟩,⟨(R u113 Z2622 113),(R Z6734 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3530,Z7185,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z156,Z3739,Z7359,Z156⟩,⟨Z1027,(R Z4810 u120 120),Z1027,Z1027⟩,⟨Z2086,(R Z5635 u120 120),Z2086,Z2086⟩,⟨Z2885,Z6880,Z2885,Z2885⟩⟩,⟨⟨(R u79 Z344 79),Z4032,(R Z7538 u88 88),(R u79 Z344 79)⟩,⟨Z1194,(R Z4988 u120 120),Z1194,Z1194⟩,⟨(R u108 Z2224 108),Z6027,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 (R u92 Z3113 92) 108),Z6999,(R u108 (R u92 Z3113 92) 108),(R u108 (R u92 Z3113 92) 108)⟩⟩,⟨⟨(R u79 Z543 79),Z4268,Z7766,(R u79 Z543 79)⟩,⟨(R u96 (R u94 Z1542 94) 96),(R Z5156 u100 100),(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u49 Z2518 49),Z6559,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3359,Z7101,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z729 15),Z4672,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R Z1918 u102 102),Z5315,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2666,Z6755,Z2666,Z2666⟩,⟨Z3575,(R Z7207 u88 88),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3647,Z7253,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4741 u100 100),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1940 38),(R Z5374 u100 100),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u113 Z2732 113),Z6790,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3829,(R Z7409 u88 88),(R u1 Z201 1)⟩,⟨Z1086,(R Z4880 u120 120),Z1086,Z1086⟩,⟨Z2134,(R Z5773 u100 100),Z2134,Z2134⟩,⟨(R u26 Z2978 26),(R Z6903 u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4104,Z7593,(R (R Z400 u80 80) u88 88)⟩,⟨(R u26 Z1298 26),Z5041,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2329,Z6139,Z2329,Z2329⟩,⟨(R Z3203 u30 30),Z7032,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u108 Z600 108),Z4344,Z7800,(R u108 Z600 108)⟩,⟨Z1758,(R Z5206 u84 84),Z1758,Z1758⟩,⟨Z2541,Z6651,Z2541,Z2541⟩,⟨Z3456,Z7145,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3682,Z7275,(R u1 Z45 1)⟩,⟨Z927,Z4766,Z927,Z927⟩,⟨Z2009,Z5401,Z2009,Z2009⟩,⟨(R (R Z2800 u102 102) u120 120),Z6815,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z261,Z3874,Z7464,Z261⟩,⟨(R u94 Z1120 94),Z4914,(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨(R u108 Z2164 108),Z5827,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3016 u90 90),Z6931,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u65 Z449 65),Z4172,Z7627,(R u65 Z449 65)⟩,⟨(R Z1393 u95 95),(R (R Z5070 u84 84) u120 120),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u38 Z2356 38),Z6227,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3237 63),Z7051,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4484,Z7830,(R u79 Z648 79)⟩,⟨Z1808,(R (R Z5255 u84 84) u120 120),Z1808,Z1808⟩,⟨(R u113 Z2573 113),Z6718,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3501,Z7168,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3708,(R Z7310 u88 88),(R u65 Z116 65)⟩,⟨Z977,Z4791,Z977,Z977⟩,⟨Z2036,(R Z5471 u100 100),Z2036,Z2036⟩,⟨Z2860,Z6860,Z2860,Z2860⟩⟩,⟨⟨Z300,(R Z3982 u84 84),(R Z7522 u88 88),Z300⟩,⟨Z1174,Z4939,Z1174,Z1174⟩,⟨Z2180,Z5959,Z2180,Z2180⟩,⟨(R Z3092 u44 44),(R Z6957 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z503,(R Z4232 u84 84),Z7747,Z503⟩,⟨Z1490,Z5100,Z1490,Z1490⟩,⟨(R u112 Z2390 112),(R Z6387 u88 88),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3320,(R Z7085 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u94 Z703 94),(R Z4584 u100 100),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R Z1840 u44 44),(R Z5296 u84 84),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2633 113),Z6740,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3538,Z7189,Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z161,Z3747,Z7369,Z161⟩,⟨Z1048,(R Z4828 u100 100),Z1048,Z1048⟩,⟨Z2104,(R Z5665 u100 100),Z2104,Z2104⟩,⟨(R u49 Z2932 49),Z6884,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z356,Z4044,(R Z7545 u88 88),Z356⟩,⟨(R Z1203 u32 32),Z5000,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u108 Z2271 108),(R Z6047 u88 88),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u63 Z3128 63),Z7007,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4288,Z7770,(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5176,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2525 113),Z6575,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3392,Z7106,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z734 15),Z4692,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1923,Z5321,Z1923,Z1923⟩,⟨Z2671,Z6761,Z2671,Z2671⟩,⟨Z3589,(R Z7212 u88 88),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3596,Z7219,(R u1 Z12 1)⟩,⟨(R u79 Z748 79),(R Z4722 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1929 38),Z5345,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R (R (R Z2696 u84 84) u100 100) u120 120),Z6769,(R (R (R Z2696 u84 84) u100 100) u120 120),(R (R (R Z2696 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z167,Z3769,Z7381,Z167⟩,⟨Z1070,Z4836,Z1070,Z1070⟩,⟨Z2110,(R Z5690 u120 120),Z2110,Z2110⟩,⟨(R u113 Z2952 113),Z6891,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z372,Z4060,(R Z7551 u88 88),Z372⟩,⟨(R Z1208 u32 32),(R (R Z5018 u100 100) u120 120),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u112 (R u108 Z2281 108) 112),Z6079,(R u112 (R u108 Z2281 108) 112),(R u112 (R u108 Z2281 108) 112)⟩,⟨(R u127 Z3154 127),Z7013,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z565,(R Z4304 u120 120),Z7779,Z565⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5191 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2530 113),Z6599,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3432,Z7133,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3656,Z7258,(R u65 Z34 65)⟩,⟨(R u26 Z875 26),(R Z4748 u120 120),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u38 Z1945 38),(R Z5380 u100 100),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u113 Z2744 113),(R Z6797 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3854,Z7444,(R u65 Z226 65)⟩,⟨(R Z1097 u30 30),Z4888,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2143,(R (R Z5780 u100 100) u120 120),Z2143,Z2143⟩,⟨Z2986,Z6910,Z2986,Z2986⟩⟩,⟨⟨Z406,(R Z4124 u84 84),Z7599,Z406⟩,⟨(R (R (R u26 Z1314 26) u28 28) u30 30),(R Z5055 u120 120),(R (R (R u26 Z1314 26) u28 28) u30 30),(R (R (R u26 Z1314 26) u28 28) u30 30)⟩,⟨Z2340,Z6163,Z2340,Z2340⟩,⟨(R u94 Z3212 94),Z7037,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u108 (R u92 Z611 92) 108),Z4364,Z7812,(R u108 (R u92 Z611 92) 108)⟩,⟨(R Z1763 u102 102),(R Z5215 u84 84),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2546 49),Z6691,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3464,Z7151,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3691,Z7282,(R u65 Z66 65)⟩,⟨Z960,(R (R Z4774 u84 84) u100 100),Z960,Z960⟩,⟨Z2019,(R Z5409 u120 120),Z2019,Z2019⟩,⟨(R (R Z2805 u102 102) u120 120),Z6841,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨Z275,Z3879,Z7472,Z275⟩,⟨Z1130,(R Z4922 u84 84),Z1130,Z1130⟩,⟨Z2169,(R Z5840 u120 120),Z2169,Z2169⟩,⟨(R u63 Z3031 63),Z6939,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u26 Z462 26),(R Z4192 u84 84),Z7632,(R u26 Z462 26)⟩,⟨Z1447,Z5076,Z1447,Z1447⟩,⟨Z2367,Z6291,Z2367,Z2367⟩,⟨(R u63 Z3247 63),Z7065,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z669,(R Z4504 u120 120),Z7839,Z669⟩,⟨Z1817,(R (R Z5271 u84 84) u100 100),Z1817,Z1817⟩,⟨Z2593,Z6727,Z2593,Z2593⟩,⟨Z3517,Z7173,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3719,(R Z7318 u88 88),(R u65 Z128 65)⟩,⟨Z989,Z4797,Z989,Z989⟩,⟨(R u38 Z2046 38),Z5493,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2877,Z6867,Z2877,Z2877⟩⟩,⟨⟨(R u79 Z328 79),Z4000,(R Z7528 u88 88),(R u79 Z328 79)⟩,⟨(R Z1181 u95 95),(R Z4949 u120 120),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2211 u44 44),Z5999,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R (R Z3097 u28 28) u44 44),Z6970,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4250 u84 84),Z7755,(R Z510 u90 90)⟩,⟨(R u96 (R u94 Z1529 94) 96),Z5136,(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u112 (R u108 Z2491 108) 112),Z6423,(R u112 (R u108 Z2491 108) 112),(R u112 (R u108 Z2491 108) 112)⟩,⟨Z3326,(R Z7091 u88 88),Z3326,Z3326⟩⟩,⟨⟨Z715,(R Z4640 u120 120),Z715,Z715⟩,⟨(R u38 Z1874 38),(R (R Z5304 u84 84) u120 120),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2647,Z6746,Z2647,Z2647⟩,⟨Z3547,Z7198,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,Z7224,(R u65 Z21 65)⟩,⟨(R u15 Z760 15),Z4732,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1933 38),Z5351,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2700,Z6777,Z2700,Z2700⟩⟩,⟨⟨(R Z189 u100 100),Z3794,Z7397,(R Z189 u100 100)⟩,⟨Z1075,Z4847,Z1075,Z1075⟩,⟨Z2116,(R Z5706 u120 120),Z2116,Z2116⟩,⟨(R u113 Z2958 113),Z6895,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z377,Z4076,(R Z7561 u88 88),Z377⟩,⟨(R Z1282 u90 90),Z5031,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2300,Z6099,Z2300,Z2300⟩,⟨Z3175,Z7018,Z3175,Z3175⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4312,Z7784,(R (R Z589 u28 28) u44 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5196 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2534 113),Z6619,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3437,Z7137,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3663,Z7265,(R u1 Z38 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z4752,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1989,Z5392,Z1989,Z1989⟩,⟨(R u38 Z2761 38),(R Z6803 u88 88),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3861,Z7451,(R u65 Z237 65)⟩,⟨(R u94 Z1107 94),(R Z4895 u120 120),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2153,(R (R Z5787 u100 100) u120 120),Z2153,Z2153⟩,⟨Z3002,Z6915,Z3002,Z3002⟩⟩,⟨⟨(R u1 Z426 1),Z4132,Z7609,(R u1 Z426 1)⟩,⟨(R Z1364 u28 28),(R Z5060 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2344 u111 111),Z6195,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u94 Z3222 94),Z7043,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4432 u100 100),Z7816,(R u15 Z630 15)⟩,⟨Z1783,(R Z5221 u84 84),Z1783,Z1783⟩,⟨(R u49 Z2550 49),Z6707,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3489,Z7156,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3697,Z7290,(R u65 Z70 65)⟩,⟨(R Z966 u84 84),(R (R Z4781 u84 84) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2027 u111 111),Z5417,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u63 Z2826 63),Z6846,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z287,Z3885,Z7487,Z287⟩,⟨Z1150,(R Z4929 u84 84),Z1150,Z1150⟩,⟨(R u108 Z2173 108),Z5852,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 Z3050 127),(R Z6946 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4206 u84 84),Z7738,(R u26 Z473 26)⟩,⟨(R Z1471 u30 30),Z5082,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u112 Z2377 112),Z6335,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128),Z7069,(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128),(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4561 u100 100),Z7850,(R Z692 u30 30)⟩,⟨Z1824,(R (R Z5276 u84 84) u100 100),Z1824,Z1824⟩,⟨(R u49 Z2609 49),Z6731,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3525,Z7180,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z141,Z3733,Z7353,Z141⟩,⟨Z1023,(R Z4803 u100 100),Z1023,Z1023⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),Z5508,(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨Z2882,Z6873,Z2882,Z2882⟩⟩,⟨⟨(R u79 Z340 79),Z4022,(R Z7535 u88 88),(R u79 Z340 79)⟩,⟨Z1188,Z4965,Z1188,Z1188⟩,⟨(R u108 Z2218 108),Z6019,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 (R u92 Z3107 92) 108),Z6995,(R u108 (R u92 Z3107 92) 108),(R u108 (R u92 Z3107 92) 108)⟩⟩,⟨⟨(R u15 Z519 15),Z4262,Z7763,(R u15 Z519 15)⟩,⟨(R u94 Z1536 94),(R Z5152 u100 100),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2511 49),Z6543,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3352,Z7097,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z726 15),Z4656,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1897,(R (R Z5311 u84 84) u120 120),Z1897,Z1897⟩,⟨Z2662,(R Z6750 u88 88),Z2662,Z2662⟩,⟨Z3569,(R Z7202 u88 88),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,Z7249,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4736,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1937 38),(R Z5360 u120 120),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u49 Z2719 49),Z6784,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3826,(R Z7403 u88 88),(R (R Z193 u84 84) u100 100)⟩,⟨Z1080,(R (R Z4865 u100 100) u120 120),Z1080,Z1080⟩,⟨Z2130,(R Z5769 u100 100),Z2130,Z2130⟩,⟨Z2968,Z6900,Z2968,Z2968⟩⟩,⟨⟨Z383,Z4096,(R Z7565 u88 88),Z383⟩,⟨Z1287,Z5037,Z1287,Z1287⟩,⟨Z2326,Z6119,Z2326,Z2326⟩,⟨(R Z3199 u30 30),Z7023,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u92 Z594 92),(R Z4332 u100 100),Z7794,(R u92 Z594 92)⟩,⟨(R u38 Z1729 38),(R Z5202 u84 84),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2538 113),Z6639,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3452,Z7142,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3675,Z7270,(R u1 Z42 1)⟩,⟨Z924,(R Z4758 u100 100),Z924,Z924⟩,⟨Z2004,Z5397,Z2004,Z2004⟩,⟨(R u38 Z2773 38),Z6810,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u38 Z251 38),Z3866,Z7460,(R u38 Z251 38)⟩,⟨(R u94 Z1111 94),Z4905,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨(R Z2159 u44 44),Z5822,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3013 u90 90),Z6925,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z441 65),Z4160,Z7619,(R u65 Z441 65)⟩,⟨(R u92 Z1371 92),(R Z5066 u84 84),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R u38 Z2353 38),Z6211,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3233 63),Z7047,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4464,Z7822,(R u79 Z645 79)⟩,⟨Z1788,(R Z5246 u84 84),Z1788,Z1788⟩,⟨(R u113 Z2570 113),Z6715,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3496,Z7161,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3704,Z7299,(R u1 Z92 1)⟩,⟨Z973,Z4786,Z973,Z973⟩,⟨(R u38 Z2031 38),(R Z5451 u120 120),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u127 Z2850 127),Z6853,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z297 u102 102),(R Z3934 u100 100),(R Z7498 u88 88),(R Z297 u102 102)⟩,⟨Z1167,(R Z4935 u84 84),Z1167,Z1167⟩,⟨(R u108 Z2177 108),(R Z5866 u120 120),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3063 127),(R Z6952 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z486,(R (R Z4216 u84 84) u100 100),Z7744,Z486⟩,⟨(R u94 Z1481 94),(R Z5092 u100 100),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2384,(R Z6371 u88 88),Z2384,Z2384⟩,⟨Z3317,Z7080,Z3317,Z3317⟩⟩,⟨⟨(R Z696 u30 30),(R Z4572 u100 100),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1831,(R Z5292 u84 84),Z1831,Z1831⟩,⟨(R u113 Z2623 113),Z6735,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3531,Z7186,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z158,Z3742,Z7360,Z158⟩,⟨Z1031,Z4811,Z1031,Z1031⟩,⟨Z2087,Z5636,Z2087,Z2087⟩,⟨Z2912,Z6881,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z346 79),(R Z4038 u120 120),(R Z7539 u88 88),(R u79 Z346 79)⟩,⟨Z1195,(R Z4992 u100 100),Z1195,Z1195⟩,⟨(R u108 Z2225 108),Z6031,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u108 (R u92 Z3117 92) 108),Z7000,(R u108 (R u92 Z3117 92) 108),(R u108 (R u92 Z3117 92) 108)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4274 u100 100),Z7767,(R u79 Z544 79)⟩,⟨(R u94 Z1546 94),Z5167,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u49 Z2519 49),Z6563,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3372,Z7103,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z730 15),Z4676,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1919 u102 102),(R Z5317 u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2667,Z6756,Z2667,Z2667⟩,⟨Z3577,(R Z7208 u88 88),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3649,Z7254,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4743,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1941 38),(R Z5375 u100 100),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2733 113),Z6791,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3830,(R Z7410 u88 88),(R u1 Z212 1)⟩,⟨Z1088,Z4882,Z1088,Z1088⟩,⟨Z2135,(R Z5774 u100 100),Z2135,Z2135⟩,⟨(R u26 Z2980 26),Z6904,(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4112 u120 120),Z7594,(R Z401 u80 80)⟩,⟨(R u26 Z1308 26),(R Z5044 u120 120),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2330,Z6143,Z2330,Z2330⟩,⟨Z3208,Z7033,Z3208,Z3208⟩⟩,⟨⟨(R u108 (R u92 Z601 92) 108),Z4346,Z7801,(R u108 (R u92 Z601 92) 108)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5207 u84 84),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2542 49),Z6659,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3458,Z7146,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3683,Z7276,(R u65 Z62 65)⟩,⟨Z936,(R Z4768 u84 84),Z936,Z936⟩,⟨Z2010,Z5402,Z2010,Z2010⟩,⟨(R Z2801 u120 120),Z6816,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u38 Z262 38),Z3875,Z7465,(R u38 Z262 38)⟩,⟨Z1121,(R Z4918 u120 120),Z1121,Z1121⟩,⟨(R u108 Z2165 108),Z5830,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z3017 u90 90),(R Z6932 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4180 u120 120),Z7628,(R u65 Z450 65)⟩,⟨(R u96 (R u92 Z1426 92) 96),(R Z5071 u84 84),(R u96 (R u92 Z1426 92) 96),(R u96 (R u92 Z1426 92) 96)⟩,⟨(R u38 Z2357 38),Z6231,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3238 63),Z7052,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4488,Z7831,(R u79 Z656 79)⟩,⟨(R Z1812 u100 100),(R Z5256 u84 84),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2574 113),Z6721,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3505,Z7169,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3713,(R Z7311 u88 88),(R u65 Z117 65)⟩,⟨Z980,Z4792,Z980,Z980⟩,⟨Z2037,(R Z5472 u100 100),Z2037,Z2037⟩,⟨Z2871,Z6861,Z2871,Z2871⟩⟩,⟨⟨(R u15 Z305 15),(R Z3984 u84 84),(R Z7523 u88 88),(R u15 Z305 15)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z4942 u100 100),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2181,Z5963,Z2181,Z2181⟩,⟨(R Z3093 u28 28),(R Z6958 u88 88),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R Z506 u90 90),(R (R Z4242 u84 84) u120 120),Z7750,(R Z506 u90 90)⟩,⟨Z1492,Z5120,Z1492,Z1492⟩,⟨(R Z2399 u102 102),(R Z6391 u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3321,(R Z7086 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u94 Z705 94),(R Z4588 u100 100),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R Z1843 u44 44),(R Z5297 u84 84),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2634 113),Z6741,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3539,Z7192,Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z162,Z3756,Z7370,Z162⟩,⟨Z1051,Z4830,Z1051,Z1051⟩,⟨Z2105,(R (R Z5669 u100 100) u120 120),Z2105,Z2105⟩,⟨(R u113 Z2940 113),Z6885,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z359,Z4048,(R Z7546 u88 88),Z359⟩,⟨(R Z1204 u32 32),(R Z5013 u100 100),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u108 Z2272 108),Z6063,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u63 Z3140 63),Z7008,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4292,Z7772,(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5177,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2526 113),Z6579,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3394,Z7128,Z3394,Z3394⟩⟩,⟨⟨(R u15 Z735 15),(R Z4698 u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1925 38),(R Z5324 u120 120),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2672,Z6762,Z2672,Z2672⟩,⟨Z3591,(R Z7213 u88 88),Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40229 ok40229)
