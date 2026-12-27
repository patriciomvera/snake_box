import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s31076 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107214463991860) (lf 57349) (lf 57349)) (node (lf 16174669969) (lf 1116992771199516712) (lf 16174669969) (lf 16174669969)) (node (lf 48934106587207) (lf 1135039055815114836) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775456441) (lf 13288128572) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 9887797105876965343236) (lf 7526974222785304559632) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1515577) (lf 963865983540953134) (lf 1515577) (lf 1515577)) (node (lf 6241755165) (lf 8117315064743311228936) (lf 6241755165) (lf 6241755165)) (lf 9445859000902036996286)) (node (node (lf 14429642899) (lf 7527172381168909221904) (lf 14429642899) (lf 14429642899)) (node (lf 1153027620231119008) (lf 8855301946572114755638) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 108807456308923179341512744) (lf 1099005860212703244) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3375413)) (node (node (lf 1826977) (lf 8855256896282189807644) (lf 1826977) (lf 1826977)) (node (lf 7315497035) (lf 1135012667535818816) (lf 7315497035) (lf 7315497035)) (node (lf 16846332147) (lf 8560262118987189125158) (lf 16846332147) (lf 16846332147)) (lf 3482023))) (node (node (node (lf 1597587) (lf 963877535123947578) (lf 1597587) (lf 1597587)) (node (lf 133603213615283) (lf 918844280247222312) (lf 133603213615283) (lf 133603213615283)) (node (lf 1777753) (lf 860288695038050342) (lf 1777753) (lf 1777753)) (node (lf 2056315) (lf 1098997064119550012) (lf 2056315) (lf 2056315))) (node (node (lf 13892968591) (lf 963849490866176016) (lf 13892968591) (lf 13892968591)) (node (lf 12953526453) (lf 8855274923874838855732) (lf 12953526453) (lf 12953526453)) (node (lf 1827023) (lf 1098953083654209544) (lf 1827023) (lf 1827023)) (lf 17248952513)) (node (node (lf 12416458889) (lf 8043708236831480463376) (lf 12416458889) (lf 12416458889)) (node (lf 118210990497927) (lf 9150666024534118629430) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449976939) (lf 101165002326036) (lf 7449976939) (lf 7449976939)) (lf 3473729)) (node (node (lf 270353) (lf 9150449837458353291292) (lf 270353) (lf 270353)) (node (lf 5302214727) (lf 7896134315027861192776) (lf 5302214727) (lf 5302214727)) (node (lf 112434676543674628493180980) (lf 14496235562) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 3416479))) (node (node (node (lf 13355786375) (lf 981896882039767116) (lf 13355786375) (lf 13355786375)) (node (lf 64325524332597) (lf 117653516222504) (lf 64325524332597) (lf 64325524332597)) (node (lf 1794139) (lf 12818677820) (lf 1794139) (lf 1794139)) (node (lf 68727329366077) (lf 134153975529546) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10403094675) (lf 810727103401459728) (lf 10403094675) (lf 10403094675)) (node (lf 137451705688218) (lf 8043681235024925491252) (lf 137451705688218) (lf 137451705688218)) (node (lf 1925315) (lf 972858889278226444) (lf 1925315) (lf 1925315)) (lf 3244301)) (node (node (lf 12550643867) (lf 9298275985030361579536) (lf 12550643867) (lf 12550643867)) (node (lf 5973286921) (lf 918836584202731578) (lf 5973286921) (lf 5973286921)) (node (lf 1957999) (lf 9932996628) (lf 1957999) (lf 1957999)) (lf 3391829)) (node (node (lf 30239321546759) (lf 927827290783072284) (lf 30239321546759) (lf 30239321546759)) (node (lf 7583932489) (lf 9150666034429723279432) (lf 7583932489) (lf 7583932489)) (node (lf 8121147495) (lf 1044932977064640562) (lf 8121147495) (lf 8121147495)) (lf 918841536031588368))) (node (node (node (lf 13490004103) (lf 981902379597906006) (lf 13490004103) (lf 13490004103)) (node (lf 1499191) (lf 8855274920576303972398) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029609626) (lf 666607512983797768) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 974959) (lf 8560262136579375169606) (lf 974959) (lf 974959))) (node (node (lf 83418980840616371454885892) (lf 7084387473004291375120) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 516151) (lf 8855401024664405458996) (lf 516151) (lf 516151)) (node (lf 15638257863) (lf 120952453562380) (lf 15638257863) (lf 15638257863)) (lf 3375401)) (node (node (lf 121506840682645) (lf 8855220867485170778140) (lf 121506840682645) (lf 121506840682645)) (node (lf 120410416455883) (lf 9298059838636526469184) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856946281) (lf 9002839861568947552294) (lf 62129856946281) (lf 62129856946281)) (lf 3162467)) (node (node (lf 1333122668064743432) (lf 819754091852234792) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 1089988771729391762) (lf 9150666036628746534988) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528440393833) (lf 108863999754296) (lf 66528440393833) (lf 66528440393833)) (lf 109964249595944)))) (node (node (node (node (lf 155655) (lf 1080962874132160564) (lf 155655) (lf 155655)) (node (lf 16174817425) (lf 918836583665713192) (lf 16174817425) (lf 16174817425)) (node (lf 12618104419557713788950) (lf 105012487749640) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 136905641238745) (lf 14764703804) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1140973575) (lf 8855139796094808195088) (lf 1140973575) (lf 1140973575)) (node (lf 35737953558569) (lf 1135002771931168814) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718491165) (lf 1044909887320309768) (lf 68725718491165) (lf 68725718491165)) (lf 8658067521)) (node (node (lf 10134659209) (lf 8855337954478412857360) (lf 10134659209) (lf 10134659209)) (node (lf 1630403) (lf 900819986669961270) (lf 1630403) (lf 1630403)) (node (lf 136904835915977) (lf 91269397528596) (lf 136904835915977) (lf 136904835915977)) (lf 3506487)) (node (node (lf 1826971) (lf 7379535384781250838556) (lf 1826971) (lf 1826971)) (node (lf 59928551710733) (lf 9298140903429819285568) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577880243) (lf 1044926380263669798) (lf 16577880243) (lf 16577880243)) (lf 3309941))) (node (node (node (lf 1409359877) (lf 918841539252813888) (lf 1409359877) (lf 1409359877)) (node (lf 1089973376620331187) (lf 981894675969933352) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 5973401673) (lf 1826858) (lf 5973401673) (lf 5973401673)) (node (lf 16980599027) (lf 1099005860212703292) (lf 16980599027) (lf 16980599027))) (node (node (lf 1140973577) (lf 1134986279256391696) (lf 1140973577) (lf 1140973577)) (node (lf 1116998273120780468) (lf 7527136372163099492404) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 876647) (lf 118756383326216) (lf 876647) (lf 876647)) (lf 3219847)) (node (node (lf 828750302433935496) (lf 963849490866536464) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 7896134315035445444742) (lf 7527136375461634375738) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7181262891) (lf 9932603412) (lf 7181262891) (lf 7181262891)) (lf 3211591)) (node (node (lf 12953329821) (lf 900805693018800156) (lf 12953329821) (lf 12953329821)) (node (lf 999912930287337614) (lf 9298086864632337252424) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104933028069) (lf 16375513130) (lf 139104933028069) (lf 139104933028069)) (lf 3408255))) (node (node (node (lf 13355901063) (lf 113262784577614) (lf 13355901063) (lf 13355901063)) (node (lf 11363716799950764785684) (lf 1080981565829988392) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 12765696388745191374874) (lf 13556596799) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 114852675792889672121417788) (lf 14093746258) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14161207443) (lf 9150395787665754980368) (lf 14161207443) (lf 14161207443)) (node (lf 33539064504349) (lf 918833285667848244) (lf 33539064504349) (lf 33539064504349)) (node (lf 7315726437) (lf 1044926379994693644) (lf 7315726437) (lf 7315726437)) (lf 3178773)) (node (node (lf 12550627467) (lf 864776894657396764) (lf 12550627467) (lf 12550627467)) (node (lf 119310502125705) (lf 9150512904345811009594) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449731119) (lf 9002983966861419020308) (lf 7449731119) (lf 7449731119)) (lf 3424599)) (node (node (lf 127005875298439) (lf 981870486714220572) (lf 127005875298439) (lf 127005875298439)) (node (lf 598033) (lf 8855365009061525962828) (lf 598033) (lf 598033)) (node (lf 7986667575) (lf 127555295051826) (lf 7986667575) (lf 7986667575)) (lf 981891930814890000))) (node (node (node (lf 900799099506311300) (lf 1080983770423492698) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 93696104730989123407757334) (lf 864786791604420654) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241869901) (lf 9126903816) (lf 6241869901) (lf 6241869901)) (node (lf 2105583) (lf 8560280160873489334360) (lf 2105583) (lf 2105583))) (node (node (lf 99516339626131) (lf 8043618164838932889616) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564855) (lf 9150666023434607001652) (lf 1564855) (lf 1564855)) (node (lf 16577781959) (lf 13556596748) (lf 16577781959) (lf 16577781959)) (lf 3162411)) (node (node (lf 120956816408724) (lf 7084360458003596869660) (lf 120956816408724) (lf 120956816408724)) (node (lf 120410282221707) (lf 9150503900445091135552) (lf 120410282221707) (lf 120410282221707)) (node (lf 16175194345) (lf 1044926379994873894) (lf 16175194345) (lf 16175194345)) (lf 3342691)) (node (node (lf 25841409253391) (lf 918833285130780712) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327403610195) (lf 1080977167783460942) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528305946681) (lf 120958627840056) (lf 66528305946681) (lf 66528305946681)) (lf 117660831105064)))) (node (node (node (node (lf 1106053) (lf 918841538581725238) (lf 1106053) (lf 1106053)) (node (lf 92484965266054652776169490) (lf 1135009369000722472) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 119311441649815) (lf 1564684) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956185273) (lf 990900775847247932) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 9731956875) (lf 810727101253877776) (lf 9731956875) (lf 9731956875)) (node (lf 66524816023605) (lf 7527091336166825705524) (lf 66524816023605) (lf 66524816023605)) (node (lf 139103053652125) (lf 828737102253850632) (lf 139103053652125) (lf 139103053652125)) (lf 1056881)) (node (node (lf 14563860617) (lf 918813494458548240) (lf 14563860617) (lf 14563860617)) (node (lf 56630687948871) (lf 918834385179476022) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803273) (lf 972858889278406676) (lf 136905372803273) (lf 136905372803273)) (lf 3440955)) (node (node (lf 1564815) (lf 9150422815860589019164) (lf 1564815) (lf 1564815)) (node (lf 59929625468941) (lf 7600977402648716738632) (lf 59929625468941) (lf 59929625468941)) (node (lf 9224480056519836713138) (lf 1044936275599491114) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3424633))) (node (node (node (lf 1220741) (lf 927851487487967304) (lf 1220741) (lf 1220741)) (node (lf 1482805) (lf 927853678659469352) (lf 1482805) (lf 1482805)) (node (lf 8120901717) (lf 14966734898) (lf 8120901717) (lf 8120901717)) (node (lf 16846315739) (lf 127556637229126) (lf 16846315739) (lf 16846315739))) (node (node (lf 87970662170760) (lf 783705505637187600) (lf 87970662170760) (lf 87970662170760)) (node (lf 67624059232307) (lf 8043645206227906461748) (lf 67624059232307) (lf 67624059232307)) (node (lf 1892581) (lf 134149546344456) (lf 1892581) (lf 1892581)) (lf 3293443)) (node (node (lf 972878685320429704) (lf 1134986279256752144) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1646665) (lf 8855301948771138011194) (lf 1646665) (lf 1646665)) (node (lf 68727060930667) (lf 1044916484390223892) (lf 68727060930667) (lf 68727060930667)) (lf 3195211)) (node (node (lf 319523) (lf 9298059818845317169180) (lf 319523) (lf 319523)) (node (lf 647245) (lf 1117002666804412488) (lf 647245) (lf 647245)) (node (lf 1135043461982863588) (lf 134148204101674) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 107212047712272))) (node (node (node (lf 22541129293831) (lf 1135020368882270286) (lf 22541129293831) (lf 22541129293831)) (node (lf 134702591025331) (lf 1117024657037197352) (lf 134702591025331) (lf 134702591025331)) (node (lf 138003542139083) (lf 14967079004) (lf 138003542139083) (lf 138003542139083)) (node (lf 140754468946164) (lf 14496399448) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 7748434236364146507923) (lf 7379517363785671557136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723839311925) (lf 9298077846437966217268) (lf 68723839311925) (lf 68723839311925)) (node (lf 1908965) (lf 12348489740) (lf 1908965) (lf 1908965)) (lf 3293461)) (node (node (lf 1286173) (lf 963856087935942684) (lf 1286173) (lf 1286173)) (node (lf 118760746303624) (lf 9298239979323086733370) (lf 118760746303624) (lf 118760746303624)) (node (lf 16175194287) (lf 6789203551122010554406) (lf 16175194287) (lf 16175194287)) (lf 3490139)) (node (node (lf 126456052375686) (lf 9298122869240100470812) (lf 126456052375686) (lf 126456052375686)) (node (lf 1728595) (lf 1080976068271833164) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 9003001997752602951730) (lf 16712130743) (lf 16712130743)) (lf 900827138327379996))) (node (node (node (lf 5033517067) (lf 1135043458626453624) (lf 5033517067) (lf 5033517067)) (node (lf 101717107859607) (lf 900815588623450158) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605909) (lf 6567707497755597504520) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056431) (lf 1098997064119713880) (lf 2056431) (lf 2056431))) (node (node (lf 810733704834072708) (lf 7527136352371890192400) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 70922862567481) (lf 7527109351664846848054) (lf 70922862567481) (lf 70922862567481)) (node (lf 1908841) (lf 15570108428) (lf 1908841) (lf 1908841)) (lf 3326251)) (node (node (lf 221207) (lf 8855247889082935050268) (lf 221207) (lf 221207)) (node (lf 129206509461643) (lf 8043708263219759530048) (lf 129206509461643) (lf 129206509461643)) (node (lf 7852679251) (lf 111061815083046) (lf 7852679251) (lf 7852679251)) (lf 3178861)) (node (node (lf 11745419407) (lf 1135006070465789992) (lf 11745419407) (lf 11745419407)) (node (lf 64327135158293) (lf 9150666037728258162766) (lf 64327135158293) (lf 64327135158293)) (node (lf 113643749955258445950812216) (lf 8117540271112959230008) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 900827139535339566)))) (node (node (node (node (lf 1138823) (lf 1080971125167358006) (lf 1138823) (lf 1138823)) (node (lf 102816619602099) (lf 105558753935400) (lf 102816619602099) (lf 102816619602099)) (node (lf 8191327264458147414166) (lf 122605479100436) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445854497302812229816) (lf 1098993765584617532) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 11745222795) (lf 900799095143464976) (lf 11745222795) (lf 11745222795)) (node (lf 12416639157) (lf 7084387492795500675124) (lf 12416639157) (lf 12416639157)) (node (lf 1135028616763637916) (lf 9127297032) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 17249050865)) (node (node (lf 14563942549) (lf 9150503874056812068880) (lf 14563942549) (lf 14563942549)) (node (lf 118211393167559) (lf 9150512902146787754038) (lf 118211393167559) (lf 118211393167559)) (node (lf 1117020816129425608) (lf 97866467393556) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3350935)) (node (node (lf 2214830097) (lf 7600923335263932383260) (lf 2214830097) (lf 2214830097)) (node (lf 14765629642) (lf 8855355999663247949896) (lf 14765629642) (lf 14765629642)) (node (lf 66528305913909) (lf 134148203708458) (lf 66528305913909) (lf 66528305913909)) (lf 3187075))) (node (node (node (lf 4765048839) (lf 1135017070347386952) (lf 4765048839) (lf 4765048839)) (node (lf 33538661834773) (lf 1135019264605519912) (lf 33538661834773) (lf 33538661834773)) (node (lf 14564384969) (lf 1099000916973879352) (lf 14564384969) (lf 14564384969)) (node (lf 16846119099) (lf 118760812511306) (lf 16846119099) (lf 16846119099))) (node (node (lf 3422740499) (lf 7084360451406527102992) (lf 3422740499) (lf 3422740499)) (node (lf 138001260109979) (lf 7527172400960118521908) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925351) (lf 9003056017858387312648) (lf 1925351) (lf 1925351)) (lf 3326217)) (node (node (lf 6107144219) (lf 8855419019271705673744) (lf 6107144219) (lf 6107144219)) (node (lf 57730333745223) (lf 900822185693216826) (lf 57730333745223) (lf 57730333745223)) (node (lf 13429734148749317144652) (lf 115458653700116) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3162451)) (node (node (lf 1876149) (lf 8043699236229295472668) (lf 1876149) (lf 1876149)) (node (lf 925775) (lf 9298122893429356281928) (lf 925775) (lf 925775)) (node (lf 1135041812513980596) (lf 9002839868166017318962) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 878301992559493136))) (node (node (node (lf 9740205152083120300038) (lf 131948912214083) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 12416622741) (lf 9150395804158429397038) (lf 12416622741) (lf 12416622741)) (node (lf 138003407790235) (lf 1826924) (lf 138003407790235) (lf 138003407790235)) (node (lf 140754468896988) (lf 134155183489116) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 10182836931262867980292) (lf 8043600150440423374864) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11658900736126696718364) (lf 963869282075836468) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 7047274535) (lf 101162317971468) (lf 7047274535) (lf 7047274535)) (lf 3359007)) (node (node (lf 51131384569869) (lf 1134992876326158364) (lf 51131384569869) (lf 51131384569869)) (node (lf 1663051) (lf 900825484228100160) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 101166210285606) (lf 16040911023) (lf 16040911023)) (lf 3440993)) (node (node (lf 57728185999369) (lf 9298239962830412316700) (lf 57728185999369) (lf 57728185999369)) (node (lf 120410953375891) (lf 9150548943038434689100) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781943) (lf 990893079265771576) (lf 16577781943) (lf 16577781943)) (lf 963877533110681628))) (node (node (node (lf 111061010333835) (lf 6715317483540607893520) (lf 111061010333835) (lf 111061010333835)) (node (lf 9076653869361651925158) (lf 918829987132964910) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241820749) (lf 747672307753074696) (lf 6241820749) (lf 6241820749)) (lf 2023647)) (node (node (lf 1237127) (lf 8043645186436697161744) (lf 1237127) (lf 1237127)) (node (lf 11806492703664705601568) (lf 7379562420672666271798) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 62129453998121) (lf 1044953867785797644) (lf 62129453998121) (lf 62129453998121)) (lf 3227955)) (node (node (lf 1319067) (lf 7084369465202851627036) (lf 1319067) (lf 1319067)) (node (lf 8634004080183119200394) (lf 963875879145603136) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8255332435) (lf 127554489745446) (lf 8255332435) (lf 8255332435)) (lf 3309933)) (node (node (lf 1581231) (lf 918834384642424872) (lf 1581231) (lf 1581231)) (node (lf 64327672045589) (lf 1135024762163740756) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905775554793) (lf 9003002001051137835064) (lf 136905775554793) (lf 136905775554793)) (lf 981891932828155950))))) (node (node (node (node (node (lf 90117) (lf 963877534721294388) (lf 90117) (lf 90117)) (node (lf 1581201) (lf 1135007169977434152) (lf 1581201) (lf 1581201)) (node (lf 48934106587159) (lf 1135043453861691476) (lf 48934106587159) (lf 48934106587159)) (node (lf 141303956283625) (lf 13556596796) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 9887797112474236461066) (lf 7600761199080276983824) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 35737953558581) (lf 981880382318870574) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389369885) (lf 747672312182259720) (lf 8389369885) (lf 8389369885)) (lf 2105473)) (node (node (lf 12282159239) (lf 7600959357463881646096) (lf 12282159239) (lf 12282159239)) (node (lf 581699) (lf 9150449851752004452406) (lf 581699) (lf 581699)) (node (lf 108807751456828358694338600) (lf 134148204101644) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3424565)) (node (node (lf 1269911) (lf 9150404801462079504412) (lf 1269911) (lf 1269911)) (node (lf 5167996941) (lf 8855401031261475225664) (lf 5167996941) (lf 5167996941)) (node (lf 16443662547) (lf 972868786225610790) (lf 16443662547) (lf 16443662547)) (lf 3178869))) (node (node (node (lf 873778601320824964) (lf 981891933633462330) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 133602810945683) (lf 927851479636181032) (lf 133602810945683) (lf 133602810945683)) (node (lf 5973401685) (lf 12819152934) (lf 5973401685) (lf 5973401685)) (node (lf 8389615707) (lf 1044956066809086012) (lf 8389615707) (lf 8389615707))) (node (node (lf 7600842263877932630150) (lf 981863889644093456) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 136902151184565) (lf 9150422829054728552500) (lf 136902151184565) (lf 136902151184565)) (node (lf 761945) (lf 108860778528776) (lf 761945) (lf 761945)) (lf 1157563659344281792)) (node (node (lf 14563942537) (lf 8855364976076177129488) (lf 14563942537) (lf 14563942537)) (node (lf 127008023109831) (lf 9298239977124063477814) (lf 127008023109831) (lf 127008023109831)) (node (lf 8255283307) (lf 8117396136133673811988) (lf 8255283307) (lf 8255283307)) (lf 3506497)) (node (node (lf 532513) (lf 9298023790048298139676) (lf 532513) (lf 532513)) (node (lf 131405532717255) (lf 8043708267617806041160) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104933028083) (lf 14764703786) (lf 139104933028083) (lf 139104933028083)) (lf 3539325))) (node (node (node (lf 11208351879) (lf 1080976073842098252) (lf 11208351879) (lf 11208351879)) (node (lf 64325255864341) (lf 131948912214056) (lf 64325255864341) (lf 64325255864341)) (node (lf 51133398278219) (lf 134153237332028) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329235005) (lf 118761349382226) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12013707411) (lf 7896017190651223769104) (lf 12013707411) (lf 12013707411)) (node (lf 35738222026805) (lf 8855337974269622157364) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990851) (lf 828753594659684364) (lf 1990851) (lf 1990851)) (lf 3260685)) (node (node (lf 14698127515) (lf 810733698323644444) (lf 14698127515) (lf 14698127515)) (node (lf 7047028745) (lf 8855355991966666555450) (lf 7047028745) (lf 7047028745)) (node (lf 7584211023) (lf 134150351650836) (lf 7584211023) (lf 7584211023)) (lf 3424597)) (node (node (lf 88859811120682653817520134) (lf 8855364982673246896156) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 925773) (lf 9298239987019668127816) (lf 925773) (lf 925773)) (node (lf 8121147479) (lf 1098976173398392882) (lf 8121147479) (lf 8121147479)) (lf 927848735286345744))) (node (node (node (lf 9731907717) (lf 1080981571400237142) (lf 9731907717) (lf 9731907717)) (node (lf 31339772796967) (lf 9150422825756193669166) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956382669815962) (lf 747672307484426248) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14093889000144529899582) (lf 9003056054142271029322) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 10182981059645553156100) (lf 7379535378184181071888) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 516143) (lf 9150548929844295155764) (lf 516143) (lf 516143)) (node (lf 15638257831) (lf 127550328635404) (lf 15638257831) (lf 15638257831)) (lf 3424553)) (node (node (lf 87971467575444) (lf 9150368772665060474908) (lf 87971467575444) (lf 87971467575444)) (node (lf 129206509478091) (lf 7600977398250670227520) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584211053) (lf 11140562982) (lf 7584211053) (lf 7584211053)) (lf 3195235)) (node (node (lf 10994736874783047434250) (lf 837768490630152232) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1089990970752647314) (lf 9298239989218691383372) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 70926621122665) (lf 111063023042616) (lf 70926621122665) (lf 70926621122665)) (lf 112163272884264)))) (node (node (node (node (lf 155659) (lf 1116999922052169780) (lf 155659) (lf 155659)) (node (lf 131954281660560) (lf 102260219002920) (lf 131954281660560) (lf 131954281660560)) (node (lf 12618104419557713690646) (lf 12818907144) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 136905641238713) (lf 15570108476) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3154255887) (lf 9150287701274697891856) (lf 3154255887) (lf 3154255887)) (node (lf 66524816023607) (lf 6863008549512073887796) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103053766861) (lf 1098953083654062088) (lf 139103053766861) (lf 139103053766861)) (lf 8658034801)) (node (node (lf 12416376981) (lf 9150485859658302554128) (lf 12416376981) (lf 12416376981)) (node (lf 1663171) (lf 8855337975369133785142) (lf 1663171) (lf 1663171)) (node (lf 136905372803301) (lf 8117315071340380995604) (lf 136905372803301) (lf 136905372803301)) (lf 3522871)) (node (node (lf 1237135) (lf 7527109337371195686940) (lf 1237135) (lf 1237135)) (node (lf 7315628109) (lf 9150666030031676768320) (lf 7315628109) (lf 7315628109)) (node (lf 16846315731) (lf 9003056034351061729318) (lf 16846315731) (lf 16846315731)) (lf 3252619))) (node (node (node (lf 1409392645) (lf 927848738507571264) (lf 1409392645) (lf 1409392645)) (node (lf 1089971177462849682) (lf 1080973869248479272) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 8120901719) (lf 1004403883919212594) (lf 8120901719) (lf 8120901719)) (node (lf 16980599019) (lf 115462009143366) (lf 16980599019) (lf 16980599019))) (node (node (lf 18143082815497) (lf 6641611572038928285712) (lf 18143082815497) (lf 18143082815497)) (node (lf 1531963) (lf 7600923348458071916596) (lf 1531963) (lf 1531963)) (node (lf 942187) (lf 120955406614536) (lf 942187) (lf 942187)) (lf 3227907)) (node (node (lf 972865490509791368) (lf 981863889644453904) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 8486430125394151096454) (lf 7600923351756606799930) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943819) (lf 891794094777925652) (lf 16040943819) (lf 16040943819)) (lf 3260743)) (node (node (lf 1319057) (lf 8043681221830785957916) (lf 1319057) (lf 1319057)) (node (lf 1071978770998050958) (lf 963880277192114248) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104933028021) (lf 1044953867785797674) (lf 139104933028021) (lf 139104933028021)) (lf 3441023))) (node (node (node (lf 13356032135) (lf 963883583041880142) (lf 13356032135) (lf 13356032135)) (node (lf 11363716799950966136852) (lf 1117010363385823272) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 12765696388745191309338) (lf 14094426194) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 139105067245789) (lf 134154512400466) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12013756563) (lf 9297969740255699828752) (lf 12013756563) (lf 12013756563)) (node (lf 68723570860085) (lf 7896125296833490157620) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852597349) (lf 344076) (lf 7852597349) (lf 7852597349)) (lf 3195157)) (node (node (lf 14698111115) (lf 900805692213231644) (lf 14698111115) (lf 14698111115)) (node (lf 128106595147913) (lf 1080966172667183162) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175194347) (lf 8560280123490093989908) (lf 16175194347) (lf 16175194347)) (lf 3490135)) (node (node (lf 100067236438150) (lf 1080949679992766492) (lf 100067236438150) (lf 100067236438150)) (node (lf 7583899665) (lf 9150512914241415659596) (lf 7583899665) (lf 7583899665)) (node (lf 16712130803) (lf 11946262578) (lf 16712130803) (lf 16712130803)) (lf 1080971122617221136))) (node (node (node (lf 1138699) (lf 1135026965952036954) (lf 1138699) (lf 1138699)) (node (lf 101717107957927) (lf 9150449847353957941294) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389369947) (lf 990866690986311688) (lf 8389369947) (lf 8389369947)) (node (lf 2105567) (lf 9003002018643323879512) (lf 2105567) (lf 2105567))) (node (node (lf 10537312389) (lf 9150422809263519252496) (lf 10537312389) (lf 10537312389)) (node (lf 1564847) (lf 9298239976024551850036) (lf 1564847) (lf 1564847)) (node (lf 16577781927) (lf 14093533196) (lf 16577781927) (lf 16577781927)) (lf 3244331)) (node (node (lf 120957017759892) (lf 7379508363183486566428) (lf 120957017759892) (lf 120957017759892)) (node (lf 129206375243915) (lf 9298077853035035983936) (lf 129206375243915) (lf 129206375243915)) (node (lf 17248952553) (lf 91266713354278) (lf 17248952553) (lf 17248952553)) (lf 3178857)) (node (node (lf 61026049810471) (lf 98961684070440) (lf 61026049810471) (lf 61026049810471)) (node (lf 48933972369429) (lf 1117005965339295822) (lf 48933972369429) (lf 48933972369429)) (node (lf 66527500640313) (lf 127555697705016) (lf 66527500640313) (lf 66527500640313)) (lf 131948911853603)))) (node (node (node (node (lf 1138821) (lf 927848737836482614) (lf 1138821) (lf 1138821)) (node (lf 92487031319406406334308386) (lf 900825483422728232) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 135804116164807) (lf 1826828) (lf 135804116164807) (lf 135804116164807)) (node (lf 136904835801273) (lf 972888576092618812) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 9731956871) (lf 819734300642836496) (lf 9731956871) (lf 9731956871)) (node (lf 66524279119913) (lf 819754093865517108) (lf 66524279119913) (lf 66524279119913)) (node (lf 138553297944780) (lf 101164197019656) (lf 138553297944780) (lf 138553297944780)) (lf 8657969217)) (node (node (lf 14564139159) (lf 7896125277042280857616) (lf 14564139159) (lf 14564139159)) (node (lf 47834057990151) (lf 8855355989767643299894) (lf 47834057990151) (lf 47834057990151)) (node (lf 9150666052579048063176) (lf 1044916484390076436) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3178813)) (node (node (lf 1826959) (lf 9297996768450533867548) (lf 1826959) (lf 1826959)) (node (lf 14765629642) (lf 918844280784126024) (lf 14765629642) (lf 14765629642)) (node (lf 2007157) (lf 1098979471933243434) (lf 2007157) (lf 2007157)) (lf 3449251))) (node (node (node (lf 1105927) (lf 109964249694280) (lf 1105927) (lf 1105927)) (node (lf 33538930286643) (lf 112155823800360) (lf 33538930286643) (lf 33538930286643)) (node (lf 66526426865737) (lf 122607895019576) (lf 66526426865737) (lf 66526426865737)) (node (lf 16846315707) (lf 13288439878) (lf 16846315707) (lf 16846315707))) (node (node (lf 1204243) (lf 8043564121643404345360) (lf 1204243) (lf 1204243)) (node (lf 33539064422427) (lf 8855301945472603127860) (lf 33539064422427) (lf 33539064422427)) (node (lf 1925349) (lf 972852293551194120) (lf 1925349) (lf 1925349)) (lf 3318163)) (node (node (lf 972878685320413320) (lf 8043744265628499492880) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 5973286983) (lf 9150449853951027707962) (lf 5973286983) (lf 5973286983)) (node (lf 68727060930661) (lf 1098959680723976212) (lf 68727060930661) (lf 68727060930661)) (lf 3293515)) (node (node (lf 352291) (lf 7600977378459460927516) (lf 352291) (lf 352291)) (node (lf 7583948877) (lf 1135017065582329928) (lf 7583948877) (lf 7583948877)) (node (lf 9298276040563618513076) (lf 828760191998033970) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 878297594512916496))) (node (node (node (lf 40134926016521) (lf 117660831105108) (lf 40134926016521) (lf 40134926016521)) (node (lf 12148170901) (lf 1135039055815114792) (lf 12148170901) (lf 12148170901)) (node (lf 121510733373595) (lf 15570108479) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153060609606975708) (lf 134154915053656) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1220629) (lf 7527091316375616405520) (lf 1220629) (lf 1220629)) (node (lf 68723839311901) (lf 927840484922605620) (lf 68723839311901) (lf 68723839311901)) (node (lf 2007269) (lf 972878680487821324) (lf 2007269) (lf 2007269)) (lf 3326229)) (node (node (lf 33537050976269) (lf 981870486713860124) (lf 33537050976269) (lf 33537050976269)) (node (lf 127556839325832) (lf 9298276008120105762874) (lf 127556839325832) (lf 127556839325832)) (node (lf 16040943823) (lf 801731997163995174) (lf 16040943823) (lf 16040943823)) (lf 3318163)) (node (node (lf 31338833174537) (lf 9150566931048665137180) (lf 31338833174537) (lf 31338833174537)) (node (lf 50033618231379) (lf 1117004865827668044) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880279) (lf 12348522552) (lf 16577880279) (lf 16577880279)) (lf 918841536836894748))) (node (node (node (lf 80396297311661228071944203) (lf 702640709391581200) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 135802102669479) (lf 8855337970971087274030) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398294557) (lf 666607515668217864) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056415) (lf 9003056064037875679324) (lf 2056415) (lf 2056415))) (node (node (lf 1237015) (lf 7600923328666862616592) (lf 1237015) (lf 1237015)) (node (lf 11806208975238779568160) (lf 8855274924974350483510) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 66528037642343) (lf 884748) (lf 66528037642343) (lf 66528037642343)) (lf 3359023)) (node (node (lf 221199) (lf 9150395794262824747036) (lf 221199) (lf 221199)) (node (lf 129207314768011) (lf 8855365002464456196160) (lf 129207314768011) (lf 129207314768011)) (node (lf 7852679219) (lf 115459861659686) (lf 7852679219) (lf 7852679219)) (lf 3195245)) (node (node (lf 16040452263) (lf 837769590141796392) (lf 16040452263) (lf 16040452263)) (node (lf 64327672078421) (lf 9298239990318203011150) (lf 64327672078421) (lf 64327672078421)) (node (lf 113643491687329514818043960) (lf 8560262128882793775160) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 918841538044854318)))) (node (node (node (node (lf 1204359) (lf 900827140340645946) (lf 1204359) (lf 1204359)) (node (lf 100617462112403) (lf 1080969471201902632) (lf 100617462112403) (lf 100617462112403)) (node (lf 9076798002144061571222) (lf 12819005460) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9187586568371679461560) (lf 990910671452045372) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 13892706443) (lf 918813493921382416) (lf 13892706443) (lf 13892706443)) (node (lf 136901614297269) (lf 7379535397975390371892) (lf 136901614297269) (lf 136901614297269)) (node (lf 138553297830044) (lf 972852292208787464) (lf 138553297830044) (lf 138553297830044)) (lf 17249050817)) (node (node (lf 12416360585) (lf 9298077826646756917264) (lf 12416360585) (lf 12416360585)) (node (lf 127007486189767) (lf 1080963973643927606) (lf 127007486189767) (lf 127007486189767)) (node (lf 1117024664621465800) (lf 7969795161945964691476) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3375425)) (node (node (lf 4362346525) (lf 864776895999770652) (lf 4362346525) (lf 4362346525)) (node (lf 14765629642) (lf 9150503904843137646664) (lf 14765629642) (lf 14765629642)) (node (lf 68727329169461) (lf 13288128554) (lf 68727329169461) (lf 68727329169461)) (lf 3219847))) (node (node (node (lf 9597689991) (lf 927853686511222860) (lf 9597689991) (lf 9597689991)) (node (lf 64325524299827) (lf 113255335444520) (lf 64325524299827) (lf 64325524299827)) (node (lf 16711885015) (lf 1564732) (lf 16711885015) (lf 16711885015)) (node (lf 9298289549712696230074) (lf 120959835799626) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3422773267) (lf 7379508356586416799760) (lf 3422773267) (lf 3422773267)) (node (lf 104466155454618) (lf 7600959377255090946100) (lf 104466155454618) (lf 104466155454618)) (node (lf 1990887) (lf 1098953083654602760) (lf 1990887) (lf 1990887)) (lf 3391755)) (node (node (lf 6107389979) (lf 9150566924451595370512) (lf 6107389979) (lf 6107389979)) (node (lf 48933166964745) (lf 8855337977568157040698) (lf 48933166964745) (lf 48933166964745)) (node (lf 13429788193594314408012) (lf 118757188632596) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3277139)) (node (node (lf 15302295684) (lf 8855355975473992138780) (lf 15302295684) (lf 15302295684)) (node (lf 647185) (lf 8855419050058031251528) (lf 647185) (lf 647185)) (node (lf 1135043461982748852) (lf 11945869362) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 878304191582781456))) (node (node (node (lf 9740205152083120300036) (lf 131954482479188) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 16443187381) (lf 6863008546213539004462) (lf 16443187381) (lf 16443187381)) (node (lf 9224371956933029675210) (lf 16375513151) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056887) (lf 15570141288) (lf 1056887) (lf 1056887))) (node (node (lf 10182981046450943836164) (lf 8855256889685120040976) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564735) (lf 1080962874132299828) (lf 1564735) (lf 1564735)) (node (lf 6912794663) (lf 1098979471933243404) (lf 6912794663) (lf 6912794663)) (lf 3490079)) (node (node (lf 85837127663781805736280084) (lf 6862972507520915324956) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 50033081294923) (lf 7896107289032050409536) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040714415) (lf 8117396146029278461990) (lf 16040714415) (lf 16040714415)) (lf 3490145)) (node (node (lf 1333096278779019272) (lf 9298275991627431346204) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 133605361344659) (lf 8855419052257054507084) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577650871) (lf 1044936275599523896) (lf 16577650871) (lf 16577650871)) (lf 981891931620196380))) (node (node (node (lf 42333143965709) (lf 6862891436130552741904) (lf 42333143965709) (lf 42333143965709)) (node (lf 9076653869361651925142) (lf 8855355985369596788782) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369941) (lf 6567788562548890320904) (lf 8389369941) (lf 8389369941)) (lf 2023615)) (node (node (lf 1499287) (lf 8855301925681393827856) (lf 1499287) (lf 1499287)) (node (lf 11806492703664705568800) (lf 7527136373262611120182) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 66527500509225) (lf 1098997064119549964) (lf 66527500509225) (lf 66527500509225)) (lf 3277107)) (node (node (lf 1319063) (lf 7379517370382741323804) (lf 1319063) (lf 1319063)) (node (lf 8634058123378647646346) (lf 981890277923520576) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8255332403) (lf 11140956198) (lf 8255332403) (lf 8255332403)) (lf 3342701)) (node (node (lf 1433745) (lf 927841584031383592) (lf 1433745) (lf 1433745)) (node (lf 102762974726248130400632852) (lf 1080983764853276756) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775554777) (lf 1044936275868319800) (lf 136905775554777) (lf 136905775554777)) (lf 1080971124630487086))))) (node (node (node (node (node (lf 155653) (lf 981891933230809140) (lf 155653) (lf 155653)) (node (lf 1974465) (lf 864793387331960872) (lf 1974465) (lf 1974465)) (node (lf 12618104419557713788998) (lf 9298276025712291807322) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 141303956283609) (lf 14093533244) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 9887797112474035109892) (lf 702640712344371216) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 31339772813353) (lf 1080959575597416494) (lf 31339772813353) (lf 31339772813353)) (node (lf 51132995575837) (lf 9002758780282980319240) (lf 51132995575837) (lf 51132995575837)) (lf 8658067577)) (node (node (lf 14429642887) (lf 900799095949033488) (lf 14429642887) (lf 14429642887)) (node (lf 614467) (lf 9298023804341949300790) (lf 614467) (lf 614467)) (node (lf 136905372803303) (lf 6567788569145960087572) (lf 136905372803303) (lf 136905372803303)) (lf 3359031)) (node (node (lf 1269903) (lf 9297978754052024352796) (lf 1269903) (lf 1269903)) (node (lf 59929625469003) (lf 9150548936441364922432) (lf 59929625469003) (lf 59929625469003)) (node (lf 16443662515) (lf 9002983976757023670310) (lf 16443662515) (lf 16443662515)) (lf 3195253))) (node (node (node (lf 1089541) (lf 1080971125435793466) (lf 1089541) (lf 1089541)) (node (lf 133602945163411) (lf 109956800512040) (lf 133602945163411) (lf 133602945163411)) (node (lf 48934106603593) (lf 14966636582) (lf 48934106603593) (lf 48934106603593)) (node (lf 8389615675) (lf 120953527566396) (lf 8389615675) (lf 8389615675))) (node (node (lf 1187857) (lf 1080943082922639376) (lf 1187857) (lf 1187857)) (node (lf 16711622837) (lf 9297996781644673400884) (lf 16711622837) (lf 16711622837)) (node (lf 1585337443753328672) (lf 111059801817096) (lf 1585337443753328672) (lf 1585337443753328672)) (lf 3162371)) (node (node (lf 14564139169) (lf 9150512881256066826256) (lf 14564139169) (lf 14564139169)) (node (lf 118211393151111) (lf 9298276005921082507318) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742795) (lf 8560117993903508357140) (lf 7315742795) (lf 7315742795)) (lf 3522881)) (node (node (lf 1319069) (lf 7527172387765978988572) (lf 1319069) (lf 1319069)) (node (lf 113813078204559) (lf 8855365006862502707272) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905641320629) (lf 15570108458) (lf 136905641320629) (lf 136905641320629)) (lf 3359103))) (node (node (node (lf 13355835527) (lf 1117004870861127756) (lf 13355835527) (lf 13355835527)) (node (lf 64325524299797) (lf 136347495596072) (lf 64325524299797) (lf 64325524299797)) (node (lf 12765696388745191374922) (lf 134155384815676) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 68726792364093) (lf 120960372670546) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14161191059) (lf 8043591143241168617488) (lf 14161191059) (lf 14161191059)) (node (lf 35738222026781) (lf 9150485879449511854132) (lf 35738222026781) (lf 35738222026781)) (node (lf 1089999768121016514) (lf 11140382732) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3293453)) (node (node (lf 12550627475) (lf 819740897712603164) (lf 12550627475) (lf 12550627475)) (node (lf 57730333745161) (lf 9150503897146556252218) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584210991) (lf 8117540251321749930004) (lf 7584210991) (lf 7584210991)) (lf 3359063)) (node (node (lf 100617059360903) (lf 9150512887853136592924) (lf 100617059360903) (lf 100617059360903)) (node (lf 630801) (lf 9298276015816687157320) (lf 630801) (lf 630801)) (node (lf 8121147447) (lf 108863597101106) (lf 8121147447) (lf 8121147447)) (lf 107212048072720))) (node (node (node (lf 13490004101) (lf 1117010368419266646) (lf 13490004101) (lf 13490004101)) (node (lf 93696104730989123407855654) (lf 7379562416274619760686) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810525) (lf 828737101985054728) (lf 1810525) (lf 1810525)) (node (lf 2105595) (lf 8117540285406610391122) (lf 2105595) (lf 2105595))) (node (node (lf 10537312403) (lf 7527109330774125920272) (lf 10537312403) (lf 10537312403)) (node (lf 1581247) (lf 8855419039062914973748) (lf 1581247) (lf 1581247)) (node (lf 16040911047) (lf 134148203708428) (lf 16040911047) (lf 16040911047)) (lf 3457321)) (node (node (lf 990879889489084564) (lf 9297942725255005323292) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 113813212455051) (lf 918839882737614912) (lf 113813212455051) (lf 113813212455051)) (node (lf 7584194665) (lf 972868784883204134) (lf 7584194665) (lf 7584194665)) (lf 3260771)) (node (node (lf 10994736881380117200906) (lf 864790088797028392) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8929206034056095482002) (lf 9298276018015710412876) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306077785) (lf 115461069619256) (lf 66528306077785) (lf 66528306077785)) (lf 113262784528424)))) (node (node (node (node (lf 548875) (lf 1135014320561684532) (lf 548875) (lf 548875)) (node (lf 1466419) (lf 1080966172666970152) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 14966390792) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905641107641) (lf 884796) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 5301739535) (lf 9297861653864642740240) (lf 5301739535) (lf 5301739535)) (node (lf 66524279136297) (lf 7084369478396991160372) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510733389981) (lf 801715504489578504) (lf 121510733389981) (lf 121510733389981)) (lf 1056889)) (node (node (lf 14563860629) (lf 9298059812248247402512) (lf 14563860629) (lf 14563860629)) (node (lf 1728707) (lf 9150485880549023481910) (lf 1728707) (lf 1728707)) (node (lf 132506789388489) (lf 81367887331348) (lf 132506789388489) (lf 132506789388489)) (lf 3359035)) (node (node (lf 1564823) (lf 837755298235498524) (lf 1564823) (lf 1564823)) (node (lf 6241755149) (lf 9298239982621621616704) (lf 6241755149) (lf 6241755149)) (node (lf 16846315699) (lf 11945787434) (lf 16846315699) (lf 16846315699)) (lf 3375481))) (node (node (node (lf 10000343173) (lf 1080971125838446656) (lf 10000343173) (lf 10000343173)) (node (lf 1089973376486105234) (lf 1117002666804314152) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 66526426882121) (lf 122607492366386) (lf 66526426882121) (lf 66526426882121)) (node (lf 16980599003) (lf 118760544075846) (lf 16980599003) (lf 16980599003))) (node (node (lf 1140957193) (lf 7379481334988652527632) (lf 1140957193) (lf 1140957193)) (node (lf 33539064487979) (lf 864790090139303988) (lf 33539064487979) (lf 33539064487979)) (node (lf 876611) (lf 127552476479496) (lf 876611) (lf 876611)) (lf 3260675)) (node (node (lf 972878685320429716) (lf 1080943082922999824) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 8486466154191170060422) (lf 864793388674187322) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846250187) (lf 909808493555843092) (lf 16846250187) (lf 16846250187)) (lf 3293511)) (node (node (lf 1581217) (lf 8855337961075482624028) (lf 1581217) (lf 1581217)) (node (lf 1071978770998018190) (lf 981894675970031688) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 136905641205941) (lf 1098999263142838314) (lf 136905641205941) (lf 136905641205941)) (lf 3506559))) (node (node (node (lf 7305658333200028598407) (lf 981897981551394894) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12416622771) (lf 1080983764853276712) (lf 12416622771) (lf 12416622771)) (node (lf 121510733439179) (lf 14966997074) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224719069) (lf 120960775323736) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14161240211) (lf 6863008529720864587792) (lf 14161240211) (lf 14161240211)) (node (lf 68723570860061) (lf 8855355988668131672116) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852630117) (lf 11945787404) (lf 7852630117) (lf 7852630117)) (lf 3227925)) (node (node (lf 14698373275) (lf 918820090991149084) (lf 14698373275) (lf 14698373275)) (node (lf 128107668906121) (lf 1135009369000935482) (lf 128107668906121) (lf 128107668906121)) (node (lf 16175194343) (lf 828753594659717158) (lf 16175194343) (lf 16175194343)) (lf 3359067)) (node (node (lf 126456052433063) (lf 1116978477548601372) (lf 126456052433063) (lf 126456052433063)) (node (lf 925713) (lf 963882476215369804) (lf 925713) (lf 925713)) (node (lf 16712130791) (lf 134152364916786) (lf 16712130791) (lf 16712130791)) (lf 1135014318145765392))) (node (node (node (lf 2885787659) (lf 1117024662070427760) (lf 2885787659) (lf 2885787659)) (node (lf 101717107957911) (lf 9298023799943902789678) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241869853) (lf 1044909887320064008) (lf 6241869853) (lf 6241869853)) (node (lf 2105535) (lf 1044953868054364248) (lf 2105535) (lf 2105535))) (node (node (lf 12147990677) (lf 9297996761853464100880) (lf 12147990677) (lf 12147990677)) (node (lf 1581121) (lf 9298276004821570879540) (lf 1581121) (lf 1581121)) (node (lf 15503777959) (lf 14496235532) (lf 15503777959) (lf 15503777959)) (lf 3260715)) (node (node (lf 270363) (lf 7527082315773431414812) (lf 270363) (lf 270363)) (node (lf 129207314800843) (lf 927847081992372288) (lf 129207314800843) (lf 129207314800843)) (node (lf 140753663541480) (lf 1098969576328626214) (lf 140753663541480) (lf 140753663541480)) (lf 3211625)) (node (node (lf 11142328850567594852366) (lf 1080962874132037672) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327672045651) (lf 8855401038958056620110) (lf 64327672045651) (lf 64327672045651)) (node (lf 113643749955258445950943320) (lf 12348915768) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 131948912074792)))) (node (node (node (node (lf 1204357) (lf 107214598209590) (lf 1204357) (lf 1204357)) (node (lf 92487031301390908245950482) (lf 918839882200645672) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804116066455) (lf 1004400583371014164) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445854497302812360920) (lf 990902974870536252) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 11745239183) (lf 837748699420753936) (lf 11745239183) (lf 11745239183)) (node (lf 66524816023593) (lf 8855256909476329340980) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510666272924) (lf 7969822176946659196936) (lf 121510666272924) (lf 121510666272924)) (lf 1056833)) (node (node (lf 10805747849) (lf 8043699229632225706000) (lf 10805747849) (lf 10805747849)) (node (lf 98531217785703672605851654) (lf 9150503894947532996662) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117024664621465828) (lf 6789203541226405904404) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3244349)) (node (node (lf 8191210140627507527822) (lf 7379562406379015110684) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14765629642) (lf 7896125307828606435400) (lf 14765629642) (lf 14765629642)) (node (lf 68727597867093) (lf 491562) (lf 68727597867093) (lf 68727597867093)) (lf 3506553))) (node (node (node (lf 2617319431) (lf 963880284506996808) (lf 2617319431) (lf 2617319431)) (node (lf 31339638579221) (lf 1080976068271767592) (lf 31339638579221) (lf 31339638579221)) (node (lf 8120901705) (lf 12819300408) (lf 8120901705) (lf 8120901705)) (node (lf 16846250203) (lf 134153707094086) (lf 16846250203) (lf 16846250203))) (node (node (lf 3422724115) (lf 8855220860888101011472) (lf 3422724115) (lf 3422724115)) (node (lf 94905178124558541550665754) (lf 9150449850652492824628) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990885) (lf 8560280116893024223240) (lf 1990885) (lf 1990885)) (lf 3211529)) (node (node (lf 1269787) (lf 8855401004873196158992) (lf 1269787) (lf 1269787)) (node (lf 7047028807) (lf 9298023806540972556346) (lf 7047028807) (lf 7047028807)) (node (lf 110016824881924623630630988) (lf 108861583835156) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3293521)) (node (node (lf 417827) (lf 918820091528314908) (lf 417827) (lf 417827)) (node (lf 647241) (lf 8855401035659521736776) (lf 647241) (lf 647241)) (node (lf 1135043461982863540) (lf 101167015591986) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 810727101253836816))) (node (node (node (lf 9740205138888510980100) (lf 119859854393428) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16443154611) (lf 1135043453861691432) (lf 16443154611) (lf 16443154611)) (node (lf 138003407855819) (lf 15571083368) (lf 138003407855819) (lf 138003407855819)) (node (lf 140754468946140) (lf 127558113624156) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 46731190509573) (lf 819734302656217104) (lf 46731190509573) (lf 46731190509573)) (node (lf 68723570810909) (lf 8855364995867386429492) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892455) (lf 990893079265738764) (lf 1892455) (lf 1892455)) (lf 3391773)) (node (node (lf 51129237020685) (lf 1080949679992406044) (lf 51129237020685) (lf 51129237020685)) (node (lf 1044953874296258696) (lf 7527172407557188288576) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040943791) (lf 8560090982201348735014) (lf 16040943791) (lf 16040943791)) (lf 3375457)) (node (node (lf 57728185999399) (lf 9298140883638609985564) (lf 57728185999399) (lf 57728185999399)) (node (lf 102158438002440724053245970) (lf 1135019264605585484) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880247) (lf 945857082320977976) (lf 16577880247) (lf 16577880247)) (lf 927848736091652124))) (node (node (node (lf 13624270987) (lf 6420169578360718196752) (lf 13624270987) (lf 13624270987)) (node (lf 135801968418983) (lf 9150485876150976970798) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398229021) (lf 81372987424776) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056383) (lf 1099005860212736104) (lf 2056383) (lf 2056383))) (node (node (lf 5838921751) (lf 864770298930003984) (lf 5838921751) (lf 5838921751)) (node (lf 11806492703664705601592) (lf 9150422830154240180278) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 66528037642313) (lf 16375513100) (lf 66528037642313) (lf 66528037642313)) (lf 3506479)) (node (node (lf 188431) (lf 9297969746852769595420) (lf 188431) (lf 188431)) (node (lf 8634058124478226456770) (lf 9150512907644345892928) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7986896979) (lf 118758396592166) (lf 7986896979) (lf 7986896979)) (lf 3244397)) (node (node (lf 131403384938639) (lf 864791188308672552) (lf 131403384938639) (lf 131403384938639)) (node (lf 51133264076821) (lf 1080981565829988436) (lf 51133264076821) (lf 51133264076821)) (node (lf 113643749955258445145505848) (lf 8560280143281303289912) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 927848737299611694)))) (node (node (node (node (lf 1597575) (lf 918841538850160698) (lf 1597575) (lf 1597575)) (node (lf 133602945179827) (lf 1116998268757737512) (lf 133602945179827) (lf 133602945179827)) (node (lf 9076798002144061472918) (lf 14966489108) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445854497302006923448) (lf 1044953867785797692) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 11745222791) (lf 927820693310341136) (lf 11745222791) (lf 11745222791)) (node (lf 12953526455) (lf 7527109350565335220276) (lf 12953526455) (lf 12953526455)) (node (lf 1827035) (lf 990866690986704904) (lf 1827035) (lf 1827035)) (lf 17249018097)) (node (node (lf 14563844233) (lf 927820693713305616) (lf 14563844233) (lf 14563844233)) (node (lf 113812943986823) (lf 1116992771199762486) (lf 113812943986823) (lf 113812943986823)) (node (lf 1117024664621449416) (lf 8560090972305744085012) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3408193)) (node (node (lf 270365) (lf 8043645193033766928412) (lf 270365) (lf 270365)) (node (lf 1802445) (lf 9298077857433082495048) (lf 1802445) (lf 1802445)) (node (lf 112434676557187077582389300) (lf 13556596778) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3375485))) (node (node (node (lf 10134560903) (lf 112163272949836) (lf 10134560903) (lf 10134560903)) (node (lf 64324987412501) (lf 1080977167783411752) (lf 64324987412501) (lf 64324987412501)) (node (lf 16711885001) (lf 1826876) (lf 16711885001) (lf 16711885001)) (node (lf 2072701) (lf 127556905664586) (lf 2072701) (lf 2072701))) (node (node (lf 5570453523) (lf 7527082309176361648144) (lf 5570453523) (lf 5570453523)) (node (lf 137451705688242) (lf 900818887158333492) (lf 137451705688242) (lf 137451705688242)) (node (lf 1892547) (lf 828743699054886924) (lf 1892547) (lf 1892547)) (lf 3178765)) (node (node (lf 10537361555) (lf 9150666003643397701648) (lf 10537361555) (lf 10537361555)) (node (lf 57729259986953) (lf 9150485882748046737466) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429788191944845590604) (lf 120956211920916) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3293523)) (node (node (lf 1368103) (lf 9150503880653881835548) (lf 1368103) (lf 1368103)) (node (lf 7583948817) (lf 9150566955237920948296) (lf 7583948817) (lf 7583948817)) (node (lf 2023543) (lf 972875381952970802) (lf 2023543) (lf 2023543)) (lf 878307490117713936))) (node (node (node (lf 9731907719) (lf 136352529055828) (lf 9731907719) (lf 9731907719)) (node (lf 16443154581) (lf 7379517380278345973806) (lf 16443154581) (lf 16443154581)) (node (lf 8191345281055680184474) (lf 16376127604) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007735) (lf 134155988795496) (lf 1007735) (lf 1007735))) (node (node (lf 10182981059645553156114) (lf 9150404794865009737744) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 532543) (lf 1116991671688134708) (lf 532543) (lf 532543)) (node (lf 16040927463) (lf 491532) (lf 16040927463) (lf 16040927463)) (lf 3162407)) (node (node (lf 85837127663781805736280076) (lf 7379481341585722294300) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 99740291179273090748661770) (lf 8855337980866691924032) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8855513644349823500462) (lf 8560118003799113007142) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3514795)) (node (node (lf 1333122668064743462) (lf 837765192095219752) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 1089990970954113218) (lf 9150566957436944203852) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9150697582724241866934) (lf 101162318004280) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 1080971123422527516))) (node (node (node (lf 9887580933094851559428) (lf 7084252365015470014480) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 9076653869361651826838) (lf 927837186387722286) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241820701) (lf 747672308961034248) (lf 6241820701) (lf 6241820701)) (lf 1958111)) (node (node (lf 1761431) (lf 9150449830861283524624) (lf 1761431) (lf 1761431)) (node (lf 12953526433) (lf 7600923349557583544374) (lf 12953526433) (lf 12953526433)) (node (lf 108807751488355205487820872) (lf 1044956066809085964) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3309875)) (node (node (lf 1319055) (lf 7527091322972686172188) (lf 1319055) (lf 1319055)) (node (lf 8634058124478159274122) (lf 1080969471202066496) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7718199347) (lf 134151559610406) (lf 7718199347) (lf 7718199347)) (lf 3285391)) (node (node (lf 1974447) (lf 100061195714600) (lf 1974447) (lf 1974447)) (node (lf 12544308438262509879316) (lf 1135026961187029076) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 136905775554745) (lf 9003056044246666379320) (lf 136905775554745) (lf 136905775554745)) (lf 900827139937992756))))) (node (node (node (node (node (lf 90119) (lf 1080962874132037667) (lf 90119) (lf 90119)) (node (lf 1974417) (lf 900822184887795752) (lf 1974417) (lf 1974417)) (node (lf 12617969311018801217558) (lf 9298276037806919712880) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 141303956283577) (lf 14496235580) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 9887797112474236461060) (lf 8043483056850111528976) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 66524279136309) (lf 1116988373153251374) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718556701) (lf 9127149576) (lf 68725718556701) (lf 68725718556701)) (lf 1056893)) (node (node (lf 14429905047) (lf 8043681215233716191248) (lf 14429905047) (lf 14429905047)) (node (lf 680003) (lf 7527172402059630149686) (lf 680003) (lf 680003)) (node (lf 132506789404873) (lf 747678906030800916) (lf 132506789404873) (lf 132506789404873)) (lf 3424567)) (node (node (lf 1564827) (lf 7084387479601361141788) (lf 1564827) (lf 1564827)) (node (lf 51132458688525) (lf 8855419045659984740416) (lf 51132458688525) (lf 51132458688525)) (node (lf 16577880275) (lf 8560280133385698639910) (lf 16577880275) (lf 16577880275)) (lf 3277173))) (node (node (node (lf 872488965) (lf 1135014320964337722) (lf 872488965) (lf 872488965)) (node (lf 837769598330101906) (lf 963880277192015912) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 66526426882133) (lf 1564714) (lf 66526426882133) (lf 66526426882133)) (node (lf 8255135803) (lf 1098999263142838332) (lf 8255135803) (lf 8255135803))) (node (node (lf 1140973581) (lf 1116971880478474256) (lf 1140973581) (lf 1140973581)) (node (lf 16711688377) (lf 7379562419573154644020) (lf 16711688377) (lf 16711688377)) (node (lf 876645) (lf 115457848393736) (lf 876645) (lf 876645)) (lf 3195139)) (node (node (lf 14564139145) (lf 9298086833846011674640) (lf 14564139145) (lf 14564139145)) (node (lf 8486466157489772093634) (lf 7379562422871689527354) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315742763) (lf 9002839851673342902292) (lf 7315742763) (lf 7315742763)) (lf 3547567)) (node (node (lf 10805813393) (lf 7600959364060951412764) (lf 10805813393) (lf 10805813393)) (node (lf 1071978770998051014) (lf 9150512912042392404040) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 139104664576181) (lf 884778) (lf 139104664576181) (lf 139104664576181)) (lf 3383707))) (node (node (node (lf 11208417415) (lf 1135019269370642508) (lf 11208417415) (lf 11208417415)) (node (lf 11363716799950966136882) (lf 138546787287080) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12765561280206010400794) (lf 14966898758) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 114852675792889672658288700) (lf 127557442535506) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12013723795) (lf 8855247882485865283600) (lf 12013723795) (lf 12013723795)) (node (lf 68723839311931) (lf 9298059832039456702516) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876069) (lf 990883183660941324) (lf 1876069) (lf 1876069)) (lf 3326221)) (node (node (lf 14698111123) (lf 837755296490520604) (lf 14698111123) (lf 14698111123)) (node (lf 128107668906183) (lf 9298077849736501100602) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449927727) (lf 8560262109091584475156) (lf 7449927727) (lf 7449927727)) (lf 3408215)) (node (node (lf 127005875364007) (lf 9298086840443081441308) (lf 127005875364007) (lf 127005875364007)) (node (lf 925769) (lf 927853679062138956) (lf 925769) (lf 925769)) (node (lf 7986798647) (lf 118759201898546) (lf 7986798647) (lf 7986798647)) (lf 963877532305375248))) (node (node (node (lf 13490069641) (lf 1135024766928781398) (lf 13490069641) (lf 13490069641)) (node (lf 93696104730989123407855638) (lf 7527136368864564609070) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241869909) (lf 74770817318920) (lf 6241869909) (lf 6241869909)) (node (lf 2105591) (lf 9003056058540317540434) (lf 2105591) (lf 2105591))) (node (node (lf 12147925139) (lf 837748701165731856) (lf 12147925139) (lf 12147925139)) (node (lf 1564859) (lf 9150566944242804670516) (lf 1564859) (lf 1564859)) (node (lf 16040911015) (lf 13288128524) (lf 16040911015) (lf 16040911015)) (lf 3522857)) (node (node (lf 120957017759898) (lf 6862999529118679597084) (lf 120957017759898) (lf 120957017759898)) (node (lf 129207314784459) (lf 8855355995265201438784) (lf 129207314784459) (lf 129207314784459)) (node (lf 13577380161132323242088) (lf 990883183661121574) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3309923)) (node (node (lf 1433647) (lf 900818886352863272) (lf 1433647) (lf 1433647)) (node (lf 51133264076883) (lf 963883575726997582) (lf 51133264076883) (lf 51133264076883)) (node (lf 66528306077753) (lf 118759604551736) (lf 66528306077753) (lf 66528306077753)) (lf 5637693480)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900827140072210486) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 32439284441139) (lf 1116994970222805032) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804250415303) (lf 12818284556) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303956185305) (lf 16375513148) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 5301985295) (lf 783705503087001616) (lf 5301985295) (lf 5301985295)) (node (lf 35737953542185) (lf 7379517383576880857140) (lf 35737953542185) (lf 35737953542185)) (node (lf 139103053766813) (lf 97865662087176) (lf 139103053766813) (lf 139103053766813)) (lf 8658034753)) (node (node (lf 12416376969) (lf 7600977371862391160848) (lf 12416376969) (lf 12416376969)) (node (lf 1630279) (lf 9298059833138968330294) (lf 1630279) (lf 1630279)) (node (lf 136904835899593) (lf 9932455956) (lf 136904835899593) (lf 136904835899593)) (lf 3391803)) (node (node (lf 1826967) (lf 8855274910680699322396) (lf 1826967) (lf 1826967)) (node (lf 7315496973) (lf 9298276011418640646208) (lf 7315496973) (lf 7315496973)) (node (lf 16309182643) (lf 12348489770) (lf 16309182643) (lf 16309182643)) (lf 3408249))) (node (node (node (lf 1122437) (lf 918844288233209928) (lf 1122437) (lf 1122437)) (node (lf 1089973376620322962) (lf 1135017065582231592) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 5973385289) (lf 12819251250) (lf 5973385289) (lf 5973385289)) (node (lf 16980598971) (lf 120959567364166) (lf 16980598971) (lf 16980598971))) (node (node (lf 9731956873) (lf 7527055287578597376016) (lf 9731956873) (lf 9731956873)) (node (lf 33539064487963) (lf 7896071253637961613364) (lf 33539064487963) (lf 33539064487963)) (node (lf 106994141370981130044981282) (lf 9127690248) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3285391)) (node (node (lf 972878684649324680) (lf 1116971880478834704) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 8486466157489704943750) (lf 7896071256936496496698) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 137454927306954) (lf 972858889278554132) (lf 137454927306954) (lf 137454927306954)) (lf 3162443)) (node (node (lf 12953329809) (lf 9150485866255372320796) (lf 12953329809) (lf 12953329809)) (node (lf 8781650092016033906830) (lf 1080973869248577608) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104664461493) (lf 1099005860212703274) (lf 139104664461493) (lf 139104664461493)) (lf 878287698908119056))) (node (node (node (lf 1122313) (lf 1080977173353726030) (lf 1122313) (lf 1122313)) (node (lf 101716973740181) (lf 1117012562409111592) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510733439131) (lf 14967046232) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060609606975708) (lf 127557845188696) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14161436819) (lf 7084369458605781860368) (lf 14161436819) (lf 14161436819)) (node (lf 35738221977629) (lf 9150503893848021368884) (lf 35738221977629) (lf 35738221977629)) (node (lf 16443580645) (lf 101159096745996) (lf 16443580645) (lf 16443580645)) (lf 3277077)) (node (node (lf 8043618171440365453450) (lf 85767544438812) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127557845983430) (lf 9150666026733141884986) (lf 127557845983430) (lf 127557845983430)) (node (lf 16175194319) (lf 1044926379994726438) (lf 16175194319) (lf 16175194319)) (lf 3391835)) (node (node (lf 126455515504774) (lf 1134992876326518812) (lf 126455515504774) (lf 126455515504774)) (node (lf 12396716463577138528272) (lf 981896874993287244) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 16712130775) (lf 9002983983354093436978) (lf 16712130775) (lf 16712130775)) (lf 810733699330375708))) (node (node (node (lf 5033271307) (lf 1135039060579942512) (lf 5033271307) (lf 5033271307)) (node (lf 135802102669491) (lf 7600959373956556062766) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398294605) (lf 1098953083653816328) (lf 51133398294605) (lf 51133398294605)) (node (lf 2056439) (lf 9003056061838852423768) (lf 2056439) (lf 2056439))) (node (node (lf 12147925125) (lf 7379562399781945344016) (lf 12147925125) (lf 12147925125)) (node (lf 35738222010401) (lf 7084387493895012302902) (lf 35738222010401) (lf 35738222010401)) (node (lf 9076870068535266164902) (lf 14764703756) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309867)) (node (node (lf 270359) (lf 810733700471226396) (lf 270359) (lf 270359)) (node (lf 120410416439435) (lf 7896134310629814681664) (lf 120410416439435) (lf 120410416439435)) (node (lf 1990771) (lf 108862791794726) (lf 1990771) (lf 1990771)) (lf 3309929)) (node (node (lf 11142328850567594819598) (lf 1116991671687872552) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132995624981) (lf 9150548944137946316878) (lf 51132995624981) (lf 51132995624981)) (node (lf 113643749955258445950943288) (lf 134152767569976) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 131954482479144)))) (node (node (node (node (lf 1597573) (lf 963877534855512118) (lf 1597573) (lf 1597573)) (node (lf 92487031319405306755432466) (lf 927847081589604392) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9076798002144061571270) (lf 1004403881905946644) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302812360888) (lf 972892974139195452) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 13892722831) (lf 864770297587630096) (lf 13892722831) (lf 13892722831)) (node (lf 106115288719541) (lf 9150404814656219037748) (lf 106115288719541) (lf 106115288719541)) (node (lf 138553297944732) (lf 8560117987306438590472) (lf 138553297944732) (lf 138553297944732)) (lf 17249050873)) (node (node (lf 12416458901) (lf 8855355968876922372112) (lf 12416458901) (lf 12416458901)) (node (lf 98531217821732469624815622) (lf 7896134305132256542774) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1080992019110461640) (lf 801722101559345172) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3277117)) (node (node (lf 1318945) (lf 7527136358968959959068) (lf 1318945) (lf 1318945)) (node (lf 1679562) (lf 8043699260418551283784) (lf 1679562) (lf 1679562)) (node (lf 68727597867061) (lf 120952453562410) (lf 68727597867061) (lf 68727597867061)) (lf 3539321))) (node (node (node (lf 4764803079) (lf 1080973874818842696) (lf 4764803079) (lf 4764803079)) (node (lf 64325255864371) (lf 1117004865827602472) (lf 64325255864371) (lf 64325255864371)) (node (lf 136903762043081) (lf 14966784056) (lf 136903762043081) (lf 136903762043081)) (node (lf 16846250171) (lf 115462277578826) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570207763) (lf 6862999522521609830416) (lf 5570207763) (lf 5570207763)) (node (lf 94905178124558541550600218) (lf 9298023803242437673012) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876163) (lf 1044909887589253128) (lf 1876163) (lf 1876163)) (lf 3293449)) (node (node (lf 3959660571) (lf 9150548910053085855760) (lf 3959660571) (lf 3959660571)) (node (lf 4899528713) (lf 7527172404258653405242) (lf 4899528713) (lf 4899528713)) (node (lf 13429788193594314408036) (lf 111060607123476) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3342673)) (node (node (lf 1482885) (lf 7896125283639350624284) (lf 1482885) (lf 1482885)) (node (lf 5302198289) (lf 9150548940839411433544) (lf 5302198289) (lf 5302198289)) (node (lf 1117027414004498612) (lf 8560118010396182773810) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 810727102260609040))) (node (node (node (lf 79791760605864921497911300) (lf 131948912214051) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 134702322573461) (lf 8855247898978539700270) (lf 134702322573461) (lf 134702322573461)) (node (lf 120410684874907) (lf 1564780) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105000128732) (lf 14764834908) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 46732801187861) (lf 7896026197850478526480) (lf 46732801187861) (lf 46732801187861)) (node (lf 11658900734477227950108) (lf 9150512901047276126260) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 7047274567) (lf 1044936275599491084) (lf 7047274567) (lf 7047274567)) (lf 3490077)) (node (node (lf 51131384569877) (lf 1116978477548240924) (lf 51131384569877) (lf 51131384569877)) (node (lf 127557845983368) (lf 7600959383852160712768) (lf 127557845983368) (lf 127557845983368)) (node (lf 16040911055) (lf 828753594928267302) (lf 16040911055) (lf 16040911055)) (lf 3408225)) (node (node (lf 57727112241161) (lf 9150666010240467468316) (lf 57727112241161) (lf 57727112241161)) (node (lf 102158438020455122562727954) (lf 8855401037858544992332) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577781975) (lf 972878680487854136) (lf 16577781975) (lf 16577781975)) (lf 107212853379100))) (node (node (node (lf 13624369291) (lf 6641530507245635469328) (lf 13624369291) (lf 13624369291)) (node (lf 7010591510958326464662) (lf 9298059828740921819182) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718605853) (lf 8117233999950018412552) (lf 68725718605853) (lf 68725718605853)) (lf 2023663)) (node (node (lf 1237139) (lf 7896071233846752313360) (lf 1237139) (lf 1237139)) (node (lf 96718788228421268288241696) (lf 9297996782744185028662) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66528037642281) (lf 990910671452045324) (lf 66528037642281) (lf 66528037642281)) (lf 3162419)) (node (node (lf 10551816850932691550222) (lf 6863008536317934354460) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 8043708269824413548682) (lf 9298086860234290741312) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7986896947) (lf 120957419880486) (lf 7986896947) (lf 7986896947)) (lf 3260781)) (node (node (lf 1071961176664227982) (lf 900819985864507432) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327403610133) (lf 1117010363385823316) (lf 64327403610133) (lf 64327403610133)) (node (lf 113643749955257345633878072) (lf 990893080339775544) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 107214061338670)))) (node (node (node (node (lf 1204363) (lf 927848738104918074) (lf 1204363) (lf 1204363)) (node (lf 102816485367955) (lf 1135012667535654952) (lf 102816485367955) (lf 102816485367955)) (node (lf 9076798001593970114710) (lf 1099000914557960212) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445854496202495295672) (lf 118754504278076) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 13892706439) (lf 79170474672144) (lf 13892706439) (lf 13892706439)) (node (lf 16711622839) (lf 837768492375031860) (lf 16711622839) (lf 16711622839)) (node (lf 1827031) (lf 1044909887320457224) (lf 1827031) (lf 1827031)) (lf 17249018049)) (node (node (lf 14564139157) (lf 7896134284241535614992) (lf 14564139157) (lf 14564139157)) (node (lf 127008023060679) (lf 1135007169977679926) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925227) (lf 828743699323617300) (lf 1925227) (lf 1925227)) (lf 3440961)) (node (node (lf 4362346513) (lf 8855301932278463594524) (lf 4362346513) (lf 4362346513)) (node (lf 1695823) (lf 927851480038883400) (lf 1695823) (lf 1695823)) (node (lf 112434528969722038816768052) (lf 14093533226) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3391869))) (node (node (node (lf 11208302727) (lf 963882483530252364) (lf 11208302727) (lf 11208302727)) (node (lf 33538930286613) (lf 1117005965339246632) (lf 33538930286613) (lf 33538930286613)) (node (lf 136354006221000) (lf 120959097602108) (lf 136354006221000) (lf 136354006221000)) (node (lf 68727329366109) (lf 13556875338) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10134659219) (lf 7600869285471334072336) (lf 10134659219) (lf 10134659219)) (node (lf 1126004372998078618) (lf 7896107282434980642868) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990891) (lf 9932275724) (lf 1990891) (lf 1990891)) (lf 3195149)) (node (node (lf 10537361547) (lf 9298239956233342550032) (lf 10537361547) (lf 10537361547)) (node (lf 7047159881) (lf 9298059835337991585850) (lf 7047159881) (lf 7047159881)) (node (lf 13429788193594314358860) (lf 127553281785876) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3342675)) (node (node (lf 30239724216359) (lf 9298077833243826683932) (lf 30239724216359) (lf 30239724216359)) (node (lf 630857) (lf 9298140907827865796680) (lf 630857) (lf 630857)) (node (lf 8121147507) (lf 990889780730888242) (lf 8121147507) (lf 8121147507)) (lf 900827137522073616))) (node (node (node (lf 110510650499207) (lf 138551552344148) (lf 110510650499207) (lf 110510650499207)) (node (lf 1098979476296319124) (lf 7084387489496965791790) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9224371956933029675162) (lf 16376389748) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007727) (lf 16375513196) (lf 1007727) (lf 1007727))) (node (node (lf 10182981059645083369476) (lf 9297978747454954586128) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 516155) (lf 1135006070466052148) (lf 516155) (lf 516155)) (node (lf 16577798375) (lf 118753161871372) (lf 16577798375) (lf 16577798375)) (lf 3309863)) (node (node (lf 121506572230805) (lf 783712102706954268) (lf 121506572230805) (lf 121506572230805)) (node (lf 99740291233316286277107722) (lf 9150485886046581620800) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1974385) (lf 828753598149492774) (lf 1974385) (lf 1974385)) (lf 3539297)) (node (node (lf 10920940896786378440712) (lf 95663149137960) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 981902380672499858) (lf 9298140910026889052236) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2039929) (lf 1098979471933276216) (lf 2039929) (lf 2039929)) (lf 1135014318951071772))) (node (node (node (lf 81000833945388945089052676) (lf 7379400270195359711248) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9076653868811560468630) (lf 9150512897748741242926) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369933) (lf 91268592222216) (lf 8389369933) (lf 8389369933)) (lf 1958079)) (node (node (lf 12282159251) (lf 9298023783451228373008) (lf 12282159251) (lf 12282159251)) (node (lf 17248559289) (lf 864791189650931766) (lf 17248559289) (lf 17248559289)) (node (lf 108807751488355205487820840) (lf 1098999263142838284) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3326259)) (node (node (lf 1564833) (lf 819740899725983772) (lf 1564833) (lf 1564833)) (node (lf 1679437) (lf 1116998268757901376) (lf 1679437) (lf 1679437)) (node (lf 16577896691) (lf 7969885243834116915238) (lf 16577896691) (lf 16577896691)) (lf 3441009)) (node (node (lf 16174817455) (lf 1080963973643681832) (lf 16174817455) (lf 16174817455)) (node (lf 1761367) (lf 1117024657037197396) (lf 1761367) (lf 1761367)) (node (lf 136905775456473) (lf 1098979471933669432) (lf 136905775456473) (lf 136905775456473)) (lf 918841538447507508))))))
set_option maxRecDepth 524288 in
private def p31076 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9ea197c309065d0cae184832a864f0c24193432986120ca21bcc30b06f10dee185837a87c70c341f14417893e105a20cc49f08310c0617283009f97153c5814463893a118a22fc49d08bd117624e845c88c312742304e8586163a127d8c3091f613f2614f8fa8863f10e418f4f61861a3d8278cc4d31e313ade24f8eb69d870ba47614fc7816a085478880e09f8b3a440e884e306a934266848d7c9f87133c28a84bb0b651b8e3c986e28e971d743a547078f261c1a7e0c1cb039a004425881ba9f7f046c08f83569f7b06947ddc14102c535ce6b98d7c9f731b443c44fb780863eb40e74fb589d6138c30b4fb3807e012c1aa41f58d0207d40ca4fb1809613b41974faf8c5e18a41174fad813a02640114fab897a00740e74fa985d2174407d827a9f4f1a542524efb87863bea740c1491d013e8e7d183e907ee34e27d2c2c51f413e8e72183f11a75194e316848f0ca50f8618683e09a1335d41fb8d089ae735cc1f88d089f4311f47bb431f81fa0c7a7cfc19b058a3e7609b815a9f370fc47224f9987e2391a7cbc14b012206527cac68d1f260f4c3a6874f0f4e1e843aa87471e3e05bc2044f7783463dda7c9c13b0c4e3e461e984489f1f06ac0944f8d8c5e0af27c5c49f087d3e2627185189f0f15342a584c49f0b0ba407d82769f0704f40114f81833a11f463bc68d1e3e17b4635c7590f231e4c3c84c67833a11f42524c6198ce31ac0ab815918c131ae63b815318d531ce271851498cf31cc633815519393dfe6a18e5307d6392a7bec6670cde193a1f0c58f07c13dee09f81629ef31a64328431f893e175c18f841c87c3033c1f04f778d2a129477182f89eeb04e41e984469a17342c66381531acd3dce25e801d03a10afe17382be9ee305e40c181289edf149c03684af03c61da4378c7190de13db60c0818f02513dae06283e29ed33d7c7b14f6782920b027b2c6690ca93d8e01f81d09ec3127424f83dc9ebf13ac2738680842b06d410a4f5d834a04a27adc30d018a0f827acc62f057d3d5e5b489bd058a2d12765c52703663b2a76ac6991da93d5634d83008edf0c341f046b78ede1d4c35b4f5381f609f27a8ce35074239027a7c4e303993d3617281ad06013d2e04581ee85830b9c1604f4985ce18bc1604f478282059a7a2c6850b2e191a7a1c5590aaa13127a0c1b300da079279fce4f067a38b279eccef19e60e146744f3b8a4e06cc0368f1703ca3ce637486bc9e6f19bc332861c9e6b03f420d46b3860a14a43598f2c9e670e1c72b4f3182f2060c0954f2f85ce16042c282bc9e5b06cc03881e49e5705e40c181309e53134c2d946d18ea61b42793c56b0ad21a02369c7190da53c96338866509a215b2791c4b9097618ea748c4ed1d213c8606b815a9e3f10c42524f1d8d36195278dc68905ed3c6612e8f029e2f01b47674f15899a190429e4f138ae60fdc05a80df042a3c4637b86c89e1f3bbc34b86809e1b180430886809e170fdc06f4f0983ee01d405083789e0f01c40f146f78f321bda782c2591e0700c40dd4f01835604ce04b80b0825f04bc0bd81329dff033c1f2426785c2099a76fc2dd1dbd3bf6184804501420cba77dc3cd0772243a77cc71b0de71e9c3794ef782fe06440584ef58eae1b563d086d49de706b4778c0fd02613b762e28edc9ddf18ac31484c49ddb14ac2ae4eeb899e182c28a4ee98c5a123c32a4ee78272112a772c545037e07ba1d5c4a101420eaa771c7230eb71d743ad4ee185c20a2476fc1a305f53b7617081bf0a8a07bc0ba82689db703ec0d6829d02613b66313813b05693b5e17386371dab152c3404ed38b1e033c115416b8afe13142e685b682d305a40bc816a9d9712bc765853c8f37136c01c83168d6b1e6c35a461f8c5e1a0230dc61f0cce186a768c6990c9d3b3e013838f015a0202766c4af1d971dc43cc87609d93149c29c4ec7834a04b23bac78b0ee93b1632085a09d87176c083827a9d83159429c4ebf8032004c0344ebd822a04240ca4ebb8b1a18e41164eb987e202dc0704eb78bb6041c20d4eb5833a05dc25286d90f4e1d52759c3070ae202dc1eb46cf8efa1b3a301c5f90c061a023c6c5f50e0a1e9c3c64eb18c5a117a29fc5ff0c1e1a02138c4e304e214ee02381d0894f14fc253853a9d5f045c08581949d4b18dc15e40bf818202fc0ca46dd9d4a1b721d5c55b07551966250855b075d195e32b86650cb13a3612b8e8c9d5b03ec14c81289d5712841d54ea989a2134c72e472d8ea61cb2397c7990e5d3a9e26981ba9d4b1e643b546e98f321ba23b6c01f01e11cc639487308e7703f40ca46af8d5e1cea354c6a90ed91bee35786fa8e531aa439446b386ba1acc3774ea38a7a1cbc3cc87708e67030c07846b38d661cca750c68b0be13a7e3cc86dc9d3b1be4375c78b0dd53a6e06280f09d33040408280229d2f040c07f80229d2b03e407b80229d2718b40a1845e9d23012c0e84b03893a0d841d542f985ba0be2127c24f0b77030c11545b58b7612d42da4a0196060a44141828f14012c0e7488b03050a2872748c287052627d2747c92f085624a2746c0c31d1716141154e8982f6060c0b34e87834a03ec0984e85827e050c1bd4de39bc60e246f64e8382fa06140b34e818cda19941604e7f87a620fa73ec66d0cca050415f4e7b9bb615946ee4e79879a240273bc3c51211) (ReplayFast.packedGroup 6 0x2b1440581691d06059c7b78ce1075a04f409f80ad063a008c0168c9c888b3d1c55143c195d20f3456e88c880bf00b402f903a87670ecc7408fd8876711145678ae91d0223241d98ad707822b144b981a71fd53a0622283c5159d11162228fd515bb25cc0d383c707722b147f58ad6888b11144b9849115da202c46483cd07920eec5748ac515ae12842a7905d156a0b1c551814115ba15b4283850d1842408c2624c2185ce40a256ec49115da2ad41638aa307762b5c73e8e81034a2ad41638aa302820b9c250880b02c6030c0758e950046027c0ca4a97805a3d4c011444592e612445768687091a2b9c3118add08ca417c55a81a31eee0be4391871d0e321df432383e9088a0d641cb4973952e0f1c1dc8ac515ae3fe44b94ae3829a0b0254bcae9040e25ca52cc62d1ff525ce4b988c913df417c55a83cd07920eec5748ac515ae1a642a78fe70ada0bac174850714b22a5c15481cd13de0a240df8c2092e72324576897320be2ad40cd90050e461c643ad83cd07920eec1e284831f4e2ba45718ac488071c6409c862302ee100c224505f8406417682e88c89fcf202c1e483bb158a2b5c250854f0ada141c2868eef1fce194282ec3cd040a2ba282dc0fb0259416625984bf0b6d415e3a48758a0ab0c741d6505386320d3a828c4cf0b6d413e0d28f46a09b050c824504b8e9e1d5a824c1a502cd411e17c904582ba410e36b8722a083134c2db503f81fa107a81ec4d10a310ade09b82b6a07704f409f8022856f0b3415b50398286059a81bc1411e9140d6333866f0ca940ce29e90318d8e1dea817c1691e32195a816c62f0ca940ae2e98680a05318cc15f90278b121a02812ce85075d408e31b82c09edf11942358f6f02cd401616990048a730b3429c50218cee07da15bc625056d1cee24f873aa03f1df438e4ee781d63b9a80ec6c70db1406e316901982863fea3b9c6a90ee5112e0c5812886b7189c1ad844a8b8f18e423145478b9203d420545398c4a04dc16f84830d0e06743aa87570e1a1b543be82b7056a056c0ae86490c8e3b7403685270ae602d403d85390ee21ba437b86db03c608542e385470ec5405e07d827aa02b0df41cb501386b20d845738623088a191c1f48adca02304ec2254ee781ca008a571cacf15ae153c77383a706322b8a773c35906c23b9c573500f82fa062c095500d89c6402e01f81cea01315442b6500789c6073a802c68905f1400e276832ca00306140584fff827211dc7fec62308953fee1b084609ff3019c7804ff786ca01e27fac36107553fce1b0814d0c7211827f8c31907513fbe18c83ad1fdb19dc20e4feb80ce04ca7f4c69305f13f9e340857f0b6d3f9634a82f89fc700bc0dd4fe1825e03ec1544fdf899e14627eec02f1f013f6e7a980689fb3081c4644fd78272188c7c84fd5840e2ba27e9c54903dd3f462718f629f47062c0984f978efa1d5a378c6f10db13e560188f8189a206ea7a5c39d072e0d8424b4ae39e962b8a7bfc7630ea93dbe0a18ae69ea700ec01e81948d77003c35d4f4b88462b72799c1770ecd3c7e2a783ac9e3713441ab4f138a9e15b2785c31908393b9e3118ee69e131a1c24184a49e0f033c2c7822c9dc3004400d80f09dbb191c266864883eb0bac0fa4ed583663dba63bc5c31f291eb62188c768f570ba47a947a9836a3c4a3d3c30b1e111e961468edc8f4310c47c0479f9f463dfa3ccc0291e151e4e3468f1e8f1712747cb478787123cca3c0c62b1da91ace03886b28ebb0b8c7a5475385ba3c6a3a8c5291e0d1c9e34a8ee0842306d410842fb85ba0bea0f6c2e303d907960d981e483c706cc0f1431786060c5a134c2e104d1070e0d881c283df0b8c0f7435d860a0d72132c2e104c9085e0da8216842706d410942f785ba0bda17ac2dd05e90bce16e82f287ab0c1c1ea431586060c52392c7270e491c2e393870a8dcf1c9c37341778eba05da36bc75d0dad1c663ae87508d8f1c6436346b98e321ae237fc7190dfd003e3a9800e8e6b1d4c39a46c58ea61b1239ec7530e791b963c086e48e871e4c3a147038f261c0a3a4c7930e9101ce3d080728efb1e843cf474f8f421d3a3a0c7a10e811c3e3d0870e8ec71e9c3b146b18f4e1ac23a6c7a70e991d163d387448e1b1e9c38647058f4e1c123b4c77d0f0d1c5e3be87168e2b1e2c38a46c18f161b0236dc7990db51a963cc86a48e731e6439c46638f52198a3b3c7ad0cc51d963d586628ec71e9433144af8eca12ba3b0c763095d1b6e3b084ae8db31da425746bb8ece12ba0bbc6db02ed1ac636c817680e71aec039400f8d62003a356c6ad001d1aae355800e8d4f1a9c00746a58d4a003a7e7c39d06f50ad616f82b4856f0b7c15b435f860a0d7a1ebc30707ad3e9e0d18fa69f1b0b9c7c64eb1893a3ac27aac2e51ea93d963388f649e6b127c79a4f5985ce3d627b5c30d1ed53f361508f4c9dbf1a5476f4f2d8a523cb277fc58f1dfd3b6616f8ed88f370c0c3cd4ea585ce3a92749c48f1d2507de17581f6875f12841d7445b893a116a1bec30b06f90dde185837686eb0c2c1ba43a989420ea21d3c4a1074d0eb625083ac84f30ba413c427d85d209f213fc2e904fd0f7618683dc857b0b9c15e42bb85ce0aea1f2c30d07c90f7e18683de865b0c24196441f893e107a20ec49f0839106e24f841a84ef0ba413b427b85d2)) (q (ReplayFast.packedGroup 6 0x45160768496a287098c612514183461a5417d8ee31f4d247e24f84a1123d44fe24f84a109b2135c6128fb1188d44f68918c4ca277030c1165139887a16d289bc5850186095c11645ed8bda44d63c88764a26700e426d83149d7315c45d08eb8a26312744e7846d17f944be25981baa25b19cc3358654a257161411651298c7a125a88ece8d057d3ee624f849d22392fb606f8ba19f72168249ac1810312059a48fc3492235064e24f84a1123e2fb40c983bb126924a61dd89288327128424f8bed032606041da80b100ce2ed2355c6c10d55247e0c9849f030212841dc83cd078e2e8448f80670161449e34982f4a24b068c34a862308d60b44847901fa03e191a891c49f093a447a890c5831ec1447e06283dea23b0c3477f511b80820ca288cc9cf20db11ac4e44ae38c722b8a801c04b200541ae23d85950f2631ac2f849a7a0da41ac4d351178d3a187230fc6990c3d445605a8573047a037c788cf11042d40060bc9000a177132c85d43878c2614621afc06f070e0d7a889c2171d3a42aa1ebc4ab07ad4446270832aa21f038436786c2a21b1a7430a910b8cee15b2760cecd1d81442612281531d71441e316845aa20b12ec0e844fd8bca13f2760c38f1d81440e1c780ad010d44060928113032943fe2498143093543f6249849b21f7050c2314ec5848a3b140a987890da23ae287cc26b03a143de31786509e8f13647a350f586861594280473f84d608aa369c73f0da6037a879c0fd083143c6337866721df16bc32850ed80ee0b02833c5db20cd3a8e193832f00820d5a1aec06f0a4a0e24751835ca1d7052415d4f6f84ae3dba874c44d1ed5411e0cd90468017002c10b50e78c1a16da872c60d0b69438e39287968db3085c37f86d88e271bdc38950e18d1e17c43cb872505f5437e34782faa1bb12cc25f85b095e30b9c17482e512fb25f457d82c515e1436e1668b2ca1b31a9436450d785ce0ba486b5099849a4262573c2e705d2094c57350d78b0a095411450d1897612d428c50c5859a2bba762c3f10ae23b1235bc2eb05ca082a1afc44306bd015e02b86b70a01302e8688c0a8e631cc41ae46efa15a1bbc36290ae9847431433f866d0ada308c84982eb05ca3bdc10550d58b061dba869c2ad184d43460138c10a19f0a2458e50cd889a0f7284ec2e905ca4272865c2e705d20bac0e5801b045e12ec0e650c5a18a308a864c4b906f1431e3958fb90f311cae265823d218d1abe357872a8d4f1ca435350c78ae642ea862c2e905d63d3a861c5110c294306821815aa17f010419650bd858a0b4c5a650bb8bca0fdc2cf50b98b0616c285bc0cf0b1e08ba85ac0df1f72167a859c2550ca142c61628aa4a15f01b404250ad855a42ae2938f4092d325a44b382c712e942a62f2805ea14f0cf426b8317806e0c5a852c4e10659428e2be80bd07a9427684e82a8a14327ac1448aaca13f160c7b5509d8cda19ec30b811f0c29426e0178ea6a1330b9c17490978452089c25a9095802a06ea849c2e905d6424601f81caa11f0b443a9508d85be18943b1508b82fa06140b15089a1122a9c1638a9aa1130b2c1688b26a10f0b1c07a85c9041e0a0c13387530e0a1c6a842d085079a0ee4481508592120eec5d2508392d62b1c1668a9aa04f163481350818b8a083c14382648c931894324507f81fa04aa83ec075072d41ee0a6863908bd2b3e3438acea0f302440498022a0ef04fc09e907580c601740115073826e189415a50718bb209fa134c5c901ea09a2388c7070e2141be2418a468e171c2c3af4bf19d2e008c10d827a974f2fc41e383b9174d41b61e383b5138541ae1dc89aca0d341a46fd85e91ce941a62f285eb1bfd33060ab81591981419e083841ea0cb170c2f85063827a058a830cf3d0f0e38ea064c0cd0192065282fc47f090211a44ea505d88fe120423c89cea0ab0a840944925878a0ec4492502985ce05040ca501b813e153c82a501382820b02808cbeb077624ba5f8cbc1076a2fc27fdcffb127a0eec5f84ffb879a0ee44924ff98ab602841d64ff781363fda55ac0f515691c3e387871c9fcb068c7f24feb8c4e40427f3c48b20353f667ec8925076a242a7ecc3c907762e9a7eac3b1078a0efc4814f839f0624f41e189189f2f05047ac4f83878a0f345f04f6f8b0a16da28ec13908e63c8228dc51b09621472384c0f50b9205dc38482669e8f00d40e14e89890611fc4de4e838cde3aec13d4e8184ee17541164aed841e3b62574c20f05692b9e061822695bb041c20e4ad781fa1072567c4a51f2e191a53fc08d011629fa562c30d0616117255ac5c904cd27be1b089ee9547051c0ca49ef8cca19a44b9c461030a3aaa464c1bd0eb9202e07e8f0a81e70b7c38686b1056a03cc222c20d04f50f060c2846087671b44377405f87823f644b989ef15da06944b983b3088a0f0402f82c7040a2ad202fc97307660f0440588c900be2b5c2a7839d159e0efc5628097034e04cc0b48e8902ce00b40c3813f15b9017e4b981a70766202c1da8ac502d23a0c0b3805f016123261d983c111922a8c57686991fce19d432a4aa3919225cc551817d03522b9c55a4aa395462322573c3c103423f9438e877d0e461c643ad868707762b5c2a783c5159e3f2c7558ae708d6404c7d34add89420eb40ca831d1f052a8e1e0897307660eec56b854f0792) (ReplayFast.packedGroup 6 0x36e611c8db8a4832e344cf82cd166148fe6ef8d1f047a36ca5c4c9a308da2e226bfc5a71ef1264e16182cf05a2264a219c4d91afd10b61488b0c884b10cc212842d084e2d625b9cb7307720f0c5b1523d89661572417c3b5076220ba90fc2cf05a2276a822c19b059e411490f523ba47625c41628aa0a4770b3c161898e898312f42605239859e0b444ec52378a560de2518c5851e512276518889d0762226a91ac0110026028a919c01101e148c61da889ca45f01141954b8586a60d5c21c832e96f310a45254b5b88722b5a212cb5f084a2dfa219cb8516b610cc5bc521d9d2a487401152138b86484a75ac42b01ea3ad2916c18304f548ae18583949cd7179c73543e587ca460275ac46d02723ad2914c30d20f621aa913c1a1236d1476167851c9d473a8c1a75225837e09a2911c4dd0a2d488609480e701de41e290fc19b059e0bda90ec0e7025117de14c85f6a3eb11ec8fa51d78522475a90dc4bb097e1572389c71305ad486613d82790206073a7a2c685033a3d12260c4c10ab93c8609b82c91e41485e10c82bea42b31ac2f94f4585aa120c2cb8f450949484e8468625059a1e74323521189ba14528bfc55722fd483e34285950be1483612d8650a3f70c3418484168cb70a2c04145f7843a405a2f9c5f70cb617ca536d1fb14d9482e0a183e2a413067443e52078b36035c1fd52058b32165c5234f458eb21d5c3c8877d0be219747a25203872233b28efc41d23be105a900c76f08c547fe5e28bb30b322b1a8fecbe50b322b428fdca6b0b2a29a28fcc59b00bd47de2cb859513d547d61688e70a3e7397419a8e34a3e3134c72f51ef803e006c05151ed84323b0a8f5c10704fd28c61e28a30a3d303d420451e78d1a29428f2c0410751478e343847b0949478624182d31ce1477e08083e2a3bb08647ac445b88c2116c0a3876ea3b73ec41a94f3f9e7e32a28ecc0cb0329378e6f18cd08c8b19143208df8a3af0b3c73851d5829a05141f151d3820e09f23c6c78d04d11d4e0cd82d30ea5474606483e2a39f184c28d50ef8ce219a487751cd95aa0eec46351cb851a2c028e4ca1b051627fa8e3c4650739471645283b91139470e153851aa3833c1c13f51bf8916193a5b9cb6707622dca35dc0b50d7546f602581ce8dbb0ed45b945018dba1402491c9230762245a8ddc3bb16e546e687185f4a297165c8a551b78b8a2e8a208c04908220cb28dac6850b2e17c28d9c5c50be13b8e19e8e329ce33e9c77191a28c4f179c73843e58c4e3dfa043c0c907c9020e2e285f48007021c0018082a3630d2c0209110a35f44d42fa50d9a1b203828d6c0c7045546ae0d38162a353010419551a78ae602d410b51a5816a45d275cc3f11d71462e0cf918aa2b30fbc8ac50f5899243d25d1c68517453b162668ec4a207009c8814c77885631da7b4d0931ed11ea611e87a88f4f0bac3d351878196461a8c0c19d2301187e173861ea21300ac8845055835a41521adc13b06b53f5e2398fd69eeb11cc7ba4ee585c63b9284ec25921393d1e0eb8f46a0e70b3483950058336401252cc48b14b1406624690188ea306cc3a851a38d2a0bd28d0c0971e3d3f3634d8fcc9d2712747494a31877628c20f1c06d0a4e078a8cfc44d06f5467605f80f095bb176c56e519b89ba137c340506b8b0a09442db4ba3886241aa133c5c504cd2486490890707762e8a842d193210924861e483b51241144e25e84b70a2546660248328a32f32a419b8e2ca32b14ac1be519387920f1c1da8922a3231394195518f808a0652487c3bf07920ed4487518d87920f1c1df8916a3170bcc77c875ca31346248c583351959462e651918986860cdc718509d9e323c14268909ca30f06240c39185a04e08b28c1c4a1012e06528c0c46d094945de2159176a2ff154c262517d80ee114c1bd4aa38d2e18523c5c1ab0f1641d424e8aa2a2f706a41805179854a04b28b6c3eb07ee45b462f51778d1a41928bac573042945ce20090a2a2e30944115516f88da24aa8b3c29d0259456e2158a40a29316142d95105887a16da77fc4f1229e3bfc882914f1826034c0c08189187a058c0a9894ea20b4484612867303020624278914f1e32313405b9149181a076461b825b220a058c6098c31057e30f40a9823918520ab44b3515789a6459a882c2510ce606242c2826b21430b041144a9397d20eec49643d7a1422a4a1afc44307ae0d7a7b0c4f1069d3bfe8ab8eff093e12746128c4d07be3d8400a801b097612d48ad81ba9dff063c24f8679093a3094626830d1dfe0f7c7b0827b003644128b6d1211899455e069818103120fc405b83eb184a317c62784d32292455c12d860d21ce06ec25d8585187a00440e78c310472304c0b181fd00be054c4a184f712e1439e269825b21cd45268aa909b187a30c4118857d1852304c8a48c58a2d7194424b5159848a45628b4c01f06f9459e12d81baa2cb063c0c0812aa2c709ac15451618942019c808515f84b6426a8aec26b0456006c87c515b853207428acc1570c863ae28abc0d31ed9455626982551fc5454e069914ea2a30ce4627514f9d82304a891c0c304a608b425a81ba9d83307462a8c591d82448c3398189189a15c42be8c5f1862453616091369d83448c2648c29227e31340d98527060e3b028a5c599180144ce1d09132a2930ab488951478ca2))) (q (q (ReplayFast.packedGroup 6 0x4a4627a89eca043408413f5221808a0ca2906c2cb05a22cb28e0c19f05f1232637988c89ccf2d841618b3e9cc7398c73984431ccd46e607d8128a103067c8714f2580d200ec02083ac9dff0cb40228eaa927701040344933948a13d4521492ba3720bea474c52d06e91d96150917a82db18b40b688f90cca3d34316816d11f21d94153893a916719c4332856c8ecb22cc3b248d98a0e143477748b38c5a05b410288f88ecb18b40b688f90eca24e2443c10715ba3adc81791c08ecb1a2c31688b30a8a18bc47482df0c423f3446282b5053a228c46c81bf0b8a42043838764856b06b47aa416d82da0bb4105416d8c5a1f2433886650ada13c4451826712760a547928eef0a0e241c0b686570b2610d40d190e282db18b433886650ada1f247928eef0a0e241c133893b0d1e228c14a84f1116618bc47484650c960ad444382c502da0bd41068eff0e3e1c8c37186d71f3e034c12f81dd037e0a6446c42b589220efc48a42678a161414777416d89e218b431788e90f92188434782f50e3e1c8c38d87070f221d6c38682b502e205b413388d91256195c2c984cf0be645dc77784211266138456e492b88ca1e4c4954eff8c5a23143e4862f11d219bc106820f11b23bfc7928eee9dff138c071c0fb04fd037677f8c54800b038c00280dca32313841a58516a0ef0b1c4a34f17a1fe46ac24d4ce986124b4a5abca0712960b14509475193322cac1668b768983252450f82cd1409109616389d884af1a443438b8c835f19c4334867719d24b2c3a881af0356017426e92910caa11945ab825703f6081c26092a123222b5c83b920d252e10945d386dd1c0e4b9478b828b1f1a4882906cb0d16f2474e8a086dc96af081c67486770ea201740d580af03f6044496586690ce219442d384dd252219fc26092a123221e2c5ab903ea0ef06ac076907702c53b160158ec498ef119c63b4a3184aa28c26bfc6291afd17de2ea85f6a37b176c8e9502f89da46f236cc1b50db132de248902e89bb19c433484dd241a19425bcd2db25ba108c5db42578ce219a433b901701f604b412b8650884b2de42128289052a10bc58e4afb996e4ba457d8b68a5d30a2414a8b1495f70a3457d52e7872e125295ac7ab161948362d792b4961b4834586828d052a2be294bd2971bd52de65bc92aa961b2c341448b5ea5cb2e9c14a86dca5a71394262438187024b4a971cded071e3342970c68d09494b7e03b9194a5bb10c496dcbb108562eaa96cc6e30e3d4b5e96b894c96cf2d9c5a182c513754b5e50482c514294b56431886907a6216a969ccf3070638fa968ca2b07862882967c3c7077e0ed45e452cd86322b72965c0670ea14b2601f92be92ff01dc22b814e92bf25fc0df895ea58f0fc46754c95992a4b161a08c928ea3081c3a852b18d8e1dec25350b3851627f23a8c1fb19d242ca273c4e703991bc629486f10ea148864f982c5128948365098a2d051627da859c4c12441362610c8f8c99134ac450d4c7989ba134428b4c6d9912075463c4c6398da07546314cb7946e285414589f89907362465b81d5190536260ec81d31b113ce626892109e2f19c433490b299d319c4334920c87030e041c78ce89be73c5c79c81e2992b32541a18df2a587355c0eb8ddaa48f491c70352c189f613e45ff5295a52a2e620d7c1af1ea94afe27381cea57b37bc1f88de4a57731d465883f1194d4ae60048054a56f1da42b885a0a56b16ac28c52b3975e0ee45cf52b1941a0b144aa503fa07e10fa94dc2c525354abe8e48a5096f310d45bc52ad87622e92955ca2d086228925f0c4fb09f22f82954cc990686382a953c4c91c9d4a96334867725193bb61d18eeca5473a5409852679ca2397c1f48e48a067163c93340818a4e01b48198080a54319c4334865121de169c8bf529f88723bc294ec46d179d48860d580b12516488294dc137208d4a66094812f01fa10fa94bc3351bc1438e34790e305f5474606483de96af19fc33e91d08dbb1b745ab8b5c8dbb0f1c36e46938d260bea94ac3b917214a4e2e2826496af0ee45ab52918cd219dc947c5ab0c2d4a362d58618a51705ec0c580b0a513170c202528786120d42942c623027211dc22452838ce219a432890ef0b4e3d0a940c2c316a549fe93f82c705a6264293fc9db058a2d4a93ed26f11fd49ee0c1818b00f23a52830c26702e20ad279ec595086211ec56747879e7a41843c383911c7d49e61658b28a4ef22fc1da88baa4eb0eec5ab50e3a1c617ca8dad0e32369407647f82d511712cc601c81c28b830b4459845bf8b7e170480e526fa4de21f416688e0a4e70b2416589a290f70b3c161887aa4e30b441658b32a4df0b1c169887aa4db438c832499d88d62672598c2cb166149a693488faa4d719c46bf90ef1f0d202e21c880aa4d30f0c4785267819e0f8a932d22f083d498e7ea890f120149860768f5ca45b086491682bea4bf0f341e28b66a4bb165c2cc8930a4b7496c16882d310ed496e44682cf119549661da8926a4af0b2c4c440e981d2058a417c82f10620efc41d525585922c9a929c2c514c5130618484c0a49f493c4df9251858e262a927d1e1058a2d1a926c2c71311492e272832e89830c2c2609249812e0ea291dd23b15662cc4164899e95832b1c2358ac0a48f382c1a28c98a48b0b545c7524389ca0c9a91ec4b12479) (ReplayFast.packedGroup 6 0x153c1d346598142196240ac81520ce214a8c0c137033a1a3421591810eb21d543ab87910e1a1b5476c815b046a08f483253b18b160f729d7c29f20b54eb60d29028a1630b4c4b4499392d2264c85852aba55610d42178a44a7570b1c79e517981fa10ec8bc53a98c5a0f8a22ac68108aa4d7a9d3d3a304f94e964a691e114714e8e27485db217d4e860df8d5ca73f281c1238a2ea73b0ee4511447988d2120423c89c8a73701dc1be539989d2173c85f5397a3c221ca9caca1d141e0b1c52a524193962df48f08c0096a31a5c30e498f889a125a212d241084a263c1698b50884b0b142125393877628f2067d1eb019e3ada758c48b1d614e462c183e2a71f19dc334861ca6eb026c9ba538d8b4616a4262538b878a231a313c6271cd94e267038d2907ee383a04cc2eb013201dc0ca4b3585aa2cd2525c4310846292a87bc69b21ed4e1e6f283e91bdd4e166a183f31a794e0e1c78cc495172a2c6785381865e12e41be44ab8956085a9bfc5cf08354df669f937b87ee39729bcc09701220de29bbc8970516224a005c2ad001607929bac3711d554dce7838ec2a6e3153c925536f81fa173c21d841aa6db138c29d536b851a2a3229dc0fb0a7500262b98237001147ae2ed91eaa6d311348195367835a46e2388c2cb041e2bb43888ab485df0bbc7d8536589a23c129b1c52d08a20dea9b0c50b25e54d7e2c383e2a6bb1144474535b88a6057c24a530d8b064bbe22683e2a40b08c490252eb8cde0af295ec5d125d5498e21385f4a3fb08647e451f78a9e0c941d649878d3e4bba2dcc4b3097e16e24b4c969132649cc4c351d98d9e0362869c4d1046206ea6d9c20f1b6540ae24f902aa16b409c117509d8ae202dc85a509983e2073a20ac415065d411e016930c9e6705fc0c6812a9d6b060c15f47418e821d5a62ec689027211dc8234c578d1a3ad2625c62f1e3930ee25884bb0b71091e1658246986b0a5476f467d8ce219f4334919b1dd530be95e8d20984f47dc4f84be197c233d2564cac923f247f260dd03320cd0e2e1c6838b19e5304605e926297c30e3c72f4a8b871e396a52dc677259209f24adc595160915ee5f08a3709ea28d22bbc38f19d90bc625c84b30a290bbe75b8e9085b72b7481791bc84270ba407f91d90423174413d41eb843609da0f4d03b02c502ee1198a8a8173296c617895b18460b9c16d82e905ca306c61a82631822312c61d8c57184e2bbc11990ad05de0bc40f581e90dda1bec1088213017602e42bd85771e65306e52d8c2f213a306c05a90990462096c62e857314b630bc6258c57184e444c6085099a13a306c52d8c2f05ce05fc0c38c4b1876058c608823913bb054c4b3495b93ba256c84c8c2e92b7277461d909d18360b9c0bf818705d6312c4ad8c1093bb277452d8c2f1897434c61d4a5b9822315c6258c3a93bb30d417382e905d60b9452d8a5f0512277286bc02b02a60212625c2e705d242dc86b8ae7189631747628c1aa6b30b34594495b82c6054c4ad532d8c123f7a8c3c02d233a057c75e453d81f60ba434087ab04fe0a6415c91868a0716ac99642158a4e14f20e1c9b509062f52004c4d904c60754281876b1d3e1bdc0e1800904294d5e81890aea0c306cc03686a48e03051c0684247850e083c312859720c21c0412350618e0a1c348305355a05e02849824acf89060674567474f88e23e4a3a3c74f0e8d4d4e2708326a66310e479a414b82964cc29a8c0fd269f06940955323a6460eb29a6c319082d4d1e0a685c707c24d1a9a5c14d268d4d263d1872505f14d1e31c82bea68b138485f53438b9e10dc7855341899e15b299fc7711d914cf60bd8162a677133c2d853398aae0c8c1d653378b063cd2974c6690cce4ba299ac2a704154cce18c880b0cee0e9a998c14700454cbe152812ea65b1a5c995c2a50c314c7e1b3931ea653153c91150438a3215b220bc419082e062c33b83ac85ef410c17b53278636155c1d65325874e0ea433b93238316107a990c18508c54c7e2458392a63b18b423143c1874e0ea433883c08b8f05342e346318c6218d4262531b8a9e3aaa98cc0970759174e26f85d309894c5e206844d233e12fc1ee53158c7e129a989c69d0ad94c462a78f24a61f0e94917530d818a008a931c57d04293f562488656889f113c1f183df0ba62b5a5c8c43b00b114de32084cd0a6d1e5e7f184b120151bc60d986f08dcf00bc01f806883bb498c7ea83bb1721020e0df808303ba1b9c3cb530b85d21744340530580964c12984c50b0a0a1312983cd9b1b4a0cf4643530589da0caa981c5d7083947fe25c84b30a3121c68138228901b47fc8fc8abd0b2e2ec2400c80110be21c42cc880c900347e442e8597100147e62ca91f88b0f162c2c38680a603174c340858b083d2b265ea8ac90b2e2f4a97fc4e303a14bf62c0857f0d0149b60cf868f24da0bea97dc4d30b714be6288856c9fa7023c7e952f78a921d760df875ca5eb1b5438e82f2a5e717342e584c4a5e31a5c977c1ad054e0c02329c6970b56194a976c2a50a354bae14f87aaa5d30c64785818b07594b962889116a5bb14242878eee80b70c647fc40598b9e1072000c05b00020162499c93314494b6e1939243254313a43405205a40a4a82733d0891ccd4b4e7988164a59703ac07282eb1f5a065409f8ee6a543017c522859b14a9)) (q (ReplayFast.packedGroup 6 0xc3483387d307ca2154429813b0faa21240b787670a921fdc3de82c71eed05be3ad874b0e3212947fe816f0742102a3ead3d1279e4fba3e9c309061a419c3e987a30c4a130c25b835b0b6221143ea8f3d0342068c41a87c68fab0aac16382cb0faa200a3e9c7a3098612dc1ad85b10556211463b87d3058e0b2c40287d581da3cb23e9cc770b86165434286251e7a191c0d081a30f3a1f243de908d27a21fe42a4884c8f470d6c422885f0fa621ac63b87a310cd1f4e1ad808d0fbe2b143e9848d10a20ec442347d386b602343ef830b061a43ec3388309074d1f0e1ca88468f473e744168838811b4f340464489a64a2142046c35b011a18949e38846811b0d6c04687a30912121442f47a3908e121c41e408d86b62114184830d278e211c41e8685059a1654323879d0f461bcc39290050f7a20a43f98203040a1f0442187e3011a4f7c77293c906b62114423883d107e1a142ca921286b7056c1ad93bd08ca1f0c3e9820310520b147bb47d386b64c740c2830d1d264f4c3e9830906160ec41d487d48f870d6c1868e9327a61f0c3e983c50f5d1f0e1ad93d3277a1194422815b0fea1f0c346819d18ce1d5c36a8f210ffe3f349f847c386b64c740c2830906160ea41e283b10f851fd61ad93d3107a0f143e243e5908a0c24186881486b70f941ad82070f924f3c1dd884c86b70f949e690b1109e056c7d387550e9a216c1ad93cf0fe9216e427884502b60c24186883d18ee20fc833886d1021213e233846910791fd6422815b109231dc42e43e5908a0f9442d886918ee218c184830b061a4c94912882d106d0f9642783e5077221349e883cd0f91150e1e991e887cb21140ad83cd27ba4f441f285430a8a21243fa8c7708ce1ef442ec85d10db0a2c8a048158b86171440a43e590da0f349ee83b927a20b7c422815b109231dc42e85c507ca4f2c3ea53dd908a0c24185830d0f8a31dc3e383b9264a1f0a427d3dd109e210c1e687c0909f2114184830b061a0ec442783c310b621a463b932510c54fc67d28828a7bb4f4442783b10772210a427c84f078620ea9dfc3a1061234d2422d3cd278e2112952c7bf250f0eec1e68831279e20da912c3b5078e213a8c0c2c908da46027cecf9d078e21ba7cec3b5279e2142796c4c300421ef44148fab035a0a84180825f0cce1eac1174865852a4782430c2cd1f392176184830d1026419c4254835840620a23f4c2bb057a05e4332830082b71084796815a8fb30a14912415ba54a214c3f487d902b60c3423e8e450fd21f6423e883502b60fa478c8e58906b056c18688168fd3056c1868ac5254a218442984670fd2205e69e83eb1c891fa6210885d02b64a9441a8ac510c2214c2338865102e1fa40768803050a4efc08d9286a77f056c6f44865853e174495e8e8725ca3eac03393bb277e1f1a42ec85d10c94ee61f38d3898bb0c2418583b9249220c22bec2d318b902f62be80bca3f706940b190c1830604b20adc42102b62174796886490bb108c215885c90cb214c218886482b710848fd815b27ba20d6429842f1069056e25b80170376261c414846508420a9486080ed04ba4ee4288815b254b108c9f8415b884247ec184830b10a61f64431815b07720b4c4258867254a0e9a860c42123f64304210932f00ce108c3e28309069e14441e6885aa7d30cfc71853dd8852108c41953b986124ee41aa408d811a022c9ee50c1a182212c943806707761f1a0adc43110ca261c9f4882902b61b5438e8fe4a7e310ac9f853f5834a4fd27b9c3091ee54fd60768fbaa7e7261c41453f188420c2442e842910660d3c1a8851100ce4fbe42d83cd0f894fb631793eb8d2e16ac32853e9861a0fac70250c186120c2c86092490f8d43061e693cf10c5208686091c088070b7420187232009056e185830d1f3e056c41085c710c1056e0cd813902b54ade31186890c8d3cb6184830d21e51c3e38790729d3b0624340435d8ba209e210bc30d1c860c2c71c84b7002e06ec118821704aa381c6e3857d017a368210bce53061638e41848e2d19da394495b93e907420d7205ec0bd055a085c74e8f2ca7d339443208e06a56f13347284777a56e1dda9f3c14105754cfe374933ea7c301a46ba50b1840a20a24c9d0b113254ede22193b69ee714441a74d758612465c6ba4eb5843209e413b866f1d6935d69f09287003a12f465487e11ee6379c0ec81d31c9e35d49f381d09ee71f8425b84bd05320a947b985191aea075c72753e7896e12f428b851927cb07f49f1cfab25794f8625b801703754f7e2a2854327bb1fcc9dd883aa7b719bc3328618a51b1a5c9464b3189b62cc29ecc66f0ca14f5e0349188a7ab119c3c953d389164ef29e8c3090616492298ec30b061a4c72825c4210f3d20a618588289faf120c0ce868708463f5c82584a4a79f0c2418593b28f7b07ec3de53cd86160e5a414c397070220a29e5c30b09220e6a7aac1ad053a3d529e4d06710214f1e1858380a78b05e418053c388fa119c3d78ac50f9121b6346869110d94f060d48f548f7b07e43de53bf87760f3442753bd86160c3488351fb8b9e47ea3dec1fd0f7920b6184830d105703f421c84188c930b3432447bd905a1ef49dd83bd10554eee2ad8309061602841d753b98236186a9dbc39310812b160a18ac4a76b0cf4717522b861648ac3c3883ca767) (q (ReplayFast.packedGroup 6 0x1f2600b82671e4d1f1e3378667278a0afa3e2c55b246d1f0e2fd86050d011efe218915a8f7b400c9d187aa8f77154452d47b9879a23023d9c6770cd218523d8c5cd09dd1ebe5d68b3917662eac3888b088f472af41e488c08ca71a2480f82f4897b12f48cb463785a226fa289c1d71ae5130e00b86330c6e4c2225bc54f0d3a15b415286130a1612da25ec3410666328a25bc18b02fa3f74782812a89130fa472243e787e60f9c725445d859a2ada1dbd15f02550c3600b93088617118c22e862d09350c2600b818b0136027c0989047025908269748f128403080416882cf139d080656f82d312dd056e4a78a1923c2291a046cc99067a382a010d00102c5005e3d18017078e3174952401d867a378200bc4890986122425b83b7061a007401080170412080404683092342144c0ad830b228220bc232839484030c2440787bf2342080441887f1011e15240df81ef0de61c6c393420990521ef400e84bd03a2005c10487b900d21ecc0df8c7e891312dc3e58489106e0c2418587c2891312dc24487ca896f1e8c943830d002e0074052808d80d2056c6ba8513011a0c248c4861319250ede3f784b70f62194c1db87e08ca71fbc261c7af011912de24487e10612130a186c08d02b60c240278d75087a0c343f787e1096e130e8d087c6896f1f841db87b0861b02340ad804f1aea10f400e8021097a074418686530986023425b8017054a06ea261c08d02b6013c6ba843d254a144c0ad805309861f140df87b30f7a450423293c28ca7203c02987b8861b081c0ad804f1aea023421e801d004212f40e884b7061220dc28b8819061a06fc0fd87fa8987144c6ac430d9af20cf46b742178d3a430a010c08d257a085c01093e50119085e3de8faa804302340ad8021042e20da010c08d053e0c2418690670042144c18692d51bc900860468fc909860084185830d0b8e209411687bb058e0b1443786530fb91eee289815b06120c2c738922508ca0f02289c7c90a2602349f187ba8a270f1c28947c9896e1f2425e85130662145c00e8017061207ec9eb45438b92150a3e6c2c1045d1eee3e487bb0fde0a2440c47c9a79e02343dd851303fa3eac95e87c905120ed440947c98a261f1e1da87e48f87492491247c188fa3c823ddc513066220a400e80170f76080c03447bb896e42c425e85130662145c1849188876f0edc9e787e48a27144c046801d002e1e8c03487e127e602340ad883305020a3c14487fd101e3f2407d821924c2206c7d287d08f5f10f47b9808c8f47056c0468217887a085a289c4890a261f8440782891069144e0468489257a3eac9dd883104020ee441b4489811a056c033843d1ae9069e34b928e82df1a1c252408da79a069c9e3808d108a0c2c186881d107a1e8c2e3884f105a20fc3d7816f0f8206843c987590912144a0b7c1a7278e20b43d7883f0f46213c0ad93d110761eec24487591f4e0ee40b74489a78e023440e8141091221142e187a3109e1a3441e815b098612dc18687490e861e442a1881123ba16dc3ff85991c3217c411f83fa8f77069c9e3882d0f5e1e8c427830d0616023440e85c70a27125472241a7a78e0234184830b061a069c9e6881d0f46171c42787ba834f12249e5851309124f1c046881d1f2e069c0ad84c300420c241868217087e419c7dd80ed04551eee24a87bb01fa107c3338489278e0234816881c8f77056c186843f0f5e3992289c15b003a005c289843f27c1144e3dd8513003a005c184806923121efc1e688368f770c2418680fd083e19dc33384b7097a410a3d7d3c7107a39fc3d1d3c7011a0c2c186881d0b8e2102244d3c709124f3441e4765892e0e52244d3c7011a0c2c18684890f5e1e8c2448765108a0c2418687bb0b2a200443587c31c560e8442893d1279e1f341e6886e8f871654184830b061a0fc41e98867264a03b49df88508f77130c25b85b1061a392c18583091ea21f0c1e984bd0f764f3c425882d106214648f947bb8f76212c912882d10611eee184830b061a4f4499287bb0f8d1f0e184830b061a21349e893cf264a1f243ddc3cd25a91ebe2448765098612dc2d893c706160c3456287af1cb24edc72547afa78e211418585950f8512263b284c3096e16c4422830906160c343d787bb0fa61f542ca87df245211cc7228e2f07a60e8424488668fab0c3472c8e4b08861f6c24392288fa7130c25b85b1011a211441388230b2a11c472c47bb898612dc2d8808d108a0c24185830d0b8e0f04413881f0b2a3d423d7c4c3096e16c4046830906160c343d78f51092e171c40f93d1279e1eec1e688248f5f0234422830b061a165441385c7092d1d9626184b70b620234422830b061a38dc720859507da20041f888270eca34dc2e391448f4712342e3881c8ecf0e5c2494765861638ea3a7c5c5051617c23a5c62f1ef10d6e72f8e41071233d2046d3c7011905be8588842811b05bc04688450f461f5c2058829040a080c3ee83cd0f5d05be3a5922b158a21143d184c3096e0d6c2d882ab0042165423d816f045e37446d682ad1c4d1d2e185830d06b64f3424990fb0cca21143d1883d081620a4010874b01f61d9414e8e828e970c2c186835b279a124c87d8665108a1e8c41e840b1052204412387650ffd102e31281a327550f962a187470e9d05be42287a30d0a189416f815b0612) (ReplayFast.packedGroup 6 0x63c33c84a10072313c06e8c1d1d8246c42678c4703023dbc08d8c1104f630c437e8fd10e5a1cf46129173085e1e6a0c0cc4f2242313425081892362311c20083b7093e182c0c0819315b210bc55f41938cf24b940c94181926a314424e85ab2289037601c80d30302062201cc0dd18723b04015803881bb01b46144039a242313405b8189123e311c61c80dd0072049c61b8c5503aa06c40de8307001e1b7c59882630e5e30c261cc189069a18247c54181831e06048af812c986710ac56c4c2d86a2138428a4c2b896a1452606cc5f22da0fa489e8c1c8fe30edc24f8abd054a2de2339c3bb142d06260c487f11f2a454a0c4c189126a3144339866b093a451c3f8cc2b0313303462a8189185a3c643f84c2d8312063c0c0813098330a5493f472f84aa1cba606c18909e2454c7b64189986630648a78c551d060edc0c0818904b603740b18c13187a30b46064c339d0630aa616c1d702a6250a615c1810312058c6154c1998320604741818902c6096c615c93518a219cc335849d22d530662688e83126a3144339866b0302062424e81bb002200540b182c11832182c8b54c199832307e80381fd18e530660c0818902c624d462886730cd612748b5818f0cf244ac13f8c44982f12ec2db4c158606311a42dc3311ce10ede42d83b71861216e33981890582305462f823109a6216a60acc15048a30f260acc151d06307260acc150462306461c8c33048a305c7ca914e983330541db8c2b0b0a08c433c818f183203740de827d183e08a260cc18f030230643f8812c983f19cc0c482c0983330541db8c2b0ce606248a643b7982a306411d8239183e0edc78c8c16983f307c6169152876f0edc08f8c1c876f453c0c7818126ca0eda622c5b709760aa41028eea983330541188c19047a30cc622893518a2134c06981810312127425081bb0026058c74b90e7092a12fc80a4e97a2be4592357c3390d5d30b69b28c38983330646169153183130b660a93651865305674c8f19182a08d41198c18982b08c474b84d10376005474c867303120b048958f19185a08fc60a4e9984623a5c74c824304823e5460c4e999d2e08c47ca8c1f047e311274bd14f048608fc74b80dd18893a5e8a7823f048631148a78235047e08c40de8281185a1cbe33c818f04fa19cc0c4858521410d7e397873906bd304661b818f0cf209ec6188fd12286304274ac4e1065d1abe200879b0d5e428a749c4e30a2d3a0e9b2915289fb44fc27e4e7f8972402a738d151093e12846278c47068a446c606479b88021e6a732c43508562ee2722c4f509f2255a14bc297136138ee14a90ce926b24d4232912c926b24d47228e3b22613916233849d08fa11ec4ea4e3b926a1274241906c90a70eec5b647f1831e06043048f8b069a04a22a4c1a30856170c429408f811e15243f8493588ca24d25edcbdb08ce2f425efce4508f6119c5ef49b99c7626fc23589b89c8b2f542358bce9c7711b42418bde8887110c1f78bce9c6f38dc23e929c9c6f26e423389b49c5f15c42b98e2b989a3ee46184c678862319a6f0c29f0ba24af430e84e32016073c0978e871dc1374613e827f053208b26d9c6770cd2155c2a987c78b5a186214bd24d132905ee14b87c7245a09ec332817a8b5b16b42d284c49b5b40bc56e4d799ede4af47464d758ae6133432085270b421e0c37486f7001535c6267860b229135be31691be98ff173c30c47f38abe1fca62ec81d02552afe55f842315792fc6024918e9723143c28484c49673053431c9216958b053431c907b07c20afa54bc43d25c9059641681649327199433884c30ad925be0d28f7102c5243e04f802291b30714810486f8532416a436c1a11e7921ae8ea8f5890d340bc1d5930490cf138c270804d0045218e28584c30c62053a42fc62d0ca1217633b86690c2d1f2e07287ca90b74254895485589ca4a822e4c5c90a85214e14891b5211d005e00b938c90a3005c941484f802e4d82426c017208d18c600b86308ba7005c2e9414b802e052a0f4c01703d1212e00b903a9093005c96e4267802e099a423c01725e5211600b92ca9087005c46c4841802e4a8a41fc01724f520f600b926a9077005c90e4839802e45fa3c5c0170f1520de00b9074906b005c83c4833802e2fc2418c0171dcd20be00b8f42905b005c54b4829802e3eda413c0171f0d209600b8f0e82d7005c0b54823802e3bba40fc0171d2d207600b8e949037005c74c4023802e008a262c017098920661c48d70902b153c3ef48138b3611ec32347358dfa1cd41e746d9816a15cc36c47fd8ffa0e5a408c5110b9e10dc88b480f830e3a723a3c6890e8d1f060ce87c089130fcc244480585da264a33ec67f0cf9077648781dc882b13a420a4803813e47da0f5c29d26cd03fe07f81ea84af1a5412b48018aa64dd23ffc0171f591c261708708827b0b0c93940e9827a03a228ec19b0a39196e347865a8ffb0e74246837c8ff7372c3fcc38f1999025e04b8eaa8fef3f3410547f58c1616da3f9c1e704151fc67f28ef903dd1fbe39082fa8fcb0b0c1418db282f705ec18047e3835240e23f0c0fd17211f7e34e92f88fbb10c48f147db8d3215b2349c19f0d251f5e0c581f68e8f0b1c8e045c98e8e3e4a1f2c5c907c91f5699f81e28fa715540fb47d1854e0a842da47cb802e06ac07590790161))))) (q (q (q (ReplayFast.packedGroup 6 0x52c1be43218642008a038c52900e20e843989132817f207401180bf025945961cb8381144245865aa8289257a2c1a8adc2e9098a40a43c09218a2a7450455451519eee2a9a8a4d14919b9453e4f38a13050627da8a6ca27084628928a4c3891c05451e24a885f09352fc65f8805f052a4daa501ca03143e0a2c52a514589be17727c7c1ab22023e3a8a1d02904f544fe8149016a27b062c0be844b069a04b2898c787159109c6138812aa25b40a413f51218a5e1312887c17f031a04a2775c79b1dd54406077883aa1f719dc3348618a19f1384981505b85ce127c27e905aa18719ec0c6841ca16b14bc2e950b19ca20d0465750a38c660afa84ac66f212942862f38da4933b120c4ce50958a5e40a234fc397073a0d9c24b41078d3e041a847c5870edd41ee1b28eaa99f74dcc75b4cf999f2179c67d507980720cb23dfc01f014512763df849c9edb011c0e54ead9da6392274dc0311d363db222dc45b07b9311e0be8c471d5941d6814849ea0db10e49a846738ce6225a82fc299202d416e31984c4a05740ac2eb84c4a0af221447a91e112612d8e1e2886d87762d8a32ec1a110da19745d148d59262230449788d5048e239a824c9cd23c2300a823c01710b93bf617588551df9405625c9014a0870ee448e4627a0d2189a81dc0c90edd334e66985e519ad40e624d898f072d40b66f483f91bdd34d61fb83f51cb131d669f8c75067a34d2814c5d90baa1312230c14b08c1409e2078fb092473bec491501f8a5a127a491c3c51245405625f85dc9ffb17f4303849e9fb70fe472b4fb98b1a18ea7dbcc99066e38027d6caf9050e2d7a7d5c17d0316311c0944f9d90464faa525ca4b04bd375e6eb8f9d1c5217a470e4f9d8bce17ac7104f8b834a058a7c3ce0b067238025d0cba101c13b8e72d8ee3195d3dce0868119032902360468e009baf377c6ed85e51bad00262f384cb0011069e9f5866f034d3dbe34c88430ca13db618584948887380c7048d29088638127b4c6970ca10ed61da88f29ebf19bc33286169ea710f42ee47b98f722b6a7a8c21f00453d0e0d2873a8e6b1cd48ba4f3d9d220d4a423c8470b3d3cb648f84c49e4f0484087819480af00d426c8056889304440918194880f212c0ca44058186008a0b8c7590eaa1d243a68405080e19740b884489e1f108c3c9905725113c3601d91e49df306140c580d09ddf0dac03c4ee78c623a0a763c81d1d8d3b5e145805e9d8308c4115476180ee01d43f8451f8a3e1d8275ec5c50f193abe14c8c5e9d3b00ac88780029d331e041154c5f8f564af426f851890c7006c00c850510c52b5662f83b518be0f1c56a445988b23a0a74bc56924453a0e296837c944722641dd8a2294df0eec5374e71a4ea23ba717c3c924b11dde266863f0eee4c52715c2e70986127a1afc0b702aa00ac1af86c901c137860a5836900f134e6057819498bf2b0c1dc8aba98b3052462ac145004531461e49230989f01dc1bd478d837e0a343c6444b82fa112a287c2e901f60652284c29f0ba210f434b8b510c32142428780170b3e15546f04c4d95c640ca623c0e701de1ffa622c0ad194102560d58095032930f698c8f24947b28f41e3889926324e7251eca2b114a0ed498c8a3c98730db431a9321075d30de14c926082f708640bd4c31a3920a548e54c29905e30963ff81f6808f011c02181949843183425885b6983b3e148de83e0982b08f48d24c138b9e10ec30c4c118506468a606cd3d1a720fb46a14bf781423c7a567c625059a2b3a083c5cf086e1872067c5db020e221c0678023106a05240ca4bf19402278402f828b13c900e601c8bf090ab00e442a4165807205923e4c0390f911f0e01c87c290e300e443840998072026222ac03908a92f2e01c935e966300e49d6453f807214fa56cc0392201292e01c90b48a7b00e429e49b98072461a109c039042524d601c91d0925300e4980492580724612422c0391089161e01c8586923f00e497e491980724b6a42dc0391fb520b601c930a904b00e48ce47f180723af23cdc03923351e1601c8f268c3f00e430f47818072409a39ec0392051032601c80c88e5f00e441646db8072308235dc0391ea507d601c81f48d0300e43c0467980723d7a335c0391ed1180e01c8f0c8b3f00e4412451d8072180a27ec0391dad128601c8eae817f00e405f449f80721a020cac039032912765258a448803050c247904885ef066c16282f71f3d0ede0cd82cf25ea1472043c0390b0e021a189c29508624502188c8470c3106c601c8bf10655062682f89b881bb24945e583bb123100e66098c59071e30a462c85270072317c06e87711e2a30f206ecc2918b2149c01c8c5f099a06cc609818901ba313c48f8c47182a38bc37486db03c6135426d81e7201630920c9c2071175063e25d84b50a2d037601c8c0d0842317c7178189076e19ac24f867901ba315430a84cb0bca216c2cf8b790f0a019c3548e8f079a13f20c0c42917ed037625081892362311c19980dd007230342108c5f031219ac24f8679186e18642f4916116f1037601c8c5f188e303419980dd18b213346098c2900da149c0d98189093e046c3f88c1d00ce00ac4948c47182a00e462f8e2f08020c4418986bb1c5503762108189076e19ac24f867909422b4c5f38b9f08564cac8b04039982644846268189076e) (ReplayFast.packedGroup 6 0x34366868d071a5601c469653e9a6e215b231bc637155225b41698ad08c7718ec7fe43e987d2381231bc63716d60b544cb4637859e18da9f2c3c5113d34f669e8cef02ae32fa4d0d27f134134f60ac81531a793c8e7918854a73f484c1cb53858272111a99ed34b092d4be618d8363098948de0c1933c97e719dc84a484f927e0eec5f940c7818e213a277c54d09dd3e6e4fb939f145930367cd8c0d07f24be283ad23720e934de65f8d41071234da5f8c64b0c5a3a0c1cd40cb8196031c5f88228a523017c94889e709ee2b0a948c4fb252115ee2bd9384a7c7407c1bd53e18a5614b430182f08c2f1a5c30b5373a6e634fa9efc02f1f023f8c269861a9ad31a6c6b453dda436247a80fc52b203d4f5e4e583cd11094f4e24b839c912322441e689eca7a328941e38a42946b4b441e38a34a79f0f649bf4efb94860f3444f4bc9a2822ab21efc44d07bd245e77d891707762f229bac3c5078622928e6d2cf252922fe8e683cd077222fa7f6d11b217e155c04b4acd959a0f3445e49299fda24a291bc4fb26ea2e2a83ad37514350ba617490749a8b48dc1bc83770c6a3ff267bccf702a635129e6c76f0f3d123e24781688bb3176480553cb9d864da483353c9945e281c567894a8a2f12e42598516a78f16b487d53c58bb2176c8148363065d4f0e23e847b13614efe33786650c294ef61d686770ce2164441c53bba0720e72615c4bb18554ede1698b26a75b24449d5c3cd17a14ea64c689cf058e266a9d3d14111e94e960bf81629c8b39144eb84fb12a9270e4e183bb111147168e29393079a47129cec83907594e3651a83cd11354e165108b9b09ee2e629bac4f909ea28729b9ce5d07f239529b5c9bb09ee26f29b3cbd3146613dc5e85361852a3fea9afcf5716ce13dc96b46f18ae61bc2715c69d1c5514261748508a40f121c9034dd181f637426bac23b1ae9204e3438812861305f418453458c524ea2422c1a510890bbe17793048e9f1a3c3a7533f812202c2891c0312245088631982209e1306747844c398aa630e28b8c58522e102561758094986f03ec61b4c678d1a319a6b8c2511ae146962c691a4a6570d2c9a244158092105233cc1bd0cf120860cc8820880711dc2014083851a020a84ec3f12139315e1708c568de30c14378444f819a113a443c5db110d4b4e0d292d2a64b0eac817486d90da23c22bbc5771ca14c860a282c0a63b2f1c1dd8910a62b40e424d85910d3e131269dcd3b1a6b34d49c2530b834a3dec7634d3b9c9a394c1fc8d3a9b8f381c6d08e531ca235d46e343eb9a420fac6f2438d871a37a271dce3b15fe0a345bf530985321eaa3f7c6e50fdd14a62948396a603207c13d52fd90623e2a5b4d2fd16d20a449358a3696d328541498b68a5fb27a49358aa8a48b49144d052f987de392a931c37506ee12e400c81ce85df0d2417750b397020b544cd4fad8b1e4754783442d9f5a0a0c216438d871a334257cca4521662862427c0cb0329088611082bc8f8f141434e884f0f8d2afe55f828f050a2be2927c94b145e0b4c50950778d3a185a4bcc9a1051a25e2583c0e70259281607e8a0515ad283e9279262940b19ec49444c1898241da4f9ca0513e60a2c5074a1195722e6c59b8b9d048e2c1a260c4c105a60b14508507792b241dc4a452f5843e0aea17bc68f05ed2cd632b885f0929117622e8a98827b04f459a529da53a3cd2979c2c5167d4b964139120a5bb217c0a752d584ce3de2931cb29132e0b345b5505d8b86498a7cdce591f3630320e1d05d038506065bc842f086a060255ec96b154e0b4c56347af8f5e2af20e1d2d503854b6e4bd82d315f14b5623d847d137d4b2e3f080fd087646c40984b518b9e2d42952c631104e127a815d02b093d4a8e1338602a5431a6432a529d8cde40aa947c23105514a1e03b8376a507011c0e7527b8a1a131227ec4fd061909962e287070f22099411d85f0a4eb1a342cc921518cd49ce48f90508a7b143c814853ca4d70a3c14a805ea4b3099c7bc851d817214726b4c62d093d327e92c8c9f03a635a292cc1d903aa31f2926c3f11c090bd634782f4a16b19bc85a524981de039c01140cf85d2033a918c38f19b948b606483e2a457051441b52298a1e01dc41b51d185ce474237fc6ff0ef5489681793a6a43b152c2a685ad10b9308e0de81cd0cf3308c33c52178b2e188c32952138ada3c4c8ca4dad9b5a47aa8fbc6310f0947ce8f28e0aa3d3132c02b51e59932075c6b14d599ab2075c64951e1839e006477351dd945e120c4a551d198b211228e5c16702d200b4425435f87de0d7a837d06f129d47260c18079103d46fe5aa8b9d23c226928dac3e10f3d469615c80cb045d468e174881f00460654065827e989f052c62751a1890626a28cec617024e2a8a8cdc21920bd38de23e847b12b111e623c8e36a32f0d4c42a8b84866b247c2d84333866638b419a8e4e86670ccc9f44b95972a10ac5cd492992524c0c2625049a0922dfa8c7c5d709dd27ee4fd828b142d461e9d28a14a30b2f540ad8b65136a21945e94bf185ce0652500ca0117e145fe00b86508cff255c4a2828b129119b6336867f0ad9275623389d4a2e7012407e832ea2db075c280c4d90a023d1a8b5cc93068637aa885c667221544ce15e814e80af075c02b4731896212ec2d8452986fa114c1ce43a180ee)) (q (ReplayFast.packedGroup 6 0x4e3c79b882d184545860fe902ea29b01245208205009245348b09173246528265b48a33142a253410c8fa5141148ce024910b19524ad28b9c04906ad458610281fd06ae35e2339cafb0ce62da28a6c0491bce502c1ab92aaa19f0b0489150a390463de284fc1fd039d14ee29d8130968326d45b282c5168126869c38de690db45143c247778b0e0f72296c91f267513f627e914c831b42f42188ce882ff4fbc43640498ad20124795812f1f4605fc29690a30a16141484f818d097a0cb49a994150022006c75581a501e21f1c3bb836d092a11e4726418da14604bc0c689a10a5a01242b48205219e453c5128a1301da252c7d0925927f1433e024812f040a14b44d090a3031a14140fe81cd0a1615a4781857724b21f1c076869f22c1428e4d08049040a3a3c25e8eff89c240f2747cb0d09a23e2462f4abfa826284c4f38291145926866f3852d82fe3e8c0978f2b009215a410281fd040e26846bc850b0a0a427c55f84bd065a4d4ca0a801100363aac0cb81a501e21f1c3bb836d0a5a12549f5838b085e244453c8bd5179e2f344da8b650116100a55fc049025e26840fe82051af214140c681cd0a16427c8a68abf0f8e03b47ce869f093637561c59160973f24141dd8b9e9af34aaca088be785b606024d0c9a10a0a04bc285909f02fe01242b4856b258a3c6478192e31f3a039c3e380ed0d3e423c9c38b92934301249628b7901fa433c81e4777865a4d4c02283631d550c2e77f9352809304bc1028511061635e4024850d03fa0d448178f030ea314441028bef09360e2c57d867384a63e12209cc1924fa0c861dd8750809301241028511061635e40bf812f1e5614340fe820706a240bc19087770826127478c8253073a3dbc15d84650982125c7bb83610ce51dde50080fb1f0a09f49e280c32465104e0fe8205025e05fc185804906a20c8481785111af23cac2b4856b09e2039c84784131e32094c1ce940d1ede0aec7c28465212a49fc60c878524ce25e44d085bd033a0a343d686411609104e2888205040e0e7484a8f1904a63de47c284971c760d845f387768643141c288850d0ad215ac16d8a0101de039c190841325390126286851106160e5c6ea8569040a07f41a8902f0702012457d4dd5840a07f416d838115f535e60978e87283d24de5f3893697df3c647b74be787762f9c218842317dd24de74787778862108c49b430b825e14341858f030ad615a4286850702fe04bc79582050abe08c407380ed06a20e3478c82531bce0aec3bb8413211d1dde32b8777270e42f25f3d011077610ac5f347779bba37546ec87771bbd0c2e097850d06163c0c076849b212a3c647bc430b825e0c2c28681fd06a240bc8b98f03025e05fc79585070a2214342b4856b01ce03b41ef909521461314a0c869f01f609dc6bc8f78a14708143c0891f1afe428c6f39387217a374a8b9c1fd06160d44097817f1f463cac2868f4305b63c0c28385110a1a15a42b580ef01ce0c8484a902a861705fc7d1812f1e56141c28685690ad63aac1cb835122e604c40d2941d1d2a006c24a908f0615507678180e7092a104c18550958a0e14344218631092d30ce02f843118651dde1f687768093425413e818b00925072a11c37309314cde173905b0cde4b943c082bca4ff125c9a590bc864312fc1b58321283133a693f89a0994719e49414327a60a0c9a4fec0fd205624a433b933719d127ae4fe8a19050627aa1a2c34519454a960d686a1060144de88587aa94834e3c98944fd885210bc520418d8d3a3f242e88619226e161427e417f82fe0634098509f8d3a04bc07e8ef10b9e4dfc609817f0b064a9484f54218cde172c972541f81da2802a0eceab1d29506e51689f7050e279a7d1c17d1f4550662629145203d4dde9bb88a6a82f3ddc339541589c241e2a09d26b16be0a4c5535411961a10bc71d4eef80463bbc262455d893e1e6c2ae4c339866017a29cc5391e11503e1d6809f200d466669083f71bdd10563cd84c4864f46f4193919909d209f213cc279082a09daa06cc9b03a63592664c55b1991288651091f7878a2262654cca90686393a664c0a103ed319681184c498c7319463181d903a63322209c5690ad62f2c20991f6a81735646f55409893e21542ee5407a05209e26abd2191e9d330e64881d71aad319666b8c6503ae330a946d3eb0cde4a32a02c18503ed500e063822ea80340bc1a85325a64a3ec2669ccd319b5011e0239006820b0b6c0e5902f039a041498153fd818e08b25a9c2c905aa2d4a9f8c839074d4ee61e688a6a4f3130421293f109ee26824eac47d08f627525b5d27916d542ce16182d1168d26864d08b33059a2e3a100c20121662ab2886d3fd16c20b544ca4817a21a082a31dc5ab277e4faa1fac81707ea4ee2303c607123e18ea9ffc39d072e114474153a996be13dc5ae50db968e2dac16289bea17b42f49d490db17014ff616882cf13613c8e791832ca7f7114c24b53f9945e0b4c4a553f7a2822d62844c6dd059e269a733d0891cce2b1a560cac7158242248a853f388ce11ec5df53bb8ffa4eea9f8c4c1084a13dc93f4e1f9c3e159470e43ef87de381285ed0bd27514fbe1e283b111e50e2e1c58e57071e33ba493c83d0ad9214e42988f4909f213c1dc83cd124d1dce3b984a69ec713dc0ad4d2d89623d8a695cde1092d) (ReplayFast.packedGroup 6 0x167c7ca89eb12de19ca2cfc0830a0a142c02485ff0f0a18c41f284210ad249643c643e58172020c024856924b217fc715860908760814288850b0a0a1e1431893b115820f947ca8f8112de4e1c00890bd214a3eda1f2cac101061414103850b009217fc3c28631084215a492c8e2b08764af434f859f092e0e2c1e483e49583020c282850b009217fc3c28631084215a492c8e2b0c12081428889790d3a459480f830d0f022ccc7ca8e67046a2b02599c0830a0a142c02485ff0f0a18c42b49259040a14444bc869f0b3e125c6ea478d840a1a7c24b859f0f1915fe8a7869f0afd25e610289790092108497191c692f3020c10289791f2a1a7c28880490a0a4cb428590a30bfe10842b480b925c638ac2cf8a0f1ba525e68878083009210ec4bc8f81002a14440248505265a1a742b4908f18a125e6041804908761444282932d04be0f84102850b0d3a28242b4940d1ba5090e2b48e2a8107020c12182050d3e285c4bc4b2fa40a309c02f4aef997e4b1c67a466d81ca03ac0af87ff1ee5090e04182430cda0814577495b9e32217a33fc95b0cfd2be671d8af895df0cc434c916b23123c4c4938327140128e68be931a942f44dc500466d8106090c34c8f130cda08144bc8a17092a217c51c8a010f5617548204a398106249c1214a17a06a19543d5862d0c564b1457d466d840a25e412180830cda01249f78b0c8cdb1a64789839d116619b4245919700324e7a50ac7ab140125e64bc8205142a4b8c9194a158092108493349798106502a44dc3c91135256e4bc82950512260a339c4971819090e339824300921084102849b0f1b0e2c50a8a39129a28cc1698fa08ce71e341218083040a318c6418c9f0ce60e4424d8cab03a635da339cafb16d219cc7c28c1d1d6a126c85e8a3118191e36121808300920814a0584211bee461a121c243010601242108205040e22cc885839d072e1eac2328a01092e0d8450b895b0f1a327a50bd3770cfe280c0b7875f0e4a0eec8028a1693f727ec51f424386fe020c0248421040a471a11bc5e90bd6340211ac235048608dc68b42359a6608d46e14a5f86da1252504c8230ca106c601c81950362026c011404d903a01324adc2c1057a094c7b84867a0521eaa3a8c4e126591b6e2cc90e28aff284c92791dd1eed104e26090bd19d20a54146895a85ef269417b8b36832343ac15d818510cd020e2b58569040e012426880830826146421f84df09c240fc0ee84e109be4ce41d38191089611540738f948827020c209857f1f0a1eac60e85d50db61d447ca46db8a0e134402484210ad615a47b8896f0db628247c080150459282610282551ede126c1c58c0d14122f4c5b289b510ca2f522bfc413009210e4283808309a208142b5856915f628041c0857f0ea303b43a84413809210e4041856b0ad24b8c05c8a5f1086104c7bc8f8504aa49ca52fc0b91ba601241a3850709a21084102856b0ad214b46f78ac9036e35e4507869f81da25ba209c56b0ad2210c7bc8785123e4512041c4d100920e741cb808323fe434428c843f09be138481f90e925de1134225801f26720df2041c39709a201242b585690a0e10e404188431ef23c6488792730afe09547c240838a0e13440fe856b0ad2020c07d915b0d3e49844b780eb1f01020e0418049068e10e4283839d08ca0e5c268842103fa08142b5856909e2081c50081b71af215fc06980ed1e32448c84a8497262a0d842de84130982505a209c20708251e366748c19051a25e48628b048827104c7bb8b7712f21a1c0ce8f090eae1b544308a5f165e2ccc3c68aee8aff443c8a694188107012421c8507072e13442b585690172020c42187851ef215fc93982551f0a5062041c0b91ba6012421c8507072e0e74268842103fa08142b585690a5a37bc0418c1d22b6503434f8a6d81da3e52041c52d08ca134427894190f02161ca068f9501da088493f84c119d24504346859514da020c582540d9ee225bc61786db21794fe61e4901c98cb20747ae442d88fa4502145c42d0516017a547cfab03ed0a2e547828b154d1b6e36d8c64a7df46f421f53c5865a41e400c814e92330cc44598f130cda24648c443e59236244447288d312260f9448a5397816a444a9c3cc2f2576074c6b95353879222e2962c3750f0d4ad63b78c2ea5574c4c823c54b0a9a411a6fbc49b071919163228dff0c8637da5d4cba9077624325bbc8ff07762dda94ec8a9112e0b1c44a4cb9a696124a2e6c5cd2841321665c81d51909472690e931298a337b46e98c5119a105be0d0816e8b3f142c282869d0bfe127c318859f27a5443644b93971151407692d901d10f92af68868abca05b40b4690401d9bd600746494c519a4237947628dee9447314451151c7a81647248e39232a4cf471c8e45233840e48cc44d51c9840e48cc8a08896924f1a644934d4f83164722636cc6d03b2074c6a7523399a202b4649514d8f02247c12f427984aa09e2474d01315c623a2867ccdd1c1a0e447044d158476091468a505ba28228626bcd05b0cde35e27a8cf671ea20af26bccf67057a087c1608023030606140264049a2e6453402481fd040a40bc91992671af23cfc5868f2b219e04ba6bcd267009245340fe9233040a45cc6bc52679bce01248a681fd205e4a5c919810522e62de2867d10b1166433c80b52338d3a))) (q (q (ReplayFast.packedGroup 6 0x3176076849a863b004400d831c97cb213c2ca8a9289033a242408be484c7018462e40bb84c602ea0e4c1c91065315615d90eb18a924761d883c512391206744848113b548367988f8aa4133a541a8408795c60aec0c28086989b313472a519d878a23b2865d3e514653be60fb8ef9184938ee0fe8e1286370c6c9ce4e1780ea4e72709c353205e01221afce1b1c2e337c709835f1a5d35a65f5892f077a2ffa336d2cf21950bae175866c8aaf155c71d42e585ca35a2080c101279d116603b8458a16b19dc85a4265850e09928bfc1ab24511b6611e86d88807066c2015119886249d2821c69722fd32f634b919c8c4f0a0431349d593aa4462549ca93079a410a602c31d20dd274e60289db08d6274a3ebc21d205209f441787d6863b0c7489d4af3985e2b040ea8d72919b2bcc1e688cc938722341e689d89037060c0c5881a9107270c1e6888282b3333c0ac81571979220e44189c2a3bb4aec0ec8ac0980b120c2368c049a3f19a41804ccf9a3e37640aa8cce9a03030c2dd8d01044d353e6a7827aa39b497c93451c78976175490c51a580c207a2568cad115520b1c54e518f80ca01840114b778cce2dda8c6cc7305e2219a616cc2d06ad37e60d09208969b2d346554235846a48fa114c22b264208a26f8cdf91be217946fa48cf852a0a344674e1580622092708c0c7044d23b693e926f11da0b14446496992d2017a6cbce111c2a365c0388d66988b31146724acb88562b2a1d4ceab0752155c1965083a23a37525a3c185189e0ea2558d3f915792abe1d5902f21052a6641c8eaa951b46345a345c995322ac454685c9155d425684a82a89f0f3e1c70350f9802a1cfe39f84bb21f145961fc8d28a29f06141d683a0a29b0f0c1e2893ea277243c1d6511d878e0f24463507b85ce089a837c023121e41ea479c8f311f539de5d784f71761390627290be9c6f224c44a8247115114f629e82a88ba7174c56b4dcf844e16341604dbd808a028a6a4c0111f01013602680229a6321dc1e689709a3705540ac8d3096a738dc8374b05960a38846a482391b9d26465a989db059626425d6ca550906255a5a3ce41078639da4dfcb47137d2c165828245047a36f2582cd1b047634ba4d5c3dd0f3d121600981ba88eb1a342f8446f88de26945c98473172d11be2378bad08ea26a2237c46f090a26aa1f4c3e91c1d1efe77088250f7e03c257bcaf7160a0b144c24c4198822eca887d0ff25fa126a874cbd308562f32865d1cd07864ab254dd3dd0b6d25ae54d8aa7058a25aa862caad165a0b244cd5095a052038a841c3a9074e027c95f4923887a0aa248bc923122d411e100813d0b16303233dcf350cf625fa654cae321d60dea19fc33f195109b6136826f0572203c0ca4b81a1062e0492b89b097030b541648b3e852f0a5c5c093b705560b3414b504196ba2f0c16989ac92d3487c9224805978a0b544d7445d99620d0c72e413d88ba25a4402813c91e70ee41e688f288bb201422e8968937f26fc165898a9f67072c7a78fb2a05722641e68a2a9f330f241e388a483230aec0c181909d6b0e8c1a94b4785aa0b245a34e79a6ea4e32487c09b121d392e554899705922ca2723c2c31311390e7c68f49028a45c2720d18d1cf22e6271ec2991d21220e1dc888281c7038c1544e3b8646463a71ac49b21fe35da6eacdd5158537de8a088ee9bab0f3445d4dc397ba04aa19fc341067e32b25eec16102be0652592d1eb18123ada57ad1eb1812419a4c1c983164a0b3457a4b45968a26f41668be4962b2d145ec8bdd0b922c526bcc8d311ca24542e489129aef047c7c5481b80f2206a699c2c70ca5345e7258e411b9a02f46d443839c7a0e0c67843f387e63822680c58d20250ae60ca82b927f9207e40f827e99fb18b49d84c8182a633f2628ccc904151226612820a87cf0f9c2444c4d9c8e0fb472e4b81a5e62d825a6cca707da32c232cc65904152b9e9068b8105862d321f3c3e715ce0f9c7294c4383ee082a620c46b17590fce70383f31c1d30fe9b78eb7055125fe07e841b0cce25fa2c5cae32066162a244ce4d091239622c5c2bd0576162c8ea4c2784420aec4179404981f0d4c81f4951a1962542523c62f10e125fe33786772055254e127822b01ee04aa4a8c1cd1eda469433c4947819a25fa4a2c94512a2254c2e489469417291c1668a0a98172b444b682cd153930268198ae31e0d1abe7038d631c02382c6dd86af1c092dde33786770cf640aa065c0cb04552cce7fc8e91199119666648e910cb12b9e1f68e42959b313485b4979959a24661e1938a8b3f3f44748834e8aff0864975919a87cb12c425c84bb227644fa041ccaf072231a2024c08307ca4aac04183e515ce4e3c21d84210cee2a5c10280490b3e25e434e92bd123215fc7338c9e80930f940418b33208e1d2c30f85fb00912cce1f28083257a2ccc0a0896f15ce19c488e885c9667020c1f28049087a10ec34e82050b3e25e495e8919229e2af464f4ae787ca4c4c0414ac19cba3e6469f478d996238d419e8e5c8ce707540ec8c808b3f020c8e483e58106012430485ff040a142c28285691c5649641f2859f0cea443c6058ae71f2a1a7c2609315188631046078d95181230fc1c584cd0c7e020605680808b3f0f9404180490ad2496430485ff08760814285850512f24af43c286312762) (ReplayFast.packedGroup 6 0x1ecc25884b5187a1b7419644598296081c3368397073a116403b9195092e3ff47b44087814a06ac0fd820700ce043c1408047055202bc0ca878b0292021c6b3809316f2387469289328ecb019c88d91a909761b72302c0a50356043c69c40a5808e06ac0528133a51604c2052c04703564a2c09581fb04061d9410382591e0a00c419f813320023b8439984b1247a181419592831c16479410380a514791d9602383568dbb03f4759937e8c0b2af47ac80928aa7215419642139266391406b9290816347ac838832e812b195c960409392d6024692a82cf1c8d021e75b8fad1b59011e10980671dee011c1098067035604cc058928b0122024c2258f8f1e063e5464840478406084c04a8207087a0bc421c860500ce06ac02393790161011e04a81ab03f6084c0339001008e10f421c86050dba081c1c58347023e0a0419884211e72154c3b286a3230a30341f08087141e343470483f91c1d0256101821300ce400408981ab042610f421c86052306019c1a98039170a12c49258095205e1b74103811f050210841c587650d460cd48c39185232e4dcc60693b10c724d7c9b5847d24bd1d962a986568c0b081c03381ab267e3c041cb93ff04061d94178837d0c0a1a8c3cd895f89a214523b2c067035602c404982031e024cfc1038353232e4e0430286a28dbb084c03381ab0266080c2328207050210848a08b728aa7080c0fd9258842702e410986dd00c601743b2843b040e02bc2248cc30cda2d1c2a98c3c901f081c4074945892a0e2a407d24f14691d9610191d30eca2e9c088843f212632d410982070a3602bc3c5849508f237a49678e548ecb48b45d3421383f602e4109460589160e72109c20712be10ec36e805d00c602bc2248b210356257c21d86dd015e04444a2878b126a018c02e91d1089204748e989a70c0a203c84892c9042617443b249a78dba02bc08889450f1611244af91d3084206ac5ab8c890426174452d8765a2fe269c3b24c8984064f4c0d3839d07ae119494b92ea96af02bc088878b089210ec7209399134e4f4a590c51726562c82407caf30bf64f4c1ce85a30b520e5c407939d25bd1816720900315e618143e18f230c960e724a2c6dd015e04444af843b0406474c5ab820727a20444031805d084247443c5894496af081c05287bd14b628f24a2d015128a32f45ab83c7191132f69568fa1078e284a590c39718f2453a4d3ccbd101e0e7236ec20323a610840d582071e0202c4048809308961b744d38b2122022b54844828f1aba3e548b54d5d9f424aca590c1ab0162112c0498091040e4404979495f974e044410191d3040e10fc8498cb5245a257c58683c718622c845c5495f840e10848e98203174e0474088843f212632d4916851b12be37ac692ce45085a41d24afc51b1266349466b8d5d12be054c6ed522da3a6044421f9093196a04741018207245a146c6f58e4519a234840a98dd2974f06ac78080b123a6112c0498091040e146c101842103564404977916b25661b744d38ba715aa066c1678599258e438a979d3d10dba269c56a82cf1f414bbe5008abf064e4622975d2dd27ed0f5e1eb828f050a2bfa96ecb0905122d62968c4831a154b3e586907509f613e4590c289164136fe0d78dbea4b3096c8ab90e709a6305c00884bf0b0a073c84a4e459c8a252c4d784f71359474e8e98127035649628e9c203024e0a0421082071e020e7423291d2a58f3e8449952c1a4f24dcc85e4e77848208cc6e649339cee24ca849c0af212601743c592c103a23a4425d84eb1d66107a960d09300ce06ac7618c1b018e45fc434522d961a0f1c9574e77a58239da759c1ab0f1648b260dcc1b1d8536fe2d3864b0c9a5022407c64d0c96203a6b3c9e71426252c51283b714511b4e3698eb2801337646df8d671c4e00247114a0b9416253a962cae321ee125a956ca1b1f422552648c4b1170932366e58e5f1cb635ec0048dec98fb31f46508c9100123232955c07706f1361e304851a996b46f495e843e8ce719cc65a81d31b0d305e2588c1686e70dcc24a5287a1ee4b7293fc23d1c5149f693e8e5d099a396a93ec4c90996397a93ad2751a81495692a899484433a941104e439c863cbc2d95275848a397a937c33f214a12f2934c28305222c8276bced71529330e85f8fed0972313a64fcc9f1985499e28d857b15f637aa92cc20724b149862299286a4bf388c64e81d71acd490e80181f71992490a8a4d1491c194966099866c872333c472d83911ca949165f9905e9cff3e1473f9142a02b49141e3901512a939ae2f58e6aa4af180c28d524f877e4b42110c221098941d683a93a8a457387464d81d71ac9373e6e78952829305249155245945211b44a5501588da2932742c13f1d0a40549f1523f831603444875153a01a5002565cacb22a548ce42188b2a167383c6dd823d1a512b2e565805e96d742cc5b552318ad6407a5c4d14111e126764ce8b889cdb48c47064d8388ae0dda659ccb31b06075c73652299b4e01b467951bba376382a90fc947072546ee72e8dc91b4a35d472d507b995e32941c48c689d33422c78f48f391e60f348dd4d53a0f63a62683cd07047a354a90cc23b048a341287ec49321fe43f4206920095a7450445c427f95a60eec46041038cee47ac13f810326e13a264e383bb1119144e95d85131581)) (q (ReplayFast.packedGroup 6 0x18ea661c05303c12a762188b409317011c1e6888092db392c54e898b058625b254ec2c5059e2a72660ccbd21b6265c34b8b2905922aa42d58b34997b32f49288996997b0b4c9ac4cb9866646a419f4c91920a0f145c94c8981ba05fc14a889c987b05f40c5812c982f146c7c4804898170a6c1084bf7853a082a5f7c569227501a60238068974f352480346cfa21641da02bc0ad00ad1afe01480ad22061b0c35f86cf0d6a4ae406c438789a213841a383869293072c14c8796810b01b437586c10eea42ac04282cd0429250e4a182d505a627924a1c94305a2252238bc2a920ce3c1c8f546ed8cce1a8407142d7a15a0ab4376871705ad2e8668a8db91a4d2de6315852e96e701241054b5786361f6a536c047122d292e0d289349413199c9ec49eb834a123e03291a48637134418d43d787ae27aa18dca0914da11640b4848f21162dcc18d80471fba2d1c0438b790d2e2d5c9f588490cde18bc314843325da37445254b79a322011c178851b0a2a30ac1a684df13564e741ba838127590c6e53692372116116450480471eba4d3c309851b0a2a30ac18d891696e7061c9d24b5789c63e725a3c64d0c9616ac3cd8514909321249f544158c9a192c48f841494132d1c65b8a0910863de428685070a2208145ab84c51afe16147c08fe3002248dc5b9909503fa401a5b9d14303a201225abcb47196e28244218f790a22416412d8b57069a47ea5abccb71412210c7bc86990a22416412d84bf16ae14342838ee9009207f493192e496af2d1c65b8a0910863de42868511040a406c0fe900716ae0124835825b20b242525abc34b1d312d1e65b8bef1413081c50481dc9357477c4d54a0994da422c268854f0d320eb48b084e110de282428c860b00912c861e48910960f305c2698f2c948f195c32a8c1709a6208a51ec90f1ee528d61939066941f18348354173a15e40c410a415d82e6029c0ae49bf861a4efa4d3c02d025925fe3b783e684db09b4065496b896a12c48ae486f808e20de017893a906b04e47c847cb8ae602d45d0478b8842406c2788507068e0d342fa8bf70502073c0244765a2822d72387c69123cd1b7690483568cdb4e0c6bd455da03e1572302c8491ed1176629381e48af71c3c80244fd9c9a480c72844db8b2a48548f14479847a469a22cc49102d110ce00a801b00d10fae01d80a2812b02542198e6087530c8c20e4395830a48fa139c27303990e161f68e0485ef450450d41af94ee06fc58741ab89f2301a0c4c189198233da0c4cd2f19be055470d4183870a38e20a4c697010e291c7b4413389ca3bb202bc56500ad04ae4df8c0a819f054c67940a59e8e35ea04ac4d709b63602033c60900b9011e05c804680c720c4096405d98564142023c06700c6017402381ab014a0424072809523950296033806300ba011c0d581e8812f3e5c65c4095906a2f72043c6690ce21942033c0470f96011c010c1ab0041011e05c8095012e02940d5808700ce081c0c78063008e02bc41a851b0dba4cac02e883709a24e7494683a9073a19b2057c0f7160d02960438fdd0129025e0438095040e019c9768fdc812b011c0d58133010e011c0d5928b26ca04aa043c1fb0292021c052806300ba011c0d58333015e033c9c78765012e02543f88077017d025602380a5029202bc19980cf0eca021c9c78097012a186c2d285ab00c601740d58207025a45e407b903b017e41bc1b783a903120e2c0c183c717a1060e1fa8e4c819f02940a48047015e0ccc04380950406019c0c181090fe2489402380a5019e021c033806300ba06ac10380bf0f1601dc75581af092e0e543c3818907d5060e05280af010e080c033806300ba011c0d58207025a21bc0c180f701fa390488d90791fda12ec81d80bf20de0dbc17b87311b7e11e41c583eb95f615ec6fa42f790de1e7c9338af925c505260438095014a018c02e8047035611640a4861b0b4a1b7405f903b1e32019c10180470c363cdc7b385930b56018c22c805d03564ebc84882f68753125c6f0849a85ef0a5c10382f7075213f41f592dd278638221f5cd2b1e2d0ea69e48e1d03aa359217bc3a91cf62eba0a4c047014a018c0338087012a081c101845900ba06ac0a480bf003e3c64096886f01fa424458690d505ee0ea61f58de685ef2894538893327422c220a4c0a500ce021c04a83a905ee0522237c2770bb2405a17bc10904a606e473f4149812a029402e8067010e0ea40238063040611643f8810901a606ac58680bf0f16052403b8de3072e2d545cd846f05ed0ea610180470356081c096886f01fa2c3412f91b5075111660d5818b025a039c41a4095812a029405780a5010e011c0d58063104a04b407e818300ce0ccc83c84b11fc5025604a8087008e4f7c05240958406021c0d580a500c60254412909b00ce011c0d5812d01f60a2c07e80f7040e3f8c25a92b5075324cc6f54095815e0292043c0a5021e046c033806300ba011c0d58087054a0a840578195029605248af824d012a081c49991ba819f019c8d484b100ce446c8d484b909763acc4bf4095840e4e243cf8095128e4b9a043c203035607ec052810f00ce018c02e8047010e0ccc057902f032a033c154896b0ec9033e9d180cf2346446c03b83a8810f0294033806300ba021c302818508b225ae052806700c60174023915f1fc6) (q (ReplayFast.packedGroup 6 0x76c0f081bf126607f454347f389f6078437287210fde0f2447a47ef8336437a378cf8b03d20184020844f083206046e3458d939a266c4a78885135213ec347819f0fdd0ece1ce80e8871f055c0a98cfe81d31bc4126858d024e00bc12d8259071e02e4150812101d201d403b8f2681d34e243cf80e90046010435d844f02d2251a074c79f01d2069c1d9844d12890ece69a84fc871f0e3c66e838f1c1a09341d9838f1b76365435c80b51cda133402386b9005608c415080df0d921b34374877503c61fcc764438f87661ae412682311afa13343208db11aea33340158153071e05ca6d8cccb0c82133401581530f9636326becda707661ae4126823119e6372c681c153005602d42b982ad1e2203821d9c24d0d72096c1188dcd016a383c1d98db11a060ab4015815301c21b2437486f709563d021d9cda919ea02d40158153215a0ecc07047ef8fde0782349c69325b207825eac04703b91bc60238381024e0a64017824d04b6096415081210de207f42eb8d7d00c231540f48ccf034e126c9c490cb162226d45ea8a79037e4b426bec0691e1a0772378c2a102420a941c08127053200bc126825b04b2196410586f11276146c19992948de3079c1c080610b3e31540f481a71afa0d2c93e8d631c16383c6dd8d951c0613643784d7d8662358c7008d9500e2380a687c33112763e1a0c8c701004505160a28190997f079c0e646b984b2350412c8cbf04b609646a18d7d049a08c41c78d0e800f02b401386b90d8e01540038ece9b0702b402a4d0f9a32343c10ac641099a149c10a877100171ba437b8573001535f612c8d28985b3c6c6164d23a05e401c1a94cd59bde07546be4c75811a1e341228c74888b2c2c0bd8b3a8493092c12482810889333e9198f789953011c8414bed897617dc0e84b6b808e453256ac075121e0de241ac0b50ae62fb233ac24d1e0d11ce2398834857319d415c46618cee19824a4c0432131175e01f89488753175c1d44145828a4bd2568c0771b0521be1a5886e8347068c0238df89577182429649f180323782494d0c3125116367528ca88573163415c430b89c20c2a4edd33310160d8c5bb850d221527665b58ad08fc712343f149d1898a0d9c97249c3864e2b72323c5e90c8d268e2c990a2930b0d8c297419395762b541dd819292cb3e6c4f3495986f6385c1ba49439286287c4f882cf12b105660ac8ccf19aa054c691488d808e3a2402389c30a2214344ed888d13a210e407e831925d24ccc8618363125122360238e890856170c023888d03421a342788ddb069a0d1c7fc8965079a276480d8959200e24ac75e804913460a744c24ddb8856170c023888d03421a3427889591256268c0d68ddb0a0e1a842868569203607fc80389651d7a261407d829d1db6456c7c2812d00ca20042024ddb808e270a610c4bb184136fe151820a9b731a3434a8b5e9b5b23b41e684249b031a749f44d67887e04b26aecf992055352691893e09a7f00fc03446a7806e1a9c8534d399b92397423c8d3e9a5f02b48f44d2b865a0eb2693c3c924ed34968018cc92442490a68ad0070091343625881ce87db37bc6f483ed1bc90b9e17382ba96f315545bc4cf798e60bc4a034cc3941204f2660c69d0c3132f65f990168c8b011c105463f8c8a377c6ec863f1bb90b9e1738179030a050470a4c3b808e4cd25b3c1a5087a3dec598c1a51f16418c8c78f308e231c445a54993834a10f4096812f00ca3dec40e48e99cf230148e244c3808e310a15fc3a5069d025e7de84c3012e23a408580eb008e03940a08b310ffe0a9c5b382bf1326082a5b3c29f054e046c07681a5008e254c74685890c2a1a7410544c391d2042c59880eb01ca1ffc15382e7008e180410584c30f092d56397884091d303b44748b418282340415d48e981d6039404b8141034a4af4743850f0ffe403479b9012812f0504173843b16823ef407280eb1ee6243c827809711d20f842e3903709252d060d28b411f75090e2ff82429683413c24880eb02820b9c7b980e50ffe03b408f81a520264f9c3328d01257a2d0494143f19c92397c1f88d40968330ec7da4b29841a3f2254ec5650a6d299e0678d4084db1e04136414b82960f8a1b9c5271d9a3b221b5c36b06e525f68789028843b08748e3496d8c820b5a464c4d11d2521262688fdd182d09ce33786670cf209ca330c66704de354a0b8c42307a6119c0b88fa6834f21240d382c50cc22a745b346618cc232f486d8f791092069c162804711e232f486d92330f430f245aa46619092069c162804711e233047ab896d168225f459487a118ce07f42de86610eaa299c464930896532d9c42481a7058a2a7602383cd11e125f654e8849034e0b146608f5712fa17143d0ccbd21b625b45a085931092069c1628cc11eae1e842788926953b21240d382c519823d5c4be85c51682164c9af87a0834f069c5b38047079a2392495c68f052a24aa0d3c1a7166e011c1e488e4834f330c2788cbd21b625b40d38f5710922ca40cd8f6f25ae164c14a8a9d21c5330e65e90db124e25b20d3c2a519be069a578c5ab0c0a069a424c849008e2202424c997033e25b465e90db1092249c27892d719be3d5c347829505f61c7c371879115e248cc66189a495e313c47bc85930bde16f42e28af10f09337e2d592d49093262c5b3463b9092) (ReplayFast.packedGroup 6 0x1be292806f1e2a40c486b42a384b6035493e837f0d7203a40ad80a90c8205cc3618c8681530dfc35c824d04b6373415180291c1e397c67a815301510abe0a991028547096c0748cbb194209346e6837f0d7231bc0158153055d00861bf80e904b60ecc01082a318de096c0748cbb19421ae41268dcd00560abe3778c8a8547008412d8e5f1c1e1ae4014824d1b9a0ecc1bf8cf501531bbc6d4402184621ae407483b305461afc01080d525520c82039c0b5005203640548573016a06d42b286410052132c36486cd0d961b4437b87750d521e2423c85350b3a0b7c15882ad055e12a425685250a4217842f190f50cc6014403986a48547008432086b90d7e00a430884cb07660354126825b04620a041ce84650d8633343e5834307ee0a8c8a082a116c11b0e320837f0aca4ac488146bf8042184407486b9049a326464786410aca1afc3b886f708f20ab464346bf86fe129a010c0e9195e18441a183b304b21afc4d48021120a02b467946bf8c221afc70686430d720fdc2ca80e9195e0d0c1508281054a1b0a363c1d71af51b0e8a08b5e8d7f184426583b301d21ae4126825b046232bc6e5834300523ae435f8e4885470a040438fd50fb63914151914113291afe7068da70b160ab44c48fd5167d184606a8e5b01aa03a465680d507660dfc35c824d04b6096411882810c220fdc7058cf10d6f37242b9864118a6133488186bd0d861b1c37b87690ef634e460a859d1e2a129c15885c50d1617d429091348c231ae401484cd0766035412682311b921f2c3208e0a8b1b02d486343b384b60ecc67a83b3049a33341d98cdd04b2299c1d98cdd06fe08c435b455d86fe13640eb86410aca1dcc87a43738aca06d41b943b384b6035493e837f01d21ae412682310056054c9548c991b7638347078e0b015a06d405a85730aca34bc6b183b31c020dce26b8d9506060dca1d9ce91260a09841cf873485370ab46d741db83b6055c0aa8ce283b73204711418790361074981866f25c9035606a84d109c2061c1528518830f08c412c825b0d7203a406a838703b64e2470781871ede0e740ad8f311f16125c81c84411c0a02dc36941db830e081406a825b030e13841c384d101d2093412c8221073a3dbc90681da82b700ac0ad41dba17a40e43cf418781aa134427082a50a2903561ce829b01aa096412d824d0d7203a40c381db1f160a84210837f0502119410382311f6e0ecc0a986bf19e90ece8a0858c82b700a463440d587660a6c12d824d09a2076c15280d502a2108410384f105020e741cb84650aba3dbc2839039092e0d9c3188361098a164415085bd033a41240ad892b10a515762108a2505420a6497540d587660a6c0ed839d08ca0a0412c825b0d7203a42ae80d502a21084103837f049a08c481c863d1ede0a8430886bf02a638340c88c99010302046ca46bf99ba33cc66686b7842a332a308c61102a633d2308cc451bed1576577815308a3493470743b38536108412c825b049a1ae407484d1030e076c152820709e208c415082991f160ecc4ca887f135e252c4bd819f0b8a24aa1d9cf8b040e0a047b78507111a0e741cb9039092e4d2c1b38631098a16442de83b3217a33a447681a117450ece7068c9906431afc66e429b84b2096c07484d103b60a941a890d1104e0a8425e83510a32137c868828106a22b5c799900f0f0a0e741cb83ad08a21194741801f279a06049fb41db81d213440ed861305360ecc12c818723561844300825b03f60c8405c879f1a760e5c94590390aba016467e43b3a6320d44994432183b6184c07484bd06a24aca14dc1db054606dc6df86b70c260a6c0748351166631e446492570912007c9ff41db830e1344074824d04b230ac28a8f3918e6146c26f804705422d6c1ce8397185a044c86680d103b506a60d4816283b706dc2444191899a38320c3c18700ee0e5a0c3c18509a203a40c384bb097e14a41d6854f265214543098350830f0e741cb8453030e061426880e9273a14a49ff919509724f84301851906a20a6421c886c81d30a84074418d9c66366c4b68ce681d303a414c802f0d72093412d82590462049c02382a5021e04841d981db0f3e4e2405c869300c206341a58e9103d206442c5820b19920c8493c863d0dca220c0a98cec8dcb0fdc6e68da919ea397c0a982d686434dec727418d824e0ecc0ed825904b61e7c05c938908ca0a9402380e9049a113c793908b0dca4d2c245844d098223b4674818d03464b843af8725186a36b49d983208dcb096409381db01720ecc12d879f089e3c9c845802f02421a4c15286e5092e28246678c2b13551b9612c812703b602e41d9825b0f3e00bc090834f0d27011c49d844f10b516361e4887c83b70ecc090810f054a011c09380e9053200bc027824d04b6096411882810de2076c03081910b1a272c4e6899b129e221427b86928b1b011c140825904b6093414c80e9024e0a940878121076600bc11886f103b601840c8820b009e1b942c68ff9113e290c1de8a3a8dcb011c1058e9119922a4a0c8c397199e263c24b8369032116360fe8ff90b1a23d45be83bd16d916366b487ef0e3e1b8c7b081e083b7011c027858d0dca2d645128bb116121fbc38f86e303b607840df893303fa29c2372c0470dca011c1e4889e8dcb1fcc58e8b7f128e1b943908726928f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa60068d41005633ca010c479222a1bdc0148783195e1cac0938e50801f162c1f8400d8016396c0008f031e3212c425991f1001e00840068033057a19bc332811f0c2a42a472840339c1a396c08f8e510bca017c9df9043130e04f2010c00f00023c0c8f884b11e32369c70680b90016396c0108dcb27ce0ab44f1803302be05846bb811b0216370c65789490d8d00ce7068e570cae190c552402180023c0c25a800b1cb625ac1278d7b04c233cc9148021023632ba007c0011e0647c425a8e0d0016396c11d8dcb224625ac1278d7b001a40dc007402182a2009c7a386df0d8a0082007c11b053e32bc0eb9204801b0004061803101e1002e000800b26ca00340b4800f1cae383472f865724ea190c4ba400f8002369c9b2800d02d2383467980b91fba32bc035800b1f02009400884d10c16307c0378d7b1b9600d405a82390f9e418436480d8801b00047068cf301723f74657806b1f02005400884d1001a182c00780331b96081c11c8c1f040a369c84a82ad1d4a02b445b400d80024d9470692751cbe33cc035800b1f02009400a80111fba369c914807f1b96340c00683f723f2184c728407f9b4e06cc7069275195e1cfc6bd8035181201ce72483f1060e02dc86c406f80023e0400a866109a2003c8958d71008e3d946258f490c3e0614621406ba6ca3502019c4d10002182c019403786ce0ba2019cfc30cfa0bc420a400f8cc216146b8864d0c96127c4138eea80174d945338e0c80030004007800b0951003e005807300661ae4190802902b602d411880371c660e1c72887990f521b2c13086b51d2233cc6bd8035001e360a01bc321006e0c0c00586b90052056c05a81b519e648a435286bd004302b403e400f801601cc19080e921620cdc1c38e32801b09346d3400b82b6000435c8033001a1e24362823100e61344037855f00160c841578cca801b08c435c815b000200cc03984d100de157c0058321099a190416f802909e215cc05a8021050216742ef868b0a361454178833109aa1384006806b0ac6003a035c4cd0562148c36c400f801a13342b981b500fe45d437d84af0a4a366c01b81b500fe45d437e872d001e0c5418b806b073e170c1bc8c49235d01fe17085c5235d00361818d9a801719042668573055a149c23c800b0df21e0c375859d0bb2177c006851509aa1b62037c0330002056c118806f0a4e002c040406f84621ae40ad832100520004019807f0042368c6658ec500de367c6ce844d092a113403980210636124a03fc641099a0fe40ab87ca80e7056c01980010d7208c40708cf300e6340c6d3407381c208c435c802102b60c84000803304b6396c2c68e5119e6054c01480b5036a09647ed83f1245205547198073081a38fc1829325070202b46bd807f006a1aaa0aac23119e648a40a98029016a06d4181803723b21ab2070c25b24fa056c019800106421ae411880e102aa33b42c68cf082ab19040a9817305ae0fdc6d040e1800200cc320815b0d7208c40708cf102a60b5c6d240e1800200cc12d927d02b60c8401086b904620384665852700161dc454e40e18c8200a405a81531d8a05cc16b83f91b3e368c0708d9d00df0e2403740e18ae606d42268073031a03841ff83df07ba007c25f837a81c3135c18186a7214e01ac394851f06f501ce206807281031dc429b40338066000435c83210052056c12d8231016a33d40a980d90d921ba48568da880ab3cc415d403384b6397a000c00104b6383a000c0e900023edc000830f0681000611886b902b60c8466e8573005202d412d8259006601547058081070e4e247e380e10d961ad4056800081031ae40ad832119ba38347008033005202d401b83031b2a418435e910280ab1ae40ad832119ba06447068573005239b42b28d2f1ac60dcc1518e00806739b435c8cdd03220c84014815501023832000c261000201540e0803325fe358a0aac63d0d72008466e81551c12054424d43b388564b821a0c32106820d0c7038e01070e382a190c0e919320c8435c815b01d2096c65882310ae602d464382ad222631a2190c0e9195d093615683b282e700ac0a987ca82b703a41268c8f0d7200a40b9824d04b637346dd815b02a633320b9c24d1b95056e32084cd199a1fe406ac1731b1902a604387da80e70f7c00f93168043096c01084650cae02a435c83f904b20c84321815702d2273a010c0d500e6008470586b901aa054c678402180e600840ad42df87ee00a441a40218d72054c0748c69095a02a401080d50aba0d4c71e8cc482b701cc25680a900420cc406a80e90d72056c64c82df19b912b670684a984b2299a1d9c71308f101ce03983218d72337406a8e0b1c1a03a464c815b0152008419882df86a6159405691e91ac60a8e81781e71be63652039c6b901d2056c12d80d524fa02a4010833106fe093411882a3199a33c46348cf319de190475c87cb19d60fdc676839706a610342b2807307be43348f4801b17da3312151c6b901d202a401080d5049a096c12c8231054632bc72b8dcb072e02d40ad927d06fe0d5c1a980ad064218f474e80b907e2113420683dd07be12fc00f80cd05be4eea190c0b91d723924226840d07ba0f7c25f801f019a0df416fc3a515b10a8e35c80e902b6096c06a927d01520dfc126825904620a0432082a3195a37243e583f70d6d) (ReplayFast.packedGroup 6 0x6b407d91668e5b011c07e8ef11e6a04b40208ebf10991aa6292879e8c3f17446114571827205da214cb95085210d45ec43af85d218c429a4303860638b21b5cfcb092d064e693819285470d341038609265a10cc15184df09c20b7c9c8903e86bf1aa42da41838e5a04bc2b8883d030640d43378cdf099e105426e806500c2008c18d836b0a5d060e396812f0ae220f434c820706160ba437b862d10863afc2708433005e060c5f78e8283071cb4097883d0d320ba41038843086600bc2b8862d094201a401d930b19be133c18584150dee138450281811d7e187c7e6823103060ebc5f881a706bd15c61038f6f086615c2396c83d01da03bc073825d14121a64103861f05d218b44218049022a3afc0a7867c8ae3097c5048f7926123eba207c40f0ae112b62e884ac8e57004400c801b0cf917f62fe85ab1e32426c4b745fd808e17f42d185a90d2e1cac99a882705d2192c78281688e5717f434b85a30b5220bc174864b1e3205a2394c10b10891c9e2d385af1071015628e8054880b1014980457d81d603820fac1f50af909c67e882708e4303ec0704715a2ca383a389cc910e130efc59046fd89ee446237dd3c323422eca0c1c1831c991be673393e715791bde26783d509891bc60d6907e8dd700b403444dda3fe434499d84cf20a2137420a46e583f23f020c1c1831ca11b7e032806110623b1a36cc4cf0c121452369c73d0a7d1b464598ed08d4f203435346cb95ce2ab454f82c715bd1a9e3538baa8d93067c49546c793b2377a361ccc90c891b0633893631d551afe7f0934e84c7004400c82628d730a944c943459f1604fc598433b81d604240704063834a062c01d809b00c50ce679f834506760ce46564345868a38c2014c0290d71172e0c785cb19811af607e81a501c2269c7784029808e1af4105898700511af60148047116220541dd8a7c8d6f0d1c035834d009100a635e8029008e22c435b83c514f11ade35b80471dbe1c8c3ad89df1162067c35e86b9150e0eec53e854f13b62a042e1842b076624ac23284f10ada1f6c4f78a8908d62a0a35bc6bd00521adc54346bd950a011c1e688b08d77198c4264035833e00d235cca71008e0f2445846b7852a277a35acadb22962ffa356c88507762702355c1a30f591aa634c80548d4f2d64482926d176119b609392e30cda07545454693a06a3d941d382e50a6902e605c86928d4b02e479346818172500a33ec0b916a919e605c8d488cc702e43b0466181722c1a321c0b91495105605c84148c2b02e45a34149817205222a9c0b90aa509b605c826c8c2302e454d460781723852301c0b91c21178e05c92828bc302e474245d981722f722d9c0b90f7d168605c8eea8b3b02e43bb452d817214b22c6c0b91575161e05c93c4836302e40d8457d8172328a2b9c0b913f915c605c94088abb02e4847453f81724ff229bc0b9282914d605c93e2818f02e40634525817240ea291c0b9203d148605c8d448a3f02e4951433581720cd205fc0b9017d13ae05c8f72889302e422444d781723ff226ac0b91ed9132e05c8f42898f02e44234039817200e2257c0b910a9059605c8164895b02e43e444ab81721f0a254c0b910e1115605c8454894302e45e5449f817214fa23cc0b915b1101e05c89b887ff02e449a43f9817224921f8c0b90b0d0f5605c891e876b02e442d4389817220921b9c0b90e750d0605c87f0866f02e43cd432181721e1218bc0b90f01032605c80c8862b02e435d430b81721a02183c0b90c050c1605c84a085d302e424f419581720652170c1f325910b7e05c86990c5a1e6a159cf8100223452158c2b1076a39c2158c3c91ce10abe5fd8c0116fa15f44e542a3a1a24cea12dc9d508da11f42418bfc84b3011c6ae424f80020c02126c0b92436161a0e4c18b24c90706009876c836b00b439941b381da47ea0c8d30915f506362aa93c682e713ac0e44161847208ec6a1415b81720394075815f1479055e05c81150e5d055602388f081d3169c2d784c481c302e40d2840681bf24bc1e68bfe819f4be454c40b7874a0e5a055c4c700e502960d281e88113160c8734081800225ac0dd407f8172181c2da407d8002097a039c0011fc501be25f87c721a101ae2a78ff9281d015605c927280a3153c18593b2806b13ec4954029840a29a2010c64b0c9a19e2007c4e31aad0036006800f1f7a33cc6d38e0d05020004005800d001e01540148dcb1e0e008403582b31cbe39242b88d41016e0fc40a881b31cb601b4015910900e61b2436686d11d3e1ce4360878907aa01f485d80891ca2049c6578051015600d438489e080d70fc454f40338e2a1b32014c0551c1a369c156800f02a200346a080b519e601b401580d90d921ba437b84ab03c9003e0068d411b4e3834000800f00aa00a46e582ad019e259a014c00f00aa00346a0800b1cb600047838e49016e008472f927d07e200a401980df0bca1b247288e9f024e32bc01a9096804300040104055801a35047068001047249d46e58021a2ae0054895400f801a00040078e5f23e2426c8ab8f2f002a008414f85b31e923e345078f308043390c8b8860d00a9003e57182ab001a3504706800b1cb600042c984cb048a003c0108dcb0052302472480b722b215c406f8e570da21e2489485a0806b098413580a48067017c84e829f1d59)) (q (ReplayFast.packedGroup 6 0x222e4eb83cd11150fbe1f78e08914f0dfc4a2489b8d364a1a2f0c1430bc11056267841490430cc465c415d83320572237c0fb08dd086610c82768f930fac0ca47b186c22aba194c7b108760ca223fc4bf0b0a44fa1fbca210f92226a1dfc04707ee2f542328a8d0a9e0efc316869912e60db476883d52682131416f87da877f0efc1e483c5173a11ec5c943bf904211fc1df890c9043246c23d89108d1342fc234d00300910fde234820707ee0efc1e38bda88d30fdc1df83c9122a119c48843f787ee2e5c2338b9287ef0f141e18469120e081c5dd43b187621a245d68a5512ae20844538a1d12f60fdc4bf8a4e914f080c45383cd040a2942410ca37078a25d2344c97b040e229c1e28821146d0ec61d88a55008e229c9dc83c514a228dc1028a1d130a1a221d8c3b103fa29440fd93b88763011c18d898904161a6465b8a3707623c4c51f4989840a294465b83c3146d1a26522847b0d1126164108a5505da0b44169939500be4fd44ab48218d32081c45383c9077628b451f92330a9e3c4c7bc8337130a1bda344cf77040e229c1dd8a3f079228b44ed849c87ef04e434a8207114e068416986891eee20841fb8a4492ff081c453897f14aa0b4c7bb83c9077628b451f854f06c20e9c18c849c92ff122c31692a092f729441e68975808e229a4b6c1ad253125ae0fe8104832306445b4494d91a60f3458948db8312128a02ac66f00aa2822431c05f16be0b3c4d747ef878e236a3e3c3c916b91da63b48b0115660a1c5c54769a4d23b5a389c2f91fd21fba2fcd2350b651736283927a83bb46646f3406f80de17fc0238ebf064217349ff81dc8b9b011c2858e970b9700bc792406f8a1601cc037454b896e4c6a0d9c651093501be0d9804702f210cc282869d1fba21bc37387c700de408c95e854b045e097c3b4839711e106ce0238ebf0866142c34e802d0236047408a810900d224ec18a8059129a06cc9ed83111982172c2fc80ed0ede094c15e814f18721734930897f0e2517e62858f02836700b40348115062a047408d850b0a0a1a742fc896b097e148c18592e510c606cc2dc496b8a0a1a744b3c5690ded253602384331d7e046c0168069022a0c541cb811d1fba3c6412980ed0f8e4f6c1b39132871f243c011838f1d55251e331924888b7160c22d4935a2822d82495cbd5040e13c42888c8921c60372492d007257e15b2399d07d071f01dc0ca412b894604ac1c78c550e66350a21bc49b181a0e2c9d6432b865610dc197491f8a1a14440308c1e923b247498e4217887a085a478ca8d27660772471c5510a9e47ba132c2650eb11a263449349256d237625d84b5039e44b2468c13715d1139e81784e70759233e03e90949163081c988488d808e4212440cbf31a9d21de10282a890db0d8c9f842b985720c82151c2a31b0d1b9e02386e690b7018c19d4445888a4a944c380471036216c28d893b0665216e0d681311de603e4937481b805e00c40974445888a206c8fd4855808e00bc6874445a54a261c023844510aa379c28d8e1d04b207540ec8d650dce326a42ac1ad0602199c4c38854888b06b41808667083a261c952885b056a06046f38047088a1fce3f9890a888b011c22283cd1132243443f828d059a23448cd88e2888b2f0c51589ad059a0a34222485b930e0ad442d81ad0602199c95282b5008e420c023841d10da0b54438c87f079a26b2436ca2f052639946f3485b900a017a40dc1ad0602199c4c382b501da20342da881b1c4221560c0841d81fa1cb420e481b835a0c0433380eb103603b46808987254a146c0d683010cce03ac40d80ed056a16d440680471cfa37344b288551de606046ea82331bcd2156075804700d224ec01f8ad7030236146f381d51cdd1f964f38a1313ee1f94503484784a63e52208c4e1082121160108730906b42846d4482582d23184251481b9db634fc3d5481190ee232c45b91f9159d1fe684580e08fe70f345e0429b8cce19bc33b901307f1090614d8e28847f090411f8d428dd73b843754057804e13241a1805688230d1c20847f186c24cca3f7c68f0d12301a3e7cc9d1c4607646ec40cd819a482a3e6c3cd17c51f2e1a180ad12011f261df91f68f374ddc467879a8f874ca41d347bf80023e02111c22300f91ea621d876e8f37229c47e828911b91e6601781150cc602fa3c4c3970702128a19dc33b01491e1602384d1005e01a4749851b244600ec4c38c428f074d5c764477388723d4a26dc43109b51db61b5849a8ed317e429186f68ec3056425145f58c96193417444a38ec21dcc3b6894d094626dc2e18207110217d44cb8769077626cc2a79141034224ac27887db03851db62518783136d1da63b087850ed21dca251c4a30ed91e161028996894717d425147738ec21e144d98207110226f440a87728f0b081c1dd88808f07108c4da4781a00601aa3bbc267093d1dce1e489a48edb269402383c91101128e4cb8047110203f4251894d077626cc9a189bd062626d2083c1ad01fa0a9c9a192cb020d17d60238881040a0f344dd44a3929a128c1408295137a20443b044a3808e22040cf80fd077626cc9a1880b0d2a26f42de82fb0e3e1e441e684a3137617d4278910a8ed30a544a64761931626ea39fd14113c91cee0bc87cd04bd05e60bc90c08e7300040d94735a1d210c42118bd88e5f) (ReplayFast.packedGroup 6 0x394c2f58dee81930654064814a85170ab44ee423d8c121cc436c423b88720f8211ad16f1109083e23f91048363030c01380f081030004040801121f106ae3128d32819f033c9ce41a98fc2041c153872c82cf2ad438583b282bf1a5c2d58c1282b7282440540d592ae08d2066c02712dd02f614c8832816b17f476882670da1020e0418caa80af017c938805f25022e3a019c5c112fd0096215906518d60eca006c027034a054402382ed130e0814066810305420a740a0909b09a6455c83680cb002200942108a0f2272019c0b48fbb0352308431e869b017a124423285e103a2035401993ad1af22c544bc80b519ba00346b18c9900ae382a05ac0b5079a2d0a05ac239041e0ab458989f909ee344a019cd37229202d411c80d900660b6206ac7fb01aa00342648dc881ab003406a8ccc8283040c150829d0502033401381a51ef608144c38047028205a4845848d09223eec5988603024e10e4321815b06a63a440af8aef2576144c05683b11c6e22420afc8d50f720f345fd8bf518021c4458d415b85e213441a393bd0ff905060818027034a3dec1028047028205a48458e350d36194436089168283033409fc027068904c639e860282070334075c027034a123c4b740cd834a03341808669008e009c4b782050b962232066c0cd024e081414e82a1130e040c34d8a47004e06947dd908b0c06426c0754103819a049c102829d0542009c4c381690b6a009c0d28fbb2116180c075c0472106009c0d28047160a0604017888d127602e420b40cd853a009c0d28fbb02d203ac24880cb130e10fc15085b52116180c0d4820523860544023810325221ee456080cd081a15bc6788dc90b6a04c46a18e751b5e09049cb413180be20342ca808d1dc60b5c98341038b6a040c076c0ed1a8634a411d8d1c820716d449981031b9a203459785990b3606aa081c1611a5208f470740ed81da37041228dcc81db08e493f40eb840a03960238a8c8197009c90640bd8d363ba201cca011bcd009e07580ed037612c478c80470196448c7ca80e5004e3f5432b8a0902be00e408f83051546243c4a480e3040a245a01ccf1901da009c32b815f01d606ec25a804708023dac50480871faa12c406591231f2a03940d293c10c2e405c0988a011e6a1cac33e8de703a21cd42448de30cc60122013c0eb01da06ec25a84b309623e5406580e5034a040c08e810d023e00e409f815f05d6176409885e30602263c3328027091a2b5490090fd23120e0494f8a10804f040c09f810d0bb2124c013907d1061009e09f849306fe03ac07681bb096a3dac0d28103023e04c4180866709620bac0af85e302b604342ec8039023a12cc7ca8f190196448c0a88019008a0df481f8331004e32b463e8c93194a323c6438ca71cee02f2013c141004e2cbc754402798c6009c0b38c8d23e61bbc6e4416798da36420a0c141165e07646ac41419c1e37bc73b8d16827f00e407580ed037612cc78c81a502ce04fc0a18fcf0f0e0e6c5ef8ac91cb100e608180eb01da06ec25a8f190196448c07289871f921ea401c83d70262050470483851c1d050608189870262039407580ed037612d43d48f190196448c7e4803907ae3e54626811d169a10f41a18e668263047c08e80eb01da06ec25881a5008e057c17585e316e500e6081843d01ca03ac07681bb096a1ea44c3811f023a12c478c8f95019606946e986cb1cce0fb400e815f02b600e4195410381d603b478c8f9501ca011c081898702621ffc40b413181da3e5478c81030c36042c08d82810196448c7e4898701d606ec25a83050bb2050c06683e726de1b2c92383570f5d040e07580ed037612d478c80cb22463e5407281a50206046c084813103623d6c0a0840701c20f9c030803f0d9621544c7828b12f5050608d91230ffe11bc5008140836304c4081811b01d603b40dd84b5019603940d28cfb1402050408480eb0682038406680410831050608d8f19030a19f403a8de320fa2b2436341318206042408d804701d6081422280610dbe15f442d907d122d040e0768f95020604c41ab8444826303b40818edb034a081407581bb09623e5478c80cb01ca042c098884b106215f403a8141185a06c20a0c33906aa0e5c406835b142104c60768f9501ca03ac0238131121e01141aa90848263006408580eb01da06ec25a84b31e323e5418285d9028603341f38fcf0f0e0e6c56493671cc62f3a081c0cb2246039407580ed02061ffc098810b05522364394413181d603b40dd84b11e32032c8918f95034a04c477880f902820d5c196410381d603b40dd84b1034a011c10581030a760122081c047041603b478c80cb22463e541548887028240bc08186ed0ad9050619c8355101a1be44c540cb81da011c06581411f2a082c459901282830504076829d1681050614d80cb8282039407580ed034a1ffc80982bb0a1e18cc065429b8282039407580ed034a06ec17384b116820a6c2f187aa931f3a043d5498b830238824c4c90d079a2f0a4c2cbbf08ce2eca4bfcab3058e2a824bdc5b5101a1be46ef4215847608524bac4bf228a148a1b2c365072d189e83486271bcd11fe25a847e91a30b2446849738a9e41ba031c0631f451ae607686b892af08fc5d04945802627c2151c34d054501be288806e922b134463948e3840e238a483c1f9205d))) (q (q (ReplayFast.packedGroup 6 0xd3436f849b056a082a0efc04701860e041c58239004610cc1a6801f26c6077c3e283070dbe126c5788fdc83bf0e2c1058c3b0dbe077a11cc04706964cac28b851b1d7e467c9b740238186011c1c0838b0046145c28d8ebf06f23fe41058c3b001a077e15a849a80470d34061838b070213447ee802f00e6018439c8947004630f4134939d26ba077c8c6834d1fba030c1c584d100e61ce411c826998562bc424d42399fa2030c1c0802f008e0184011834d09a201cc7ee8947187a1ce41c5939d26ba077c1788f390f4e1fdc24d41dfa7d6508c5c840c3808e245c546834b069a3fe480680651cf2030c0238a8d1cf208e44a6891706963fe414381bf069a013c27881df0dc21c1413482e705ee20ac07e83091fdd0bde5eb83cd12250b9e0238a8d00ca1efa143ca7b079a22ba11cc047151a245c1a58ff9069a08e45fb8ff9201a4af456e87351bcd08e60238a8d069a08e473c4249805e1efa11cc047122e2a341a58ff922a60194061c9171ff20a041058239129a03ec7c2872f14b6030c89d4239851a261c7c141a9847212a20b1ca43035225540d280270492286c1438a5302c60ec42058fbb1419058e1438a530492286c0b18a4d03522554521825906661ae414089ed0b364492143c0470352255414383b10bfa3f5473c4287835225540238249206e28340138a4302c6293423388a50342177c3c9843118ee1d5417b8a490e9a0a049578c1b1fd625bc8fd91bd06b20d244344249835200344aa41638352255401381a50286058a0d4ca43008e22943f687eb033206a452482e70762109c1438a0d08fa1e4c3ab86d50f8214e412489ec850f0b9c1d88a43068627b42cc80d7035229242138047114a06640a8870f08fa1e4c8eb80250eb2286c143874313fe0fec7aa83d107a60e145264343835229245218047114a05441a18a531fae2934562835b268d0d0e7e68a430352292417383b1084e11f42bf92af05ed0b9e0d48a49148611f421182e7068627b44c391fd143627fc7d387590e92150c1a24385829a18e422f85c706b7126c1b093928687290c0d48a49084611f44c3838485cf290c0d48a49084611f402388a5033228341a189ed01ae3c8417386d514361d5c1538f09056a294a1a1ca0d148606a45248423008e22943f687eb046214e4124ca531f9a3e9450d41a9808e22940cc8a4308fa0924529835b13da0d0c0d483b10e1e1e4c2cc91d70eb2286c3c8869b035a3d5418089ff050246ca0d4c34306b627b421d85cf071e06b40d4438f948611f41c2ca1b059e3dda1adc24914a6290c1ad843107620a940af435b8492294c7e68a1b148611f47d3875f0e4a0d6c0af8385255e3b7a1c2c24914a63f3450d8a430afe3e94506435b9f9a286c521847d1f4e1d7c39282811dbd092612489ed06863c243af872506b60a04150875314350d6e02388a504920d0c3f581990fda14e450689ed148647b44ff835b07a24dbc1d891b7255e06b41808667266235721adcf090eaa1d34942834595c629321a1ca4301fa011c217843114560d141d84249948603f4023824907624dbc1e88343085e28ac1a2d34323890d0e7848741240d0926521859b01ae0b5423e8047114a066432e8793050e1d644ff87030bb60922199c02713250cae519829517a50c1651d829517d50bae49788f5052a227a173cf9f1dea3e9a16cc1fd20150ab68c483330662011c0918111024e4a5c75f82ad005e1b9c03483b500760b6484d915504ee0b9c8e488b1124e0bac86e852885cf082c6218ff90aaa15642d6830485b34624198802f00d200ec023833302460ed43738127252e3afc15682d90416310c7fc85550cee217429487ab05d50b6616c91890666049c8e482e6860b14a4175c29b15f50b9e156833123120ccc0238127252e1b9c88587ab07921e6a16cd18906621b9c0178333008e049c94b8433055a0b642449313142d0b6633b885d14290ab61569297040a0a04023833323120cc48c982d7805e048c68f8f24855b0ccc093918885370e2c93083808517208c34d86508483133c0338615047908e611388e30c050656817806a8297011c49b414187d2381a095c02716cd036e01386ea817711bc848400583f2080c01781ad0282001401f86e70bae402c3cb8d0d21220ad425c80fb02e644fc129872f047610dc042c733072d00164c38141000a04747078d431cbe36a467a8153005602141a68be124fa39742b28782810b1e147228e5c800b050405d829d1c1e046c6a18001000a1e7c769858b1b9a08e46d4828b19e9001672f8073096a02ac0008d431b5233d401580050d9a2f8404240059a8600ac0a9800501b60584059822b1b9902ee0d6802f0602199c33287ab032a3e040dd84b50452373415e812b1bfa362c7148241017504ae0d683010cce1eac0ca8665005e06ec25a82291f0211144c3814103f2080c095829b01aa052c02f429b80c21e6415f85f8825706542228061035a0c0433282b5028200bc41f835b025a0a6c06080c508c6096c24b839d0256389a14dc1ad005e20fc0968195028203c20cac1ad060211140308669040602bc0ca8109128e00bc1cb838f122d06560d683010cca02bc33387ab130e1cec6158e5d130e06b405783010cce1eac332873b185630f4017844500c205e41b98f5104be0ad40a091b519aa0ec45058dd68297) (ReplayFast.packedGroup 6 0x58c14980a7053a377a053c0290276272c03d8adb05aa029c0b18b1b048e06fc5a5814d09aa35b2053c0a707ee029c9788054814f2fec02a813b092e261c09d89cb180211dc03d8adb05aa1ad42da8e2680ab01545d78047079224b202ac047125a04ec4e5819916fa01ec56d82cf02c60a3c17987230dae1c6c16e8a9302ce30040538bfb08da04e402a815d0a120cec358847f1635029e0b38c01008e24b409d89cb16fa01ec56d82cf15260f1410482dd0fe21ec452c8ff517ea04d405380f482cf011c496813b139606645be807b15b60b3c0b1828f05e61c8c31e840317fe15240bb8bf505062fea053c46508b6015203dc1ab17ea029c5ff816300f60a342008c010d0a08c4023892d0276272c0cc885710b2120c215802502ce490429c8593041a0a845a5933d0c7d06ae200813b008e24b407e83c9175e10e40d582a1035a07e477883c504a208220d5c13b1396100460080a717fe2df48028723050605dc5fd407b963601ec0bd8b4b035a0a642008c01014e2ffc118813b1396011c496885710b207e418086670a721eac210842b020a2fd203dcb1b014e2ffc2008c010d0a04ec4e58b7d082e01ec94d82af16722d2a03dc4011802105c09d89cb16fa058c0538bff052a2c6c3428047125a066403d81ab0afe2d2a0d5d0050e3a1df438d870d0e461b5c16986250af606ac15b88610c923b7460a86ff1d91105e09d84831395100605383f7808e24b41e48055175d029e053898716f9029e09d89cb07ee011c49684010b56105c10480a7087a3df42814417808e0f144964055808e24b41e280550411100e09d83f7139505de023892d0276272c0cc846d027205dc5494283808e24b41e28417041105de1e48283175d04ee023892d07922ebc1e28209152600345be81771802069401384e7091a3eec09f8bfb169610f409d4177808e24b41e28cb7041104ee2358bff008e24b40d0813b05061c8c3a340f58d2a011c49681a10052022c8e08f770e4610ac0bb8bff01ea100a1fbcc010d0e011c49682d3091e0fdc39191c0891f3004169848302a21a1c023892d078a08241e48baf15262b6c19d8bf5091e125c7fa802923821c7c38381630f621f64201d2bd16350fde241875b1f4e1084023892d078a08241e48baf15260cec1528bf51b66100c18e8bfb07ee026c9248c3c891f0b4c3438047125a0f141048a93091e2c6c7e4820d0a1e1c8c38d84030e1a2fec8398ff31695143e02391c11259100e169875b0dae3e9c0ae8402891f0b4c16e8047125a0f141048a930342304484380f50e462d2c36b8ff302ba15c45fd445b88b63004241812b1395116e023892d078a082454984e70d2e272c2368bfb0c5a105c1b0845b220d015665b89cb00aa11b4247405597fe011c54980a7196e272c02a8b7d125a066429d87230eb63e9c1d9850f26662fd229dcbff196e272c02a853b16f9029e65b89cb00aa2df4023892d033211942458bfb02722a4c0538bff05061c8c29d42838eb61c647d383b308422fd418c933321e60d641e88446814f011c5498cb7139624b402a8b7d0d2a11942458bfb02720b740cc843d0c762b6c284833b059e2c6c5fa8c11050603d438d80a7208914ee61a816280ab3f3456d869b008e24b454983c9175e261c5ff80550caa312c81a862d1696202c5fd918117e90156023892d03f200a404582b5053a2c6c4c38bff07922ebc5498fcd0d36122c5fd8c5717ea10e418c880b0cee01541a7448f891e2fea20bc047125a2a4c1e48416891f011c49683c5091e0822287c363084210ac5fa80fd06323c2c9748929069e19bc267864e89cf009c0b4448f808e123c1b08a92891f122c883862d008e24b41e483bb175e2fa43f889ef08b7116c6b7447f81ea2fd2053c0a70d6110de18c83610781105e3f88bae880f11940b4440187922eba1fdc0271eb90fde0238b0315250fa669d838b0411029601380a487af09ac4a8438f8c1a0cd21c2c873090622a21adc80f07ed0cee2e7880a865715ac4b3431f816a1a5c0438f690cae451c4648397199207dc03a93fe816b17f418f832b092202d2195cbd50a9e17f496a87da863f3f54546420984122e4c0238708841308245b28047040a4eb2104c33b17a6011c488819f0656437c38f870705da28cc18f93ad123a406c2a7835b2282108439a80fd259a016c97483191fde2c44014882b01360c240df82a904124a4c924852d041a01f21adc31f08ca070c8268bde863f011c9d6835b16220cec5e980471222067c19590df0e361bcc38f879114660c7c5e392f703fa00a218fc5c50d1e0e1439a831f1016442c278850d134617ba1c2c54f0cb613c43ed435b86762f4c0238911033e0cac86f871f0f221a3c1e68bd106b610e45e6891d0b86153c3c587da86b7011c48e869917a624440cf90df0e3e1e449668735179a45048bb84650b2648cc3274345808e24721a1c02725a50cee0238911123a20549d542e780c2019419d4287804e41b210ecf891e9e1a7410e8827105909a60c2902481a303dc06840438396010c2734251873a0e5c7a5849708a60da43e4423984a243920efc02723f506ce039829f1a59030e7ee87bf015d008e061804707020e2c11c8023003e4d8c0ef82f106f23fe4134820b05fe00342d081b284d3030c1c0838b0472008c00f81df05e20de47fc80470866)) (q (ReplayFast.packedGroup 6 0x2b4c135c0ad15dd0526102879f0266052430982a904de0e1c15b903e82930ddc6b982050f3e049c95d855f158249f4289826d09b209ac27f869d0ed63a7c7a38261029204944a18fbb03510ade102879f181a184c2b585690a0e3dbc28682a9056e09bc33c852f0c6a1d9a139c2050f3e0dec099838f03fa017c1368ba7158109b63cf81270bbe09ac0fe84f10a2609cc8b08c0e84d708141408c0d08ca412c39f83b1040a0aa4130879f024a049c95d855f0b320e546e6826b1ae60ddc1368ac124fa1174280426d8f7e15ac2b48015062e09b4116908b0e96250a1cac1611c1d0e3e14f81fd1f810dee0fe91630d3a04941eb437788a234a21bac61303fa24521afd37d1c9d0d763658fbb04010cde1ba837709661212195c49505ca126a18fc1d720f50c2e1ae8cf6860b13d427c83b085d72d3410442df846244e20d8c25303610ade2628317119d0abe13d9143181640d486e42a385ea1c7c3c8874e850723cc9b091c484a3071c10d8eee83b7076c6a542479bde00ac6f541fb81b6011c0168069007e3f340fd8433010e12220fdc047005a036c2198069007e16bc2d38fcd008e30a4105414f88660ed475f814e83bb280415481dc826742cc0b08132830f295c0df8a94826737341228d1881eb1f1409940b38a460e5a015c05d00ce133c023881b1e3206ec0978c3d04aa00ac03789870b4a3f243c2820b17223f443e9402b899e00ac2b49210805701740338f19025e03d402e80671036133c0dd82551e3204bc61e886f075a091c0308c1f1f0a15ac283832b00560dfc1c0838b12ea07ec415402b808e019c02e8f19187a04bc43783ad048e141c2b583d5254a157c40d84cf00c2307c0dd82551f0a08c40bc81df0b2613c412883731056061c56b81970b7a0a0c1ce8465261a42e4059863d00561e6c57c87ad07620eec06ccb1905122dd2015cd2119a200ac6e9815301b21b343ba84a71bd90a0e2518afb03f60562128c32b00ba4a942b580671036133c0dd82551f0a3c640ef85dd12ea0c8418583970f1218c424c819102b1091e033805d1e3204bc02384cf0a363afc28c856b066e4ffc5ea424183fa454a0dec4650b6242e42c0845f04b503d60de84cf00460bc490880f4847b46740d3405d847a0004305805d055203ec8ab80110b6a1a6412084bf0b0a0f542a888dc8483133c00087f4847b019c9b280012136403c305805d099e011c6398f3918850176000860b040a01720dec4cf0e62437419585148357067c0cd888882ff0e549ce406780ce05fc120839c82ff05fc30485070ad215ac195852d048e18242b4835f0ad614b40bf80670a0e0cac98f862b0a5e0a8c0d5804906160f543b98c371b1210e47e683590b7a18f41a384cf10da157c1988465183e06f402386090842164c27881c5047a094415782830d5629ac3558f7724a6258a157c2af0d563ddc4e282c516910abe5b78b2b16ea31dc5b842839fa61bd438c8283077623847f588f885073f4c37a875b1f4d094617583bb060a2db211ec2a300ce0dfc6498ded094e1dec0038cd0841b13ac073814e82ff0a8c30484cf21a2439c60b409b871a1d82033c067265a1824398809b00ce2f5204dc067265a12ec30491ff0ea2133c28d93f105be2562033c34702fe083404d823d09361254325864d089a30e419b86f701d2153c033423d82fe0c6c30490dd0e620cac120409b8702026a106c17f0c12026c02382410356081464492e283f71134986801f06ed05fe1c5809b808e094411e817f0136210c78e409b8d360d1c36c8917264e026c349417f841a08f41a38609099e164c0bf86d924220bc4615891709be07ea0bfc34d08421adc024817f26da24ac1fd81a284a3083430484210b2613c423282410d6e081c10280dd19120aba11ec609047a141c86e832a841b094411e82510db2137c3048c2b05e2133c9088347008e0832128c3470c1210842c985690ad6141c37b82510b1a1194103828109e20a0c06e8205055f2e24840817e850715a41d3836d06361252128c5690a0e15ac37b84cf071e091e81a830a841b245c0fdcff904160e9c17289588357133c2b4856b07aa0004882417780924db41fd4167873a08220aec5d11e9d04ee0fd831e806b0cc401a813b09a23e2209dc03503fa12b47a74135a00e065400c93fe814f0e2c6068208806b0cc42b480a7006a133c09d91ff1fbe04d416f84e112b20cc47ef84e1040e23c209dc2670a3904d62b491ff01eb10541ce4035826a15a434c833125aa217c3288a090e9600d47ea80f5087e081c02483971d7e10cc9ff814f08aa4c8c22484e1261d00d619892d523fe282434c865110be04d4103813b0842012475f8433023a0dec95287ab07023ebc06a807d13d22a4445e805f1552171401a413b86624b5407a813582761a6442f815d026a15a45ab849482bb195c09dc135066215a428f91ff014e1a6426786f705be13844ac8569066247fc37b84e1099e1f0c5ea41358ad2081c28f8331073a0e5c24581350b960cc41ce85690a3e137477f85690a3e0cc425e843f040a1d2c0008716826b0cc48ff837d2736006403a8ebf222211e425e4017802e3f7a07ac207109213447c48c170866060a053c4bb097e12d426390d080f7006c2c3405580aa261c5ff805500f60fdc60086b50b6a07e409d89cb00f62b6c16a8055035a) (q (ReplayFast.packedGroup 6 0x2b0a079c055178203cc4d6810316ba10c423e842d1f4a475c07f410380aa2f0407989ad0862040c1018ac31f9a2f0c2ca8acf167605ec0cc42039782040c14981628207031408182b51785040e5e080550b2a03cc4d68431033a2e8c7a28acf236e16f45618b3b23362c2a079cbc100aa011c484843107762e94079810300aa1d9423d8467077e2f0c7f38bba83332c2c146816281e7040c0798b5c8207040c062c0c50502015402382a1054a24245ae8bc1033e437c391875b0332319c4d64199808e24240cf90df0e461d6c02a8027078a1f741018b98818b03144d68ac3050201540238909034206644c3829d17822c2c2cc8431236e17145e184750d361e54774875b27aa2eea0ccc0c5135a011c484802715860a045ae8edf078a1c8c38e8b990eb61df40cc820388b22f0a0ccc0471212068402a82d110261f743128bc1012e2cea062cac3018a0b3c5ae8203121206641648b3b03f229cc16a8bc31896119487b816307ee10843068127023e2f040f5868d161612940df826487ef2b0c06282cf16ba0bf41648b3b05aa2f0c87b83f70b0a080c14e8e8b0866254a1fbcac3018a0b545e182c91f1a2cea062c0551586035c0a88d29023e00c478c80f1018a050216cc3d1270909a666c856519ad08be2ba85790ec507fe9f98c4082cb011c7c141318fb600ac3a5412d825a4b8c020412d80820dfc09681c9083d04b609681a5004e3eea096c22f025a07f43cb412d82620694013822f040e07fc50080fb0f5604b44c7866708660d348044131834a009c117820704d203ec7c287ab025a263c3338433018e47bc1a68f12808308bc0208165026209a61028a00826304c40e4c43d08d10596098806500c2009c1178721227a442c3d581f10f2d04c60d28027045e081c21981651f76089c07d87bb040e10cc0b281c90262010411783f90d420e745b441c9834a08bc34e809703520fe407d87ba82cb04c40e48207016a107c34e84331d7e06941178165209a01bc78986cf0b724e6c1cd41c9808208bc1028a0103fa11ba098c041034a009c11781310392081450080fb1d86359a0e4c027034a3eec1038433045e089c11680fb131e12ec16c4131883e1a74103806f1d7e12349cf4041840e01041348ebf08560fdc2738491091a1004098869d00de4e7a098c111040e10cc0d28027045e16d413680d5206628d41158131097616240e443f788ee08bc013846b185e0fdc2014477804e08bc2158459040e019c2da869d1e26064a235c2070f4510ae1038ebf004e00bc7634269804e09a461e82e684d301840328111004e1fe2020c02713d60694013841f008205e461e842a8083009c7c58041005e212a020c0271f162f542a7841f008209a48ff845488d31444520445f93f6036606c828d052a2bf222dc7311d4508be11786e7045e00fc03280a4845f08bc01389ea845f081c2198027034a077c7dd81b908b63abc037822e88b711540ef422f80ce4344117807c88ab115484d91c908aa426c2698207106e442c49390b9207d11561038433023a1b9c22a8fe3096a442c3d5822b0805115636781b9023a097c01780690076081c41b910b08aa4e740abc15717a911562c7903e88a31a646b7444f95ae09b2215c44906e610a46f3441f80de1a7420bcf1317a9073e500929682af055c03786ce82af081c10282b114463f6414a815703fa073c20b4157840e08141588a231fb20a548ff90d104da081c75f87fd236210cc20f811d02ae43cc22791d5243d107e8d8841f09a22dda20fc0fd083e0fdc12f4417840e08141588a231fb20a5488581fd212209b42158417080510ae08e81150839105e1ce839726d22bcc6f584fb173d073e88582071d7e03ec3d58a5b007e073c3ed84b9277628d41364403840e097c20080d503251006103854f0b950fde1ce9369072d0cb617f82a1053a354a10ec1fd22a608720b8c207066205c210cc397041105ce82c866082e320dc1564137a7da2cea07fcac3167615fc58640f381162f0414a8a2a813f03cc2ad8b0d013e311c14080470116310c54681b90bee071c26281c5036e311c1b18cbd04a63dc412840f3808e022c842409f8dce2c34023808b05021eac33b8433005e1ffc621408b85023a3c04f8b5f161a2afc0fe910b23362c9c10388ef01f60a04532892701162d84312868501fe0fec14b899507ee04dc07987550f3a100a07fd10b0dce1eaa04fcb0d0502011c55f8401082e10ac7ec83c50a9e2e6c07f80110036200c04f913b176e3f2c1878bbd02e22ec207fc0471fb2153c10c8015003e10cc07380ff043605cc2258ec31a5508660238fd90a9e25cc0778219065a0eb421f8c3c865b400c19684e90f55086610c8b3d0bee03ec8de85db0f622abc5de835917620f8c233841b1fd610843a687551f4d10ae0238417161a2afc140829514460d6c21591bd0f62458460d442b944e10ac3de84688857086450393b306c228a463b8a24843303ec8cd91ed04321e0488544178fe60a546ae44038906191c784440191320a54485408f9206023c45643f78332067c4ca426b84d64aea1ebccab276a39521cac0630d790e3e51d83bb113d0e1e1e487ee86f738bc5d440439ff2010a15bc1a5099614da139c01f00263092137c73306f909b60c0843f1bcd052613982050f3e049c95d8281040e3034232904b0292) (ReplayFast.packedGroup 6 0xe722f0c49b047a070c2ca8dd8829b05343a5911f092e229c1ce820907da16542b5824e83eb047408f804909c6046408680670bfe183c10b843b0a16400c0358bd5072e148c3998ee70a5207d22eec4a315720b2459b41038412069c2518acb01ae34a2023c047020503fe02380fe80c7011c03145d9808e21c2047c047011d0dee023837a871f011c1c741ab808e06aa2ebc0470fe508f6023823c8507011c14145cf808e36f217bc04705ed0e160238384816b011c05a45cb808e262211ac0470469171e023888a8b83011c47845b9808e3f621c3c047070d16ce02391ee8b5b011c40845a5808e1f2a0c9c0470325168602390108b37011c35640df808e037a158c047056116560238c888b23011c4744489808e12221f5c04707d5163e0238be484ff011c13f458d808e23322c3c04711e5161602391cc8b03011c698457d808e44722bdc047156115e602389788aeb011c48c4571808e16ca2aac0470cb11526023910c8a7f011c9a9453b808e1e6a29bc047144514be023929c8a5b011c80e40dd808e037228fc0471139147602388ec8a33011c4294517808e213a28ac04727ad143e0238efa8a13011c45f4503808e220a280c047152513fe02393a689f3011c73c44f5808e3afa277c0470f71137602391c489b3011c82b44cf808e1e8a0b6c04702d9132e023887a898f011c92d44bd808e48d2256c04724b9129e0238920891f011c7fd40a3808e028a241c0470f6d11fe02387b488ef011c4604475808e22da235c0471195115e02388b888ab011c45d444f808e230a219c047114110b6023888e8857011c449441f808e21ca20ec047112d106602388ea8807011c4704401808e22521fec04710e90fe602388aa87ef011c45743bf808e24121dbc04711dd0ed602389008753011c4814395808e22b219ec047113d0c9602389308613011c49742fb808e23d217cc04711cd0bd602388fa85af011c46942c5808e231a151c04711510a6e02388de8523011c4a04277808e21f2132c047111108ae02388788417011c43f4207808e24f2101c047127d080602388b483f7011c47b41cf808e23f20d8c04711c9066e02388fe8307011c48d4171808e24e20b7c0471189055e02388a2829f011c47c4109964a0d1c57a40db83361c4a05cce0b03b23262034c02b0c3901662168208807b00ec01e812708aa05c444680470076049c16b403d82ae3f7201dc02f00d200ec06d86a5029e06ec25984b121363f7402384331d7e20dc373803d00b20a9c002800d11360ab4406405998a214a4410829b252900f6017806901b604840a781bb096a12cc258909b1fba00f40238433106e02e4373820502124af402c93bf208608ac9e6835d0ede1aba084c20500d200ec0908281007a011c21982a915ba4f340c0846b160a1b4c29f874b0402343c35340db805e053c84d8fdd00d200f4023883701721b9c9ef844523f605c40b7810901b6282413e416f888a05ba0b8c6e7008e05c20a7c0470dce0004222814f02e33144446414f8002055c2228047029e20dc0b8816fa216022c22741578002011c2198837005e1e140158bef02ad053e0a7806f0f09053e0008047005e01a401d86e7271e472462141099fba011c41b81ce81b7186c0238d0f252e250c4b4926b052613ec3138435156e190473740b981b6047408d8445022a009c023802f0dce097412981b900d20ed401d81091886082c33b8671184e20bc0a7859108ae02e41cd8a8c82130454023802f076a3afc41b80e7021201bc5f791ff0a522f52084c11b0dce011c084825304ee20dc12e816f023a1114017861b030605c45864183823a046c2228115004e042494b826d0df610642c580b9052e37620b7c027005e05bc08d811d0dce011c12e80e7037220dc0fd90a303062824277415d806206c2007c15d001d07fe0418824835f1a7488b8f3703fa187a0cfc02b2215066641e87db0092138c01584d1214505be770806882bf0a3c14883b082070e3c80888530d924e9a07fc68f05460bd438f879120ca235c1dd8b1681fb37246e2833d191d03ce07d812d07f5018e031890c818b00ac7bc4063840e031434e806317523c4c01580f31f960d8425b8c1300a103ce06281ff176603cc0fe8027040e1a745d48f13145e0bb40ca92bd161e01bc14489350842108c9a88bb881e72ecc06281ff177e081c34e8ba91e2628bc4d8849703fa065495e8b0f035e0a246ad83b7054a2b1a062c19f05da022c17d87230eb6031407980ff01fa26c207fc48d209903f65e28c67176503ce0cf82ed01160bec391875b178a26143c98bb2818b081c031c90d078a2e7200bc0f3018a0154031804702be2d7484280ff17861a5c05a89ad085a10842118bb501fa2d441d48c130a2e005a07fc06302be2d7476f87230e321d6c38f8743008e03cc8428a8d12120154062847b02de10842118bb50fc24dbc19283d1072a26b40818ac301ae166c1fe406381e6031402a804701fe025c01380b516762f0c23d815f16ba0b1c8428f770842108c031817909962ed207fc0f3130e03fa0afc98701e504de0d6843b0b9e107207fc055135a11f4023890903422d7434a8a8d210a03fc7bb82f90842108c3918bb50e32040c561828f02c5040e06280f326de0c241e8815f1b662f0c5819285177503fe5ae89ad01e60b3c1629041026e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a5c32a934507ea13f40c4839d094506464c38190843f0c740a741918b4616a410f88270321087e2d5864b09ae12ac2d4822280d316a4034821f0b5612ac26b8223903606ea10fc5a30b52209c41c850080d316ac03484770ce20f3402a87df081901a631789870b5617f403482c3218901a64c385fd034601a4386871b043e01547f4822280d3261c316862f0c4216ac2fe8267046a01a2133d0c5165a2dec2078ed916522bfa11ac5fd0c9618b431785ab00ba099c02a84ef046a0b0e16182cf131908d670582350aca389211ac3cd0469103e4688aed1391099e02e88b280d301a410fc267116501a6337869700d2015421e83c7043d10362d584ce87ff069494c40258d1a00920c1cb6b030501460038050826f0a9c09b43e9840a470a1f3c0271f150ca621e832885d3103c17443cb8c6227421bbc59104b10dd63eb9406863712fc46e41838f9a060a189c02718c909c61d889f5083a489c50f403b8002092401d426383fa0faa01dc03b004e098c35f8271063606940138f81014205a47bd8011221d09c601382630d7e0694178864506361a8c26883751e72422c29e426380760694013829f0a2210f461d826304e209248368cc90db909fe13f800709dd00ee0a191cf007506a619881a90077009c01d920c856f156c2ac882083530cc40d48143196e03920d4c331028606a4309843b055a349461d41a9866200048728127028606a48e7845c83530cc40008143066232a40d482b723f2037a15bc3c7180d06a68a583cb095905260fe80a28287052434e8027035201bc27a8f8b082e050c9cf41a982920a7c04b82a5034a1a740d484e7016a1194013820505020adc5ea819305620dec24682d1094e188c329859302650ade34e8027096e153c78983ad0c263cc415b41498002015e2738465004e08140d283e7092212340a48fbb21160ddc36580571cce0f2429783131e3e0ac21bbc46505023c7c0c985b90562129c90b837a829300f40138f8b1e6210fc20680271f163cc421081a51f76139c1f384910b6a119410282810292399c1bb93f68293139c1f38491034a009c7c58f31084216d423282050502052427f905b06ba014c64c43e7804e422c7c58bd509ce28e40138f8b17aa153c27391ff0fb643fa0fac3c703e90f3e1d18c04877f261c21f439f835a3dc40948ff710390c761e981fa862f1c5470442db8d16159a15cc1c70c890ace599888c846f334c11b8cf884cb37c47358e730bd239a211ec573030108969c2814e84470f3417d421f802e07fe1e683be83eb0f2413240439d22010a0cfcaeb100e20244b88539154106362ac818c832b0d247fc4191905e19120bec4d320d504167e08048819f0a6407940c59fba0aca05ec7c705e901fe003851f27764cc2016c02d025a38ea016c50d087207f4082802d009201841a5882b16b61aec85a402d887207f416d850d025e05e41a5882b16b6174c0cf9023216e097c7f1400ba1da087c8c74007800e033c286850710460312003c007019e143440a854f063a307a003c0cf00fe02f4102802d0a9e0c741cf833100921efc009800b000201742af910f03fe05a41c59047000e070c67040cf817a07f4709828106ae10842a7831d1a461f6c03f8205005a38d40b4838b0386461c00080c324bd01fe05e8205005a153c18e89db019e07f41ab8e131a4610840928113050222cc2a787db1e960e741cb8fbb0ff2422c80c846506c606dc1ff807f02920d748f9905a819f02f401680cf0d6e04ba067c50d102a153c18e8c1f000202f406784bf0a1a081440a854f212a03862b58316819f143401685cd019e21b41a3900e817b081401688150a9e019405e850d123e0d2c78f93b3227644f402e80e106c6173411182a9044a4252070c02d017a0d2c78f913d00ba3dbc01680bd06963c7c89e805d069a038424d83e881c302f41a6813e817b442c405854f0fb601940168815063a02f48c7913b121e301440083492636313c1b786a5092604b40a640bd8a9e442c4058065005a205418e80bd1d560e9c0be834903d2153c3ed80e11e96126a070c54f0fb6053205ec0f72216202c2a787db00ca00b440a831d017a0d241d280e10eda05367a5838b0e6a236a05ec0bd003e442c2a787db040a00b440a831d069e049c0968f4b221e0e2c0c8809a817b007c0fe910b0a9e019418e900b212212c405e8fe2800f02b40038737079d030e31b83c50a5900b60168699004e3d2c01686990186009c24d40c39e32153c18e802d0d320e2c0ca88150d42030c333880b029a38220cac027038505360138637047a039c62c8ac50412243c275911f07cd030e01380ef1e96070c24d85b507162b2431b8e26805b153c2b6804b029a45cc016834b022a030c5f7414d8a9e4d942b640a1887204940258067040a049c14084211ede15ac2b480010f7e0e7400a84650aba052427f835d193202b466e4047808e16f4190409980261efa025c11d023e043408c804909c60534557806b032a1adc050868900963a4404c85db1d86492415c414d83ea047408f804909c6046408685e101ce03bc0a6882923fe13ac5ea83970e6614a22f0c11d023e012427180271dc2427a106c4eb023204340138397073a1ccc229820c829b019c08e8027023e04640fa84390d6e012427180ef01ce20a4275814d033208142f0839727f6) (ReplayFast.packedGroup 6 0xfac2248f34818b02640378051009207f40db81cb00320c4c0378051001e018c024809903fa07344228199040a3a4424b8ae3018a2c3414b8dd2818b00743c68413011902ce007853b0792022a04cc06300de003c04c826d00a203140678cb500b2458460d848b0165031604c806f001e01641368ec3237a176c4e18f350f6240ca04cc00f0132081434c8f1307e9026603780f3018a02640078205055a022a062c063016701bc8de805901660c9c9aa836a816740e4833409980de400c89b408f88a2016203ac3eb0d4901be000805080c70e7402c4057894e009c02b405180de003c02c805123fe434442484d11f0240a44138f89040a005419080e3073a3aec116803b0262125a02bd2370719014602c8397073a026402b86990152122c028921280af01bc007809901f607f402b8f29146201d48ab4057807a0264007820500ae15ec9548e0b193207f402c839d08ca01bc130855f24fa45b4031805f08aa45442f28c4480c7003c031857b007a01647a5845d056231140474099807a012402c839d072e01bc007820522c20ab4045824680df003c43b803d03fa0412007c205001d01460099156801f003c9898051001e0a9490e40518aa2150400780510a6e0ac40c9828f007a04ec1bd82d11c164aa464c81d70885003e2b4800f013201bc062804881330144183805901324ffa007c06f0c260124282850b093e18c42ff8e2b0c261ddc0598fb903fa003a059c5ff0d3a02cc02c40c58d3a07f420740518a9e014406284b7075903162a7869d00b23c4c1cb8363061a0fc4028936f214a01ae00887be80a31a7402c8f1300de142c282854f00a21ddc24f82430c620e5c024836300d6010c7dc84110421014634e80591e2600ac2858c7f06220d8c0284059818a000402c40c3903235ea03ac0110635016602c8421018a06bc03a803d22be01cc08d8205096a082469a904b271204fc24d8c0910d6069a03ac07500b2108406e8357082d01d60d780c500b2108406e80750d421a6419f83570286030c1ad83b517aa382c64c81d70386126c0568aaf198d040e1ea817302764bea02cc0750702031410281550502040c062820502aa0a0402c84a28207009c203914081bb03749b280c481bb15ac2b480c500ba0a0403a800109a20e04102810900a203745ea81690cae141c28881c3266e040a084c56b018a00047c0801103fa249403a81090b822f542a58efe82131444084887681bb03140008f810022037402e807500a23a545ea83511ede38d206ec249018b081410e812d034601d40d7878902aa031400381c90b2a037486f87230eb6319c1a2421d818a012412080070392165410e424184820d5a10ec0c50092001c21c8fb1068a0d4c9b6806700960fec816856b228d06be03a8380818b01d40628aaf17a9031601e804880eb01d4003803d018a01248b081af00d601d20d7c075018a001c01e821d08420814024916104ea4b8c0628075000e00f410e8421009206bc4b58428843b01d478980c500ea001c01e804922c2153c34e86a10d320eb4156818501164b8c1f391be818b000403a8007018a00f42a787db040a050c0618e0b193239b42d28cdc818b01d42a780c50d3a1414300850b01320eba062c075000e081486891ff207a3bfc00084d10f7e138c26f8959212a005475d8320814f0b0c8c74075818a00040fe80a700ea12f48978378814f0314000833706aa0de42598f03043a11e45688453097e12cc5ea9105014d0876062800106aa0de425983370c6a12fc102821d07220d0c25585210b6d12ae0008f031da2070c8238e0887232f54062800106aa0de425981bb00220cdc102821d089a30fc36e4355818a000410e801300ee3e0423c835717a9087603984b306f24aac16140c5843a0314024916106a62f52041c083072109d6024833906aa06bc045421d818a00f4102910b00da2a5c2ca40c5840a0314037859500d903160fe80c509a200ac0fe804909c63d3c8f08321043a09d4025825e894f050c09644938b420e3c2cd851909b21b242e1886517f111762cb91f90b41018e6dc806316c109c61d8827108623dda22bc59902c23732221c08f231629ba207cf4f0ba200ac30c440d9d2201221fac5b90a6e0a5415840a380ea028a1c6c14307f50cae11a8c3322810c76006832a855701d42e74247a79609b20f2cc9300db363c6f6852719a24b8c6e9806d048e07942b28deb1fba00ac6f782151e2a36d43bc82530d8a435c6904247899a132412341e59ba6363c293806d1d921dc43bc86e90d8a079485690d7055636d48918d20826f241c1a94083810607641c64107820e04da139c29d03f23eca133cc4d072208220aac15504ce09ca161c0750d4909ce3d0815484cf2d8c0038584846b14fc553845707760f3455580071565088e13b83c907760f344ca8999000e267a0f7c54103dd06468ed804883132f248a085c8827701a409d8605141210f4551413b80d2021c1118189032201a47b48223130e191409d8f5f053e044c09289870c8a0e5c3998b3327fd04ee034813a844706440348f690c5618a404393db277e26fc61d88c904e64ffc4c386c2832301a434b80b5166906263bb87da80d316a42d581bb0d2e06442d18013002a00c403485fb0bfa195431683e3031214d43c384a31a7a110a0c4c191073901a60c880690bfa)) (q (ReplayFast.packedGroup 6 0xd04015819f20b20de457184d30206426c0b580f51d6a40fc156823d002e15dc2ee8e1e8683169c2d7803f089a097412a80e5045a1c9c1b685f5082a03a42748353005e05fa01fc495004e0d0424a864b0c9a422c000917b009603340db885103ee00fc390866a868301a482c917d07ce12520cfc0131d4d001e003819e8427001c10942b9800e0ae2159c00705650cde00385d8864f001c4af40db800e036a00bc007002d0c8600386c28617001c18541ab800e06aa07ac00701e90c6e00385d6830f001c0c34283800e0a0a17bc00705ed015600380548047001c0114163800e058a18ac0070b950c4e00385c68067001c0194005800e0012188c007070d02f600380bc861b001c3b44183800e060a126c0070499037e00380de860f001c48a42f5800e30b2178c00709850bbe00388c885cf001c1bb42c5800e33da161c00709110ac6003870e854b001c3084287800e391213ec007126509d6003858e84e3001c2c6426f800e161a136c0070b0909ae003858084c7001c65441f5800e07d2130c0070af9039600380e484b3001c2bc4257800e15d2124c00704b1091e00385548487001c28b418f800e063a120c0070a2908e6003850e845b001c536421d800e142210bc007247108460038502840f001c6154205800e1402101c00709f1080600384dc83fb001c17841c9800e473a0e1c00704ad06be0038c788333001c79c4193800e48ea0c8c007186105de003888c82cb001c0b24173800e123a0b8c0070a35052e00386a28293001c4b84143800e2a5209ac007154104c60038b4e825b001c52b4125800e0bd2084c00705890416003899e8203001c57040f3800e2c02070c007171503760038b8681b3001c10340cf800e080a062c007040102ce0038b128153001c53040a1800e2baa04cc00712c1023e00389808117001c5c1407f800e29ea037c007168501ae0038b8c80cf001c5914063800e301a02cc00702e1015e0038ae48097001c3224049a1ee1a6c14e84a8808310f40974039800e30ea01bc823224100d64c8805e805b001c21283cd0a39003e2698f2f0b62002e09d84d3001609547c6400b9e5e16da003c007006a016434c87db107a0e74245939f00263a9c0544007840a003c005802d00b20e7481c803522164cc41cb849708a60da4003803700c6098c2244037801e002c0168059073a00d41cb849708a60da4003812708f20d4c0228148801700b402c800f073a40e401a910b26620e5c24b845306d2002c0038357069e01841778d81007200dc00780070296379a01cc03522160a043d580488017002c0208059001e0e741cb8035221600b40039039092e0e3c025836900ae0d5c3cf806500c23efc92484050071015e0168059001e0e7481c80352216002c0209331072e125c2298007071e0ec493e837f0abe015c031811d02460c542248ac115de30bc05185e703ce397c3ea883480c700d400780070321015e00580410096003c0038059071e00b41ce90390502049c08f826b0a91012e02c800f072e00b41ce849706d20d9c01a910b00fe1272005c059001e0e741cb8035005a001c24b845300161f7c2a6804b08d20d5c7518101014d012e21e800e8017003c0038059071e00b41ce84972072164c01a910b0e624cc47518057001603ec02540578b6a1cc402c800f072e00b41ce849706d2001c1c78593006a442c751800b0096417c14c827d04363ec48c78352801716d402c800f072e00d4459910b23364d2c11c800b081a0d4a025c059073a119401684c104e20ec4016867f140627cc2188ace8093003c003853b07760362023c1f1103d010600780352216085a01bc1fd00e900d601b800f006a016402e802d00ae0e7201bc059001e00dc2868507079500de01a8059001e001c25f803702360184087806502420e5c1d087330d4a029c1be83db11c603840684037806a017401b808f008212fc00780590a1a00b4003839d207219ec03586dc8083003c01a80a100b100de25f803500b2003c0038037022604941378396806f12fc007850d000e00dc1be8019003e15ac2b484a10cf61b7201bc035001e0164288802d0732125c9198d7f10ee17541904035801e1444278802d00b2001c1cb839d040a0104210804b0872019c01a8037091611340244037840a0104210800f00b2012c21c8067006a15a42b5839d08ca1444278802d000e125c2ce9233185e011a01ac5690ad60164007839d072e141c286802d006a00dc02bcf6f092d01462018c77029d00de3188036809330bc249404183fa003c02c917300c200ac1cb80070146333c007806500b20e741cb85070a1a00b481c849706d218c41b38453231e207419085cd068216243804035801e1444003853b0776117a016c035005a081401d403580b2003c0168397000e0e74246803506ae0d4c0d2828702261ccc9c0837d002212cc00081ba806b0164007802d072e001c0d2806105ce043c3998148805b0164007800706fe0104024803506a600b47d8403580b20dfc0208176801f015c10281fd006a018c028806f001e016421f8cb50bb604d4190403580c60264028806f001e01646f3808b07ea00d47a5409980de003c21081fd17cd018e0fe803d00a201bc7a7804880a3026410280b303fa01bc06284a709ea018c028800f00b209b48858927072e3d2c81c849708a6) (q (ReplayFast.packedGroup 6 0xd412e802f058a3b0c0bc846f1f0a03ec80b913f038e2fcc00f918f01a20abc01090b8805f001401a825d00ca457c0bc802f187a018402781ad017e01e4180866906e602bc15a81df005600242ef845b000a00d412e80090bbe00bc0328c0506de12640a6404f8012177c0c883cd0a7500d684d8004804745540024009800a4554002802f0012457c0328f19187a01840ef82b5035a261c05f8023090225144e940238046001478c806522be00244c383b103be07e405d802b0626342c0ea81da80470024002915f035a0c0433486671e3201940bc802f187a018405f8079056a077c24b836906390026002802f1d4e134c8af80091f9217dc80b88810b62008481a401f86e23a8a004c00900ca167a004c065000a00bc8af8f19187a3a9c004804b031a0bc2004c00522be01940ef802f1e3230f475383b109a6012c01582f1184e21446748e0b03aa358a002c009004600140328c3d003e04fc02a8035264e0c9c06f86271bae08dc2b2824102a634846a185e91a8d00d60118204803f019430d90fb06960eb4102400580e612d4000802f0f7e00240328121003e001401c81b3277e1ecc9d782291df1001600f812100ca04fc01787bf01560004140802300aa0024027803500ea07e4002872f04e600a459785450136382c0f086e10dc61bcc382877f01461e9416d8641163d028e02a854506121d7458e409b80aa13dc02f8b1d180627340df82d50aca35aa03ac065027e0154025835d03ce382c03a84f7079a0c2203ac0550fce0ec450c894f165e1a2c27982dd01b6397c70c8ce51b321c6c2b0822f1da900d600f806500e612c401787bf14123cd401a807501020c847514075806a019400f8001050200245048f350cae1194099832a806b021c000802f0f7e008c02a8009009209fc11c80df09ee03b200fc121021e018403984b5096200040178c090192252400f803500ea282404382e501c501d601a801f00ca04fc0048075000a40e40fc802f024201840878073096a03240c28065027e000404d80a701460f640a6409b873644c203ac03500e612c4017812100c2043c25a80c91292000460480650f7e0c8415480b1069d00d600f8073096200bc0908061021e12d4064894900ca1efc153803906421ffc1ec8ea2803f00bc0908061021e01cc25a80c90b16019409f84b307ba0f8c00f8035054e04ec24b8fcf022100d60328073096225240008b25030a00bc3df82a903f2414c03a4023801200bc0328d3b0f3e4e242c5802300e6000425884b500c204fc0878121019206144a480a5006a0f741f18b25003e07740fc849702b601d201ac00900ca4e243cf858b004600040178073096a04fc05284b100c2043c09080c9129219d401a801f01360a74661881e814b177c09d80a4813701943cf8d3b027e077417f885f207100d603984b112923424017879f096a1efc1af858b0cea00049c493cd0ffe2c940258039000a0bfc42f8b2f006a13dc22b81868047002403280232712013c0f2823f0f3e2b3403e8fdd27be0d7c02f81e91401008e032813f00c200240178c3d0f3e162c9c48c1d05c2008c0dc8c090136405a011c72f00961e7c60e81c702f234ec0dd825f0bee09449b480370935002608d8115004e01840ae802f00ca013c62a80231fba3f8c1c493df096225247c2800901e207e450081e481e30e2415f85708013057408d8f85004e00bc07880c100c20704426806527be04541988123056a0c04332800908c6125a091c065140226846f1821882230e6c3c381a707e60822011c0610046251c0ae81b9248a091c1168061128e0e5a011c061128e01940ae802f18aa046c08a8027066207e415a8987049e02ec3328009072e3172004c02f08c20e6c3c3825b004609945a28008814b04f44c380348137199c5048f4d02790196093809b00ca065402582b5001a3d2a032c21b0246018408880650872047404d9155072e0e74052873300420c0c8c78701092d086e21e8439023a049c04d834d072e0e74181820502e630bc560828303d3179c00240b38c7e060a04dc3050406049c1a4811d087a0194088806102460594104822d032a026c12c82931a42035c0f484a2813708b410d80b300960ad4006849b013502ce14680b3079a0b5a10dc46f14b6086c89d43058406049c1a4834d25c619b421e806502ca08b41708293032a010c89d8259043602ea181c44d219a0f7c25f916885d30eac025416b82d6081213ac27502e509e609780ef1081067e0f3804a82ff0f3400b416b8422121c12140e981ae0842049cff5009501a60b183cd083d00fe1828162804301a4005825d04aa1934325803f0056169c2d781b7012603a401084af02ee155c866817e81270d8c0bb40698c9a192c01f800b0056169c2d7806901260d4c1ab84af25f203a4295852305d2409c00082788127002c01f8069012603a41b180011f9a0a0c03640938c9a192c01f800b0056122c257834f09723f3409181110e660df47fc804a801700ac005803f00d24164245864d09a6040c1d1848506f9002e84d803f055a0d4c00b806920b212441bf864b0c9a134c08185b702d6160c81f823d1c3e002c04981bb002202540fc92be812b0c0c04a806909a616dc2b7863d00163c6407a8cb3254e3b2c6d582131a2103d6503894b0592279a01fc0690c9a192c01f844d1dd2) (ReplayFast.packedGroup 6 0x11415e820c80d7047c030c04d087a0c1c08e8033006205740dc8061028a0882030c15d006606e41858031009a0d1c015811d0842009c073843d03320b0c89d8fcd00b308440b9824305ce09d402c828d159e09c202ccc931ba6336c6c98dff059a3cea028c1af05de07da026c02700a2012c026801f0276126c24b8ff502ed0146026801f020e0efa026c04d023e00cc013811901de039c7e6849b092e0c04334801702fe0ee41d4890f1605013623280330842012c012804d0276027c8a0404d88ca1084013849715c60a5c7bb4033806601ac03080271dc2013402884e509da138402c80b70651016621f832302ed00ce0358061030a01640138ee10382013421c843d072e0e94019830327fe4e040fc8efd1d62052a035c061030a01640138ee10382013403584391d360e94864832e80d7018401381c1009a01ac1d290c9261d01ae0308185004e3a6c02c40618232009c3034059804e047c02b8439087a0e741c582090006108417b81650b861664101829300b20ad40aa81a321c101662da80b280af0e74072404d823a01347ca8352809b013408c811f004e3b84018815d0c0e31540f8894907ca3f02026c11d023e000c02680571f2a007407e82330119015e0268057055901360ae804c80af05c40c792bd0b7501367ca804d023e04740138f8500960ad44c387e91702015c4b2404d9f2a047408f81f91f0a009c0188059057643ac0c280c10099016600180910fca015e64f8e0a80a302dc917404384ba000a00fc04300ae0cc400f804b000e014414a843522820f241e381f502ee03942368ff500b1016e00180ed010e43dc254401f80a200bc030800300b6010c02b801f03ea44641e3805480c3016c0218057003e0cc40b88fcd0542325c02981f5033a0f1c06784db00a9016e1988281088a015c02882930006016c1408331087e01841298ec280c3015c146831080b7015c028828d005e07ac188405186620922021c331004e06a401783fe807b05b478e4007804a001c01e8055085e108c00b8043011500f61e68025007a07ec21182fa807b001c012803d076e010e19d826e807b10bc17d4025800e04ec0e1803d034600944ce84a50eaa1d34137822300860f340cd8079029d010e137803d0446070c0d18025133a12943aa874d00d601e406e403d800e04ac03d40018002000a012c26f012609b2003c07b00e209bc021812501c206843468007020a00f414980550862319c23e85990eb200943c8808b0be20c642de8b5a807b010c003810501c209b4137807b000601542188c670eb21d2404980dd007a03cc2a18050807b00f42fb808b18ce1d547eb807300d643bc41c4007808609b4070826f00f6001c14080ea800f015409281a1086232dc03591e30eb21e44003805180b6022a021c071079a09b40e784f700a2010c17d84312232166413b85f30f1e1df465b819b09b6065c0138fbb080618941658812808709bc030804306410186001805100e20f340e784f70d2209bc03d803d053207ec00282fb0d3e417413b879500961c640304051879a073c136826f00f601c4149853b000600f40fd82fb00963fd42bf805080b7016c025407b80f60f3405e407b876e0f1c09240799ffe0d641744075805e0d5a039c3d3084e1d143a692891eea0c3c1ac83a680e3058c1e6841c80db052c19a406188fa09bc13683ab00b63fd41ac821f0449017e0178c82803f177c00f403f81aa00fa02bc3c707920362027ce9106a60aca01fc07d000500d639890dd227e0742019c3a50555001e2e18427241d000e001825904c6087401980350286015401f814908fa319c003875508721fc4999934d0e9a015c1ac82d8807f015401a81430066177c08481a1001a00fc18691b70141001e0808055086204240a88c670eb21d242a1854700ae0c3c1b093470782122c003403f996e096201ac055006608741318259007a00d40a4800d004e069411a84591f7602842058134807b10e4966403582a200cc02a8431043a098c12c8109020200f402b8361268e001c01a848b13dd00f601985c300aa319c3aa874d0de61d643a4847d086204241dd8257043a11cc7c98f7507a6197c1ac86b308120eac0ba81ed025900ce02f803d00be00cc02f813b0142087413180551fca1c8c3ad81090342478c211833b020100f64c3823480670bb409d80a105a600cc04b8148806b0d8452c8d6f0916441c0a3843721a9000e1e684770006017c01a813b08d500d601a816f04c6000c02f8259043a0d8401e934303163fc201ec03502de096410e836108f6113c211803d0c7a1f8c7a5403d846a3ddc163934708e900d6131800300be1104238821d0676113c2118fd704d60ccc04b8281054e0a7c0c44003807a05441e6803502de11dc218825704b2120c23f868b0bbe32dc2da846b0c4647e472f85650ac614cc2988c5b19ea17b42df8002807b0f3423b803502de119c2188257043a0984131826b18ce06743ac87550e921bcc3a6803d06b20eac1fc85452666113c2e183d31e1e10241878175074e07bc03881ec807b04e4233821d04c63dd4223844f07a20c644154035879a11dc218821d04c609642ef83610726123424585ad26664d1a017c0050079008e70582131a51007e27d803e801312bc03d8552800b0024002915f00d9002600284d322be019400485df0046)))) (q (q (ReplayFast.packedGroup 6 0x8601082ae806300b411c80df00aa13dc6f5402d807e08ec6174023805a03fc0b9400b82be001a004c02f001200c4153801e801300c40068001046200c414e86e500720bfc01280090066011c011804900160e5c0724049853a04ec118808721ee016c0b0804901ea084c04f8d04801300c40008231007204ec012801705fe00240858f191e0a256c50490f7096a3dac20d806101ea0604727828709ee0b2459e40618276382c0a0827c801300c40008231053a1b9401c813b004a0bfc17e86f11e62403c7a480a1004603d40238061001601fc00480e480c304ec0c08b04808f04ec52340238276008a01cc001004a0c5400b80391c161594706403985aa0cda018c031004a000414081a9002e00e405a8007062a032c21091f503fd00e601881a9004a000401380070102382c168831508b20392018c001046200e4019833f004a01cc01c8117000208c40e080d3004a018478c803102ba181c02582a91412011a030c231157a0a04406824b0e06001c38f807c807300940008061003e00e414f806f087618346928c7480df403c19c82b700dd0186012800105020184039c29f00e5018600381a3002e08c40308f31084207fc0408e0b0db6218a030c23100c23d2404880228103092404c801680df3a441784061802e2af47058099049100960178025001a0182012c357000208c40308033004a05a2030c09505fe0d5c0408001046210f4030809d09a6003c08181f9054a3ad403f91f30f120e5c16481b1079a01ba04ec00106ae025403082310066020404e823b0a2609048f982d500e2021c024409580020d5c040804b199208c44918033022610f41a98095047605f410285130401028e07482048143031c6e7407f87060c7c03f409d81da02740b08dcd048a486404fc1d718e1027664c81d71a0e35b2047c00704620b441678217098e33241de89c681130b0433882f0810302041ab8137004b0a040124081826e02040008357087a001c118803308420a0404e8089001e023c26583cd0325023e867808f02cd0276118865701da411c18b90491ec6015204cc4f706350256810809d0161008642885f500422de44be408f87de34a2042c20700f2063a03fc0c3198901f61799127035501ee025801f013d01a60fc801880c307e4014403d992602b41344029801a01a401e80610032261c1d8800d033a058c1e681630d22151417182a3070a10ac2e280290eaa42343b184010c462b8c0ab406182c61a4400c8545001a06b4171829d00c2261c0bd83010762199c984902f16b601a40ce807b05460e142008433076618942e18f7e80c30a74045403d856a0a7414092f105620ec434d801902c6151400682e300f6107c215819d0b8a00f401487590eaa1e443b186210ca20cf42c984311d4100f6232846d007900a63c982388037379c0198d208033006400d83c50189006e1e18019809601f40068019050200e4150801f0006006c030811b023e0d5c53a895d011e4464014406180960064150800300720a04006807d0052018404c80d71a520b240078085015100263e882a120b2007c17f81ad001a00bc081800f09a6291c378867109160d5c11e8009012a48aa030c029009600641508003053a01843cf8ed30265018603e8019024e00a400d804b0542000c01c801f05fe0a740d6800d00fe1b942898acd01da023c21c8061097612d4126828b1e95023e53a84f7002d01861ee876f0a4a35bc7a585b28037012c00c82a100060bfc14e8039001a01fc015801b023e06641ce92c5095204ca00dc02f003200e4103802b009606b400d900f0de21aa4014401b8032012c1508f948033012c0d6807f0036023c4c3817100c200bc13c8ef300320d9436e4061809606b418086650036261c103817100fe019403081eb01350186030839c813700ac01f913d1ee20b04340408f803600ac02581ad0116023c019803f005e04a48d68987040d023e017801b1f2a04ba00dc08f0036026c02580750889026e025898701421084001804b056a003403e801f01350286019804b056a06b403e806522723dc4014803f09aa3b4c579409b94ba29d453b895d050a3d1200dc02f0036012c15a800d00fe01f40db8c6301364154225881d128a026424b8c6102b219cc0ec8d1a813302641e683fc81373c64129806b00be31b405c852703c61ba43b88f15012f32140ec81d31b15006e02581ad060219a43328683130e007c04782b5001a01fc03e90910396073426a801100363cac7b880450e62024c0bf83948127301412982bd048605ac31f80630f9d023e02581ad01f6022c180866704f600bc12981ea8117022c01781ea811700cc76d846f001a06d2042c6fd14c501fe03f83cd07ed01f6216807b879a058a03cc02f00f210f41a840798082211c015834721f6261c020802f1f2a3ea40258e91151d0106017804080e70acc025407180aa0f341924045808a00cc07780e718ba3f3402587ff09d64d6c1d5822c804b119421091410049018e0318313051a023c1e6822a80c7108403882cd00ce0a3403183cd0521019e03383cd053501c60ce84a50eaa1bcc038828d04e101c64c18a63083204c453f8ee480d7324c961806b03ae37f46fd8db7042a3642035cd5f1aa2353410a8d60808b013401980e701de0464086811f00d604740ae839706a602141e7883b27fe) (ReplayFast.packedGroup 5 0x67c0404001801e261c00193650002434c0cc80150006003c02e832d0265003e017800326ca000c01d80030002434c00a8011001e0174309829f201e3cc47e28089003604ca007c00100060cc494781fd040e003c1a3830709a2434c0cc9029002600540cf832105e237440c28f4915c60b0400c8e83092e096c4538d96801f403c183819905e1000e0118027005e003c4c38003004600cc1ab40038046010c0078025004606b4023806900520c04333866900061eac01a804500d602e404b805f18da190410a8067037e35540ec8c7a808b0dfc18e80828007003c01281ad060219a433286670d0601a4014929f004600840168047009200d40308cbf00b612ec7958f5b008a000c133808303b20baa024c00f00d200940d683010cce4a7c0118047006a018465f805b09763cac7ad80450c7e0fb40384023801e00340028023001e01a40128087035a04bc7b8844b056a04a416f80f7007e3b0403b86330581008e017800f00d200944c381ad025e3dc402391b9009200a4180805b01f21a0c3328031004601b402a81bd281602e40318673073e126a02ac00f004a06b4180866500d200a48dc8f7100b6008c02480f900da04bc023806f04762bcc02a824100e2502c1e680b9059a0be2020c06f07c24772007c00f087a002430d8f19001e00240204019811e0062014c1e70051021e11881e70115000e0f3809300050146028801880c7079c0314033846200ca03dc07b0005020600c8fab000501fe118894280fb349400c40778462180a03ac57f000501ce1188f9480df097c001406d9ea2000a032c2312835018682f800280b7079c26a404fa65e000a025c231098d012682a8002808f3f34001403983ee006201bc255000500d61298002806306e4001402d81ce000a011c1b7000500860778002803708c4113400f801e006c00580028037002403a8065019a108400781b900963eac010810d008a057412e84eb0cae006c46c924500ee492200dc0070cfe2be47d0801b009e309a010c00900ea01940258fab000e06e40668421001e3dc401082f10fa602241ba867f15f23e84428801a804301d403280091ee2012c7d581b70372033400781f31e7a15fc07d81c5057217dc26280210046006c0d380370716297c5c240238172080a010c1c504a200fc01080348037001c60c84c0801f003c0018009000a0334003804b00ea1084019801b01462ccc011802d09a6083a011c05504820b3c73d400f801201d40078f19008a18fc32b839d0305003e0048005019a01d421c842100963eac00383530062164c007825500720bc46648f8510a2008a01cc255037207cc748806d01f6)) (q (ReplayFast.packedGroup 4 0x2040288dd305a600f41054005930e067c003813b005e000c066800919260004008800f000a01fc029804a8023261c0cf8009005e000c000808100a2007403e843b1929003600382d11ba5002e0178df319250026017800300020334004800f0022007c00582b500d2021c006806505262012008c987000e0a3c124400f89a200ac0c782ef21a601cc62f803f002a3b02004c02f00060004004807b088a25b40268056801b02e41244009801200bc00180cd0002261c09d8007033e02040288249062a0a2405c92db00ea0a5a004c001005e007c4c3819f000602040288005000e04ec066800d0512003c0088ae30b16096c004401195ee0b4c1638976801f0004017801f130e067c001808100a2001409d80cd1f9201d401a8037217a013c21d8040801b0004017801f033e001409d8003019a13045a98ae30b16002624b936f00fa0f5a002d247011a10ec03e4003805e002400083e9033e07249b2900f00a1000601780030056003c0008073000500060028003000201e40fe800f001a06b415a802d00420c04332866900620c1c01a832710ce0af42708011084244ec02c401180f20bd2007c001000602140028001000606b40f583010cca026a002c0050006000403c8307001e01cc0cc819f089600e2007c001000601e4183819905e2) (q (ReplayFast.packedGroup 1 0x1e0008005003e005c0b880030012067c00380991bf6335c0058d90800f00041244005805e000c0668009000204ec4c38007033e001400b8315001a) (ReplayFast.packedGroup 0 0x5003e000401780030012001c15a8445062a25b478c804d0c7d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31076 : (runProg 6 (evenMask 217) (s31076,get4 s31076 0) p31076).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 57] [30] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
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
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h34 h40 h48 h76 h82 h84 h86 h88 h98 h104 h106
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u94 := (R u88 (R u86 (R u82 Z1113 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s31076 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4396 u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1218 88),(R Z5245 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2191,(R Z5851 u106 106),Z2191,Z2191⟩,⟨Z3106,(R (R (R Z7688 u34 34) u94 94) u98 98),Z3106,Z3106⟩⟩,⟨⟨(R Z270 u22 22),Z4759,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1394,(R Z5488 u106 106),Z1394,Z1394⟩,⟨(R u48 Z2363 48),Z6775,(R u48 Z2363 48),(R u48 Z2363 48)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z551 79),Z4859,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1655 u94 94),Z5605,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2670,(R Z7035 u70 70),Z2670,Z2670⟩,Z3563⟩,⟨⟨(R u79 Z746 79),Z5124,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u40 Z1927 40),(R Z5737 u106 106),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u113 Z2943 113),Z7389,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4492,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1268,(R Z5268 u84 84),Z1268,Z1268⟩,⟨Z2242,Z6246,Z2242,Z2242⟩,⟨Z3124,(R Z7726 u94 94),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z346 79),(R Z4778 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u76 Z1432 76),Z5529,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6838 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u76 Z608 76),Z4878,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1800,Z5650,Z1800,Z1800⟩,⟨(R u49 Z2701 49),(R (R Z7108 u34 34) u98 98),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3617⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z5146,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u40 Z1978 40),Z5762,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2990,(R (R (R Z7448 u34 34) u85 85) u98 98),Z2990,Z2990⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4604,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1301,(R (R Z5292 u84 84) u106 106),Z1301,Z1301⟩,⟨Z2295,(R (R Z6526 u94 94) u118 118),Z2295,Z2295⟩,⟨Z3195,(R (R Z7747 u34 34) u98 98),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z437 65),(R Z4819 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1497 u85 85) u94 94),Z5546,(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u113 Z2535 113),(R Z6896 u70 70),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3375⟩,⟨⟨(R u79 Z647 79),Z4903,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u40 Z1836 40),(R Z5673 u106 106),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2806,(R (R (R Z7135 u34 34) u98 98) u118 118),Z2806,Z2806⟩,Z3708⟩,⟨⟨Z925,(R Z5165 u106 106),Z925,Z925⟩,⟨(R u40 Z2042 40),Z5786,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u63 Z3023 63),(R Z7585 u94 94),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z4016⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4676,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1341,Z5451,Z1341,Z1341⟩,⟨Z2345,(R Z6713 u70 70),Z2345,Z2345⟩,⟨(R u63 Z3241 63),Z7788,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z484,Z4838,Z484,Z484⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5574,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2623 113),(R (R Z6988 u70 70) u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3508⟩,⟨⟨Z710,Z5099,Z710,Z710⟩,⟨Z1899,Z5716,Z1899,Z1899⟩,⟨Z2860,Z7342,Z2860,Z2860⟩,Z3765⟩,⟨⟨(R (R Z996 u18 18) u24 24),(R Z5222 u84 84),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R Z2133 u106 106),Z5814,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3073,(R (R Z7643 u34 34) u98 98),Z3073,Z3073⟩,(R Z4216 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4411,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 Z1228 88),(R Z5249 u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2212 u47 47),(R Z5986 u94 94),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3111,(R (R (R Z7693 u34 34) u94 94) u98 98),Z3111,Z3111⟩⟩,⟨⟨(R u15 Z305 15),Z4765,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1399,(R Z5493 u106 106),Z1399,Z1399⟩,⟨Z2368,(R Z6790 u85 85),Z2368,Z2368⟩,(R u63 Z3268 63)⟩,⟨⟨(R u76 Z593 76),Z4865,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5610 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2681,(R (R Z7058 u34 34) u98 98),Z2681,Z2681⟩,Z3578⟩,⟨⟨(R u79 Z750 79),Z5128,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1934,Z5746,Z1934,Z1934⟩,⟨(R u113 Z2953 113),(R Z7395 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4520,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1283 u81 81),(R Z5272 u84 84),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u48 Z2247 48),(R (R (R Z6312 u34 34) u85 85) u98 98),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u127 Z3151 127),(R Z7731 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u40 Z360 40),(R Z4783 u84 84),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R Z1442 u84 84),Z5533,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u49 Z2514 49),(R (R Z6843 u34 34) u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3320⟩,⟨⟨(R u76 Z612 76),(R Z4883 u106 106),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1813,Z5654,Z1813,Z1813⟩,⟨(R u49 Z2719 49),(R (R (R Z7118 u34 34) u94 94) u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3644⟩,⟨⟨(R u79 Z787 79),(R Z5150 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z2025 u104 104),Z5767,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3002,(R (R (R Z7452 u34 34) u85 85) u98 98),Z3002,Z3002⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4624 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1313 u18 18),(R Z5300 u84 84),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨(R Z2318 u47 47),(R (R Z6537 u34 34) u98 98),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3201,(R (R (R Z7757 u34 34) u98 98) u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z447 65),Z4824,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1506,(R Z5552 u106 106),Z1506,Z1506⟩,⟨(R u49 Z2542 49),(R Z6929 u70 70),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3412⟩,⟨⟨(R u79 Z658 79),(R Z5062 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1853,Z5685,Z1853,Z1853⟩,⟨(R u63 Z2826 63),Z7166,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3719⟩,⟨⟨Z963,(R Z5173 u106 106),Z963,Z963⟩,⟨(R u48 (R u40 Z2048 40) 48),Z5793,(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R u63 Z3037 63),(R (R Z7594 u34 34) u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4032⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4700,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1366,(R Z5457 u106 106),Z1366,Z1366⟩,⟨(R u48 Z2350 48),(R (R (R Z6721 u34 34) u70 70) u98 98),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3250 127),Z7843,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z491,Z4844,Z491,Z491⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5584,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2634 113),(R (R (R Z6993 u34 34) u70 70) u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3517⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z5104,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1906,Z5723,Z1906,Z1906⟩,⟨(R u88 Z2892 88),(R Z7350 u94 94),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3774⟩,⟨⟨Z1141,(R Z5226 u84 84),Z1141,Z1141⟩,⟨Z2139,(R Z5820 u106 106),Z2139,Z2139⟩,⟨Z3087,(R (R Z7648 u34 34) u98 98),Z3087,Z3087⟩,(R Z4232 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4436,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1256,(R Z5257 u84 84),Z1256,Z1256⟩,⟨Z2224,(R (R (R Z6062 u34 34) u70 70) u98 98),Z2224,Z2224⟩,⟨Z3115,(R Z7701 u94 94),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z328 79),(R Z4770 u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1407,Z5512,Z1407,Z1407⟩,⟨Z2394,(R Z6818 u94 94),Z2394,Z2394⟩,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R u76 Z600 76),(R Z4869 u106 106),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1782,(R Z5618 u106 106),Z1782,Z1782⟩,⟨Z2690,(R Z7077 u85 85),Z2690,Z2690⟩,Z3593⟩,⟨⟨(R u79 Z754 79),Z5136,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1944,Z5753,Z1944,Z1944⟩,⟨Z2961,(R Z7431 u85 85),Z2961,Z2961⟩,Z3860⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4560,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1288,(R Z5277 u84 84),Z1288,Z1288⟩,⟨(R u48 Z2254 48),(R (R Z6412 u34 34) u98 98),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u127 Z3162 127),(R (R Z7738 u34 34) u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4806 u106 106),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1454,Z5537,Z1454,Z1454⟩,⟨(R u113 Z2525 113),(R (R Z6847 u34 34) u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3325⟩,⟨⟨(R u76 Z616 76),(R Z4888 u106 106),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1818,Z5660,Z1818,Z1818⟩,⟨Z2755,(R Z7125 u94 94),Z2755,Z2755⟩,Z3663⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5156,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u48 (R u40 Z2032 40) 48),(R Z5772 u106 106),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R Z3012 u106 106),(R (R Z7488 u85 85) u118 118),(R Z3012 u106 106),(R Z3012 u106 106)⟩,(R Z3984 u84 84)⟩⟩,⟨⟨⟨Z147,Z4648,Z147,Z147⟩,⟨Z1318,(R Z5310 u84 84),Z1318,Z1318⟩,⟨Z2329,(R (R Z6556 u34 34) u98 98),Z2329,Z2329⟩,⟨(R (R Z3225 u94 94) u118 118),(R (R (R Z7761 u34 34) u98 98) u118 118),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨Z455,Z4828,Z455,Z455⟩,⟨Z1513,Z5558,Z1513,Z1513⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R (R Z6972 u34 34) u70 70) u98 98),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3418⟩,⟨⟨Z671,(R Z5067 u84 84),Z671,Z671⟩,⟨(R (R Z1866 u98 98) u104 104),Z5706,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u127 Z2841 127),Z7320,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3739⟩,⟨⟨(R (R Z967 u81 81) u84 84),Z5182,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2083,(R Z5799 u106 106),Z2083,Z2083⟩,⟨(R u127 Z3051 127),Z7629,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4152⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4732,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1375,(R Z5466 u106 106),Z1375,Z1375⟩,⟨Z2354,Z6735,Z2354,Z2354⟩,⟨(R u127 Z3254 127),(R Z7848 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z510 u106 106),Z4850,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1619,Z5589,Z1619,Z1619⟩,⟨Z2647,(R (R (R Z6998 u34 34) u70 70) u98 98),Z2647,Z2647⟩,Z3525⟩,⟨⟨(R u15 Z731 15),Z5112,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1913,Z5727,Z1913,Z1913⟩,⟨(R u49 Z2920 49),(R (R Z7354 u34 34) u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3810⟩,⟨⟨(R u88 Z1161 88),(R Z5234 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2146,Z5835,Z2146,Z2146⟩,⟨Z3094,Z7678,Z3094,Z3094⟩,Z4332⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4460,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1262,(R (R Z5261 u84 84) u106 106),Z1262,Z1262⟩,⟨Z2237,(R Z6128 u94 94),Z2237,Z2237⟩,⟨Z3120,(R Z7722 u94 94),Z3120,Z3120⟩⟩,⟨⟨(R u79 Z340 79),(R Z4774 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u76 Z1423 76),Z5521,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R Z2398 u112 112),(R (R (R Z6829 u34 34) u94 94) u98 98),(R Z2398 u112 112),(R Z2398 u112 112)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u76 Z604 76),Z4874,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1796,Z5630,Z1796,Z1796⟩,⟨(R Z2697 u84 84),(R (R Z7097 u34 34) u98 98),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3613⟩,⟨⟨(R u15 Z760 15),Z5140,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),Z5758,(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨Z2981,(R (R Z7443 u85 85) u94 94),Z2981,Z2981⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4588,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1294,(R Z5284 u84 84),Z1294,Z1294⟩,⟨(R u76 Z2277 76),Z6492,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u127 Z3166 127),(R (R Z7743 u34 34) u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4815,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1492,Z5542,Z1492,Z1492⟩,⟨(R u113 Z2530 113),Z6882,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3359⟩,⟨⟨(R u15 Z622 15),Z4895,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1826,(R Z5665 u106 106),Z1826,Z1826⟩,⟨(R Z2776 u22 22),(R (R Z7131 u34 34) u98 98),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3697⟩,⟨⟨(R u86 (R u82 Z908 82) 86),Z5160,(R u86 (R u82 Z908 82) 86),(R u86 (R u82 Z908 82) 86)⟩,⟨(R u48 (R u40 Z2038 40) 48),Z5778,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R Z3016 u106 106),Z7577,(R Z3016 u106 106),(R Z3016 u106 106)⟩,Z4000⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4663 u106 106),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u82 Z1328 82),Z5429,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2341,(R (R (R Z6564 u34 34) u98 98) u118 118),Z2341,Z2341⟩,⟨(R (R Z3229 u94 94) u118 118),(R (R Z7765 u34 34) u98 98),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R Z480 u12 12),Z4833,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R Z1526 u22 22),(R Z5566 u106 106),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u49 Z2598 49),(R (R Z6980 u70 70) u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3460⟩,⟨⟨Z691,(R Z5072 u84 84),Z691,Z691⟩,⟨Z1871,(R Z5710 u106 106),Z1871,Z1871⟩,⟨(R u127 Z2850 127),(R (R Z7333 u34 34) u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3760⟩,⟨⟨Z990,Z5191,Z990,Z990⟩,⟨Z2122,Z5805,Z2122,Z2122⟩,⟨(R u127 Z3062 127),(R Z7639 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4168⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z4755,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1389,(R Z5474 u106 106),Z1389,Z1389⟩,⟨(R u48 Z2359 48),(R Z6764 u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4854,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1630 u24 24),Z5598,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2666,(R Z7028 u70 70),Z2666,Z2666⟩,Z3557⟩,⟨⟨(R u79 Z742 79),Z5116,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1920,(R Z5732 u106 106),Z1920,Z1920⟩,⟨(R u49 Z2929 49),(R (R Z7359 u34 34) u98 98),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3816⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),(R Z5238 u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2155,(R Z5842 u106 106),Z2155,Z2155⟩,⟨Z3099,Z7684,Z3099,Z3099⟩,Z4352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4400,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5246 u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2193,(R Z5852 u106 106),Z2193,Z2193⟩,⟨Z3108,(R (R (R Z7689 u34 34) u94 94) u98 98),Z3108,Z3108⟩⟩,⟨⟨(R Z271 u22 22),Z4760,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1395,(R Z5489 u106 106),Z1395,Z1395⟩,⟨(R u48 Z2364 48),(R Z6777 u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3264⟩,⟨⟨(R u79 Z555 79),Z4860,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5606,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2671,(R (R Z7036 u70 70) u118 118),Z2671,Z2671⟩,Z3566⟩,⟨⟨(R u79 Z747 79),Z5125,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 Z1928 40),Z5740,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u113 Z2946 113),(R Z7390 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3842⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4496,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1271,(R Z5269 u84 84),Z1271,Z1271⟩,⟨(R u48 Z2243 48),(R (R Z6254 u34 34) u98 98),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u63 Z3127 63),(R Z7727 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z349,(R Z4779 u84 84),Z349,Z349⟩,⟨Z1433,Z5530,Z1433,Z1433⟩,⟨(R u48 (R u40 Z2465 40) 48),(R (R Z6839 u34 34) u98 98),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,(R Z3316 u112 112)⟩,⟨⟨(R u76 Z609 76),Z4880,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1808,Z5651,Z1808,Z1808⟩,⟨(R u49 Z2705 49),Z7114,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3618⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z5147,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z2015,Z5763,Z2015,Z2015⟩,⟨Z2992,(R (R (R Z7449 u34 34) u85 85) u98 98),Z2992,Z2992⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4612,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1304,(R (R Z5295 u84 84) u106 106),Z1304,Z1304⟩,⟨Z2300,(R Z6530 u94 94),Z2300,Z2300⟩,⟨Z3196,(R (R Z7754 u34 34) u98 98),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z440 65),Z4820,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1501,Z5548,Z1501,Z1501⟩,⟨(R u113 Z2537 113),(R Z6920 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3376⟩,⟨⟨(R u79 Z648 79),(R Z5059 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u40 Z1837 40),Z5677,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u63 Z2814 63),(R (R Z7136 u34 34) u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3710⟩,⟨⟨Z941,Z5169,Z941,Z941⟩,⟨(R u48 (R u40 Z2044 40) 48),Z5787,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u63 Z3024 63),(R Z7587 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4020⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4684,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1343,Z5452,Z1343,Z1343⟩,⟨Z2347,(R Z6715 u70 70),Z2347,Z2347⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7816,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R Z485 u12 12),Z4839,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5575,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2624 113),(R (R Z6989 u70 70) u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3510⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z5100,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1900,Z5717,Z1900,Z1900⟩,⟨(R u40 Z2862 40),(R (R (R Z7343 u34 34) u94 94) u98 98),(R u40 Z2862 40),(R u40 Z2862 40)⟩,Z3767⟩,⟨⟨(R Z1046 u22 22),(R Z5223 u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2134 u106 106),Z5815,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3082,(R (R Z7644 u34 34) u98 98),Z3082,Z3082⟩,(R Z4220 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4416,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5251 u84 84) u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2214 u47 47),(R (R Z5990 u34 34) u98 98),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3112,(R (R (R Z7694 u34 34) u94 94) u98 98),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z308 15),Z4766,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1401,Z5509,Z1401,Z1401⟩,⟨Z2382,(R Z6792 u85 85),Z2382,Z2382⟩,(R u63 Z3269 63)⟩,⟨⟨(R u76 Z594 76),Z4866,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5614,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2684,Z7064,Z2684,Z2684⟩,Z3579⟩,⟨⟨(R u79 Z751 79),Z5129,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z1938 40),Z5750,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u113 Z2955 113),Z7396,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4524,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1285 u81 81),(R Z5274 u84 84),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u48 Z2248 48),Z6404,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u127 Z3152 127),(R (R Z7735 u34 34) u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z364,Z4799,Z364,Z364⟩,⟨Z1447,Z5534,Z1447,Z1447⟩,⟨(R u49 Z2518 49),(R (R Z6844 u34 34) u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3321⟩,⟨⟨(R u76 Z613 76),(R Z4884 u106 106),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1814,Z5655,Z1814,Z1814⟩,⟨(R u113 Z2738 113),(R Z7119 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3647⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z5152,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z2027 u104 104),(R Z5768 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3004,(R Z7480 u85 85),Z3004,Z3004⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4628,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1314 u18 18),(R Z5301 u84 84),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R Z2319 u47 47),(R (R Z6546 u34 34) u98 98),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3209,(R (R Z7758 u34 34) u98 98),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z449 65),Z4825,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1507,Z5553,Z1507,Z1507⟩,⟨(R u49 Z2543 49),(R (R (R (R Z6936 u34 34) u70 70) u85 85) u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3413⟩,⟨⟨(R u79 Z659 79),(R Z5063 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1854,(R Z5690 u106 106),Z1854,Z1854⟩,⟨(R u127 Z2834 127),Z7167,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3722⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R Z5175 u106 106),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u40 Z2049 40),Z5794,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u127 Z3045 127),(R (R (R Z7595 u34 34) u98 98) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4040⟩⟩,⟨⟨⟨Z194,Z4708,Z194,Z194⟩,⟨Z1369,Z5462,Z1369,Z1369⟩,⟨(R u48 Z2351 48),(R Z6727 u70 70),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3251 127),Z7845,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u76 Z496 76),Z4847,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5585,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2635 113),(R (R (R Z6995 u34 34) u70 70) u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3521⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z5105,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1907,Z5724,Z1907,Z1907⟩,⟨(R u88 Z2903 88),(R (R Z7351 u94 94) u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3793⟩,⟨⟨Z1142,(R (R Z5228 u84 84) u106 106),Z1142,Z1142⟩,⟨Z2140,(R Z5821 u106 106),Z2140,Z2140⟩,⟨Z3091,(R (R Z7649 u34 34) u98 98),Z3091,Z3091⟩,(R Z4241 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4440,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1257,(R Z5258 u84 84),Z1257,Z1257⟩,⟨Z2229,(R (R (R Z6064 u34 34) u70 70) u98 98),Z2229,Z2229⟩,⟨Z3117,(R Z7707 u94 94),Z3117,Z3117⟩⟩,⟨⟨(R u79 Z331 79),(R Z4771 u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1409,(R Z5514 u106 106),Z1409,Z1409⟩,⟨(R (R Z2395 u106 106) u112 112),(R (R Z6819 u34 34) u98 98),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u76 Z601 76),Z4870,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1783,Z5622,Z1783,Z1783⟩,⟨Z2694,(R Z7079 u85 85),Z2694,Z2694⟩,Z3598⟩,⟨⟨(R u79 Z755 79),Z5137,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R (R Z1971 u98 98) u104 104) u118 118),(R Z5754 u106 106),(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R (R Z1971 u98 98) u104 104) u118 118)⟩,⟨Z2965,(R Z7433 u85 85),Z2965,Z2965⟩,Z3861⟩⟩,⟨⟨⟨Z88,(R Z4564 u106 106),Z88,Z88⟩,⟨Z1289,(R (R Z5278 u84 84) u106 106),Z1289,Z1289⟩,⟨Z2256,(R Z6452 u94 94),Z2256,Z2256⟩,⟨(R u127 Z3163 127),(R (R (R Z7739 u34 34) u98 98) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z406,Z4808,Z406,Z406⟩,⟨Z1455,Z5539,Z1455,Z1455⟩,⟨(R u113 Z2526 113),(R Z6876 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3326⟩,⟨⟨(R u76 Z617 76),Z4889,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R u40 Z1823 40),Z5661,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2764,(R Z7127 u94 94),Z2764,Z2764⟩,Z3668⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5157,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 Z2033 40),(R Z5773 u106 106),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z3013,(R Z7567 u94 94),Z3013,Z3013⟩,Z3992⟩⟩,⟨⟨⟨Z160,(R Z4652 u106 106),Z160,Z160⟩,⟨(R u82 Z1322 82),(R Z5311 u84 84),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2330,(R (R Z6557 u34 34) u98 98),Z2330,Z2330⟩,⟨(R Z3226 u94 94),(R (R Z7762 u34 34) u98 98),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z459,Z4829,Z459,Z459⟩,⟨Z1516,(R Z5559 u106 106),Z1516,Z1516⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6977 u70 70),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3420⟩,⟨⟨Z688,(R Z5068 u84 84),Z688,Z688⟩,⟨(R (R Z1867 u98 98) u104 104),Z5707,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u127 Z2846 127),(R Z7321 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3756⟩,⟨⟨Z978,Z5185,Z978,Z978⟩,⟨Z2084,(R Z5800 u106 106),Z2084,Z2084⟩,⟨(R u127 Z3056 127),(R (R (R Z7633 u34 34) u94 94) u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4156⟩⟩,⟨⟨⟨Z218,(R Z4751 u84 84),Z218,Z218⟩,⟨Z1376,Z5470,Z1376,Z1376⟩,⟨Z2355,(R Z6737 u94 94),Z2355,Z2355⟩,⟨(R u127 Z3255 127),Z7850,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z512,Z4851,Z512,Z512⟩,⟨(R Z1627 u24 24),Z5595,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2652,(R (R (R (R Z6999 u34 34) u70 70) u98 98) u118 118),Z2652,Z2652⟩,Z3536⟩,⟨⟨(R u15 Z732 15),Z5113,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1917,Z5729,Z1917,Z1917⟩,⟨(R u49 Z2921 49),(R (R Z7356 u34 34) u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3811⟩,⟨⟨(R u88 Z1162 88),(R Z5235 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2148,Z5836,Z2148,Z2148⟩,⟨Z3095,Z7679,Z3095,Z3095⟩,Z4336⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4476,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1264,(R Z5265 u84 84),Z1264,Z1264⟩,⟨Z2238,(R (R Z6130 u34 34) u98 98),Z2238,Z2238⟩,⟨Z3121,(R Z7723 u94 94),Z3121,Z3121⟩⟩,⟨⟨(R u79 Z341 79),(R Z4775 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1424,Z5522,Z1424,Z1424⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z6834 u94 94),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u76 Z605 76),Z4875,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1797,(R Z5635 u106 106),Z1797,Z1797⟩,⟨(R Z2698 u84 84),Z7102,(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3614⟩,⟨⟨(R u15 Z761 15),(R Z5141 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R (R Z1975 u70 70) u98 98) u118 118),Z5759,(R (R (R Z1975 u70 70) u98 98) u118 118),(R (R (R Z1975 u70 70) u98 98) u118 118)⟩,⟨Z2984,(R (R (R Z7444 u34 34) u85 85) u98 98),Z2984,Z2984⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4592,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1295,(R (R Z5285 u84 84) u106 106),Z1295,Z1295⟩,⟨(R u76 Z2278 76),(R (R (R Z6494 u34 34) u94 94) u98 98),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3175,(R (R Z7744 u34 34) u98 98),Z3175,Z3175⟩⟩,⟨⟨(R u1 Z423 1),Z4816,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1494 u85 85) u94 94),Z5543,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u113 Z2531 113),(R Z6883 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3363⟩,⟨⟨(R u15 Z634 15),Z4896,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1827,Z5669,Z1827,Z1827⟩,⟨(R Z2777 u22 22),(R (R Z7132 u34 34) u98 98),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3703⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),Z5162,(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨(R u48 (R u40 Z2039 40) 48),Z5780,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R Z3017 u106 106),(R (R (R Z7578 u34 34) u94 94) u98 98),(R Z3017 u106 106),(R Z3017 u106 106)⟩,Z4004⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z4664 u106 106),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u82 Z1329 82),Z5431,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2342,(R (R Z6565 u34 34) u98 98),Z2342,Z2342⟩,⟨(R u63 Z3233 63),(R (R (R Z7766 u34 34) u98 98) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z481 u12 12),Z4835,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1553,(R Z5569 u106 106),Z1553,Z1553⟩,⟨(R u49 Z2610 49),(R Z6981 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3465⟩,⟨⟨Z694,Z5090,Z694,Z694⟩,⟨Z1873,Z5711,Z1873,Z1873⟩,⟨(R u127 Z2852 127),Z7339,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3762⟩,⟨⟨(R (R Z991 u18 18) u24 24),Z5192,(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨Z2128,Z5808,Z2128,Z2128⟩,⟨(R u127 Z3063 127),(R Z7640 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4172⟩⟩,⟨⟨⟨Z262,Z4756,Z262,Z262⟩,⟨Z1390,Z5478,Z1390,Z1390⟩,⟨(R u48 Z2360 48),Z6766,(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4856,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1631 u24 24),Z5599,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2667,(R Z7030 u70 70),Z2667,Z2667⟩,Z3559⟩,⟨⟨(R u79 Z743 79),Z5117,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1922,(R Z5733 u106 106),Z1922,Z1922⟩,⟨(R u49 Z2930 49),(R (R (R Z7360 u34 34) u98 98) u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3817⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),(R Z5239 u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2159,(R Z5844 u106 106),Z2159,Z2159⟩,⟨Z3100,(R Z7685 u118 118),Z3100,Z3100⟩,Z4360⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4404,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5247 u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2210 u47 47),Z5868,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3109,(R (R (R Z7691 u34 34) u94 94) u98 98),Z3109,Z3109⟩⟩,⟨⟨(R Z272 u22 22),(R Z4761 u106 106),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1396,(R Z5491 u106 106),Z1396,Z1396⟩,⟨Z2366,Z6778,Z2366,Z2366⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z556 79),(R Z4861 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5607,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2678,Z7055,Z2678,Z2678⟩,Z3572⟩,⟨⟨(R u79 Z748 79),Z5126,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1932,Z5741,Z1932,Z1932⟩,⟨(R u113 Z2947 113),Z7391,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3843⟩⟩,⟨⟨⟨Z35,Z4504,Z35,Z35⟩,⟨Z1277,(R (R Z5270 u84 84) u106 106),Z1277,Z1277⟩,⟨Z2244,(R (R Z6256 u34 34) u98 98),Z2244,Z2244⟩,⟨(R u63 Z3128 63),(R (R Z7728 u94 94) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z353,(R Z4781 u84 84),Z353,Z353⟩,⟨(R u76 Z1436 76),Z5531,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u48 (R Z2477 u47 47) 48),(R (R Z6840 u34 34) u98 98),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,Z3317⟩,⟨⟨(R u76 Z610 76),Z4881,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1809,Z5652,Z1809,Z1809⟩,⟨(R u49 Z2706 49),Z7115,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3619⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5148,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z2016,Z5765,Z2016,Z2016⟩,⟨Z2995,(R (R (R Z7450 u34 34) u85 85) u98 98),Z2995,Z2995⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4616,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1307,(R (R Z5296 u84 84) u106 106),Z1307,Z1307⟩,⟨(R Z2316 u47 47),(R Z6532 u94 94),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3197,(R (R Z7755 u34 34) u98 98),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z441 65),Z4821,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1503,Z5549,Z1503,Z1503⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R (R Z6922 u34 34) u70 70) u98 98),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3378⟩,⟨⟨(R u79 Z656 79),(R Z5060 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1838,Z5678,Z1838,Z1838⟩,⟨(R u63 Z2815 63),Z7163,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3716⟩,⟨⟨Z960,Z5170,Z960,Z960⟩,⟨(R u48 (R u40 Z2045 40) 48),Z5788,(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R u63 Z3025 63),(R (R Z7588 u34 34) u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4024 u106 106)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4688,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1363,Z5454,Z1363,Z1363⟩,⟨Z2348,(R Z6719 u70 70),Z2348,Z2348⟩,⟨(R u127 Z3248 127),Z7833,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u76 Z486 76),Z4840,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5578,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2632 113),(R (R Z6991 u70 70) u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3512⟩,⟨⟨(R Z719 u70 70),Z5101,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1901,(R Z5718 u106 106),Z1901,Z1901⟩,⟨(R u40 Z2871 40),(R Z7348 u94 94),(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3771⟩,⟨⟨(R Z1048 u22 22),(R Z5224 u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2135,Z5816,Z2135,Z2135⟩,⟨Z3085,(R (R Z7646 u34 34) u98 98),Z3085,Z3085⟩,(R Z4224 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4420,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1235,(R Z5255 u84 84),Z1235,Z1235⟩,⟨Z2217,(R (R Z5992 u34 34) u98 98),Z2217,Z2217⟩,⟨Z3113,(R (R (R (R Z7695 u34 34) u94 94) u98 98) u118 118),Z3113,Z3113⟩⟩,⟨⟨(R u15 Z309 15),Z4767,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1403,Z5510,Z1403,Z1403⟩,⟨Z2383,(R Z6807 u94 94),Z2383,Z2383⟩,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R u76 Z595 76),Z4867,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5615,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2685,(R (R Z7071 u85 85) u94 94),Z2685,Z2685⟩,Z3589⟩,⟨⟨(R u79 Z752 79),(R Z5131 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u40 Z1939 40),Z5751,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u113 Z2956 113),(R (R (R Z7413 u34 34) u85 85) u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4544,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1286 u81 81),(R Z5275 u84 84),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2250,(R Z6408 u94 94),Z2250,Z2250⟩,⟨(R u127 Z3153 127),(R (R Z7736 u34 34) u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u40 Z366 40),Z4803,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1452,(R Z5535 u106 106),Z1452,Z1452⟩,⟨(R u49 Z2519 49),(R (R Z6845 u34 34) u98 98),(R u49 Z2519 49),(R u49 Z2519 49)⟩,Z3323⟩,⟨⟨(R u76 Z614 76),(R Z4886 u106 106),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1815,(R Z5656 u106 106),Z1815,Z1815⟩,⟨(R u113 Z2743 113),(R Z7120 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3649⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5154,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z2028 u104 104),(R Z5769 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3006,(R Z7485 u85 85),Z3006,Z3006⟩,Z3885⟩⟩,⟨⟨⟨Z139,Z4632,Z139,Z139⟩,⟨(R u82 Z1316 82),(R Z5304 u84 84),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2326,(R (R Z6548 u34 34) u98 98),Z2326,Z2326⟩,⟨Z3215,(R (R Z7759 u34 34) u98 98),Z3215,Z3215⟩⟩,⟨⟨(R u65 Z450 65),Z4826,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1510,Z5556,Z1510,Z1510⟩,⟨(R u49 Z2546 49),(R (R (R Z6961 u34 34) u70 70) u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3415⟩,⟨⟨(R u79 Z660 79),(R Z5064 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1864,(R Z5692 u106 106),Z1864,Z1864⟩,⟨(R u127 Z2837 127),(R Z7295 u85 85),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3733⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R Z5176 u106 106),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u48 (R u40 Z2050 40) 48),(R Z5796 u106 106),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u127 Z3049 127),(R (R Z7596 u34 34) u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4048⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4724,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1370,Z5463,Z1370,Z1370⟩,⟨(R u48 Z2352 48),(R Z6728 u70 70),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3252 127),(R Z7846 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u76 Z497 76),Z4848,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1606,Z5586,Z1606,Z1606⟩,⟨(R u113 Z2636 113),(R (R (R Z6996 u34 34) u70 70) u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3522⟩,⟨⟨(R u15 Z726 15),Z5106,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1911,(R Z5725 u106 106),Z1911,Z1911⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z7352 u94 94),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3794⟩,⟨⟨(R Z1153 u24 24),(R Z5232 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2142,Z5825,Z2142,Z2142⟩,⟨Z3092,(R (R (R Z7650 u34 34) u98 98) u118 118),Z3092,Z3092⟩,(R Z4243 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4444 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1259,(R Z5259 u84 84),Z1259,Z1259⟩,⟨Z2235,Z6120,Z2235,Z2235⟩,⟨Z3118,(R Z7708 u94 94),Z3118,Z3118⟩⟩,⟨⟨(R u79 Z334 79),(R Z4772 u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1412,Z5518,Z1412,Z1412⟩,⟨(R (R Z2396 u106 106) u112 112),Z6824,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R u76 Z602 76),Z4871,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1788,Z5623,Z1788,Z1788⟩,⟨(R Z2695 u84 84),Z7095,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3601⟩,⟨⟨(R u79 Z757 79),Z5138,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R (R Z1972 u70 70) u98 98) u104 104),Z5755,(R (R (R Z1972 u70 70) u98 98) u104 104),(R (R (R Z1972 u70 70) u98 98) u104 104)⟩,⟨Z2977,(R (R (R (R Z7434 u34 34) u85 85) u94 94) u98 98),Z2977,Z2977⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4568,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1291,(R Z5282 u84 84),Z1291,Z1291⟩,⟨(R u48 Z2259 48),(R (R Z6454 u34 34) u98 98),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u127 Z3164 127),(R (R Z7740 u34 34) u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4810,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1470,Z5540,Z1470,Z1470⟩,⟨(R u113 Z2527 113),Z6878,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3352⟩,⟨⟨Z618,Z4891,Z618,Z618⟩,⟨(R u40 Z1824 40),Z5662,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2774,(R (R Z7128 u34 34) u98 98),Z2774,Z2774⟩,Z3694⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5158 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u48 (R u40 Z2035 40) 48),Z5776,(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R Z3014 u106 106),(R (R Z7568 u34 34) u98 98),(R Z3014 u106 106),(R Z3014 u106 106)⟩,Z3993⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4656 u106 106),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u82 Z1323 82),(R Z5312 u84 84),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2338,(R (R Z6560 u34 34) u98 98),Z2338,Z2338⟩,⟨(R (R Z3227 u94 94) u118 118),(R (R Z7763 u34 34) u98 98),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨Z477,(R Z4831 u106 106),Z477,Z477⟩,⟨Z1519,Z5563,Z1519,Z1519⟩,⟨Z2594,(R Z6978 u70 70),Z2594,Z2594⟩,Z3452⟩,⟨⟨Z689,(R Z5070 u84 84),Z689,Z689⟩,⟨(R Z1868 u98 98),Z5708,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u127 Z2847 127),Z7329,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3758⟩,⟨⟨Z979,Z5186,Z979,Z979⟩,⟨Z2107,(R Z5801 u106 106),Z2107,Z2107⟩,⟨(R u127 Z3057 127),(R Z7637 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4160⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4753,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1382,Z5471,Z1382,Z1382⟩,⟨Z2357,(R (R Z6738 u34 34) u98 98),Z2357,Z2357⟩,⟨(R u127 Z3256 127),(R Z7852 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4852 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1628 u24 24),Z5596,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2664,(R (R (R Z7000 u34 34) u70 70) u98 98),Z2664,Z2664⟩,Z3542⟩,⟨⟨(R u15 Z735 15),Z5114,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1918,Z5730,Z1918,Z1918⟩,⟨(R u49 Z2926 49),(R (R Z7357 u34 34) u98 98),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3813⟩,⟨⟨Z1174,(R Z5236 u84 84),Z1174,Z1174⟩,⟨Z2149,(R Z5840 u106 106),Z2149,Z2149⟩,⟨Z3096,Z7682,Z3096,Z3096⟩,Z4340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4480,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1265,(R Z5266 u84 84),Z1265,Z1265⟩,⟨Z2240,(R (R Z6132 u34 34) u98 98),Z2240,Z2240⟩,⟨Z3122,(R Z7724 u94 94),Z3122,Z3122⟩⟩,⟨⟨(R u79 Z343 79),(R Z4776 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u76 Z1426 76),Z5523,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6835 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u76 Z606 76),(R Z4876 u106 106),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1798,(R Z5636 u106 106),Z1798,Z1798⟩,⟨(R Z2699 u84 84),Z7104,(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3615⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z5143,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118),Z5760,(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118),(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118)⟩,⟨Z2987,(R (R (R Z7445 u34 34) u85 85) u98 98),Z2987,Z2987⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4596 u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1298,(R Z5289 u84 84),Z1298,Z1298⟩,⟨(R u76 Z2288 76),(R (R (R Z6496 u34 34) u94 94) u98 98),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3177,(R (R Z7745 u34 34) u98 98),Z3177,Z3177⟩⟩,⟨⟨(R u1 Z426 1),Z4817,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5544 u106 106),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u113 Z2532 113),(R Z6889 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3372⟩,⟨⟨(R u79 Z645 79),Z4901,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1828,Z5670,Z1828,Z1828⟩,⟨(R Z2778 u22 22),(R (R Z7133 u34 34) u98 98),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3704⟩,⟨⟨Z917,Z5163,Z917,Z917⟩,⟨(R u40 Z2040 40),Z5781,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3018,(R Z7583 u94 94),Z3018,Z3018⟩,Z4008⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4668 u106 106),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u82 Z1334 82),Z5433,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2343,(R (R Z6566 u34 34) u98 98),Z2343,Z2343⟩,⟨(R u63 Z3237 63),(R (R Z7767 u34 34) u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z482 u12 12),Z4836,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5570 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2621 113),(R (R (R (R Z6982 u34 34) u70 70) u94 94) u98 98),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3498⟩,⟨⟨Z695,Z5092,Z695,Z695⟩,⟨Z1894,Z5714,Z1894,Z1894⟩,⟨Z2855,Z7340,Z2855,Z2855⟩,Z3763⟩,⟨⟨(R (R Z992 u18 18) u24 24),(R Z5210 u84 84),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R Z2130 u106 106),Z5809,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3068,(R (R Z7641 u94 94) u118 118),Z3068,Z3068⟩,Z4180⟩⟩,⟨⟨⟨(R Z268 u22 22),Z4757,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1392,(R Z5481 u106 106),Z1392,Z1392⟩,⟨(R u48 Z2361 48),(R Z6768 u94 94),(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4857,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u88 Z1649 88),Z5600,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2668,(R Z7031 u70 70),Z2668,Z2668⟩,Z3560⟩,⟨⟨(R u79 Z744 79),Z5118,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1923,(R Z5735 u106 106),Z1923,Z1923⟩,⟨(R u49 Z2932 49),(R (R Z7361 u34 34) u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3823⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5240 u84 84) u106 106),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2161 u34 34),(R Z5846 u106 106),(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z3101,Z7686,Z3101,Z3101⟩,Z4384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4409,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5248 u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2211 u47 47),Z5872,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3110,(R (R (R Z7692 u34 34) u94 94) u98 98),Z3110,Z3110⟩⟩,⟨⟨(R Z273 u22 22),Z4763,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1398,(R Z5492 u106 106),Z1398,Z1398⟩,⟨Z2367,(R (R (R Z6783 u34 34) u85 85) u98 98),Z2367,Z2367⟩,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R u79 Z557 79),Z4863,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5608,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2679,(R Z7057 u94 94),Z2679,Z2679⟩,Z3575⟩,⟨⟨(R u79 Z749 79),Z5127,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1933,Z5744,Z1933,Z1933⟩,⟨(R u113 Z2952 113),Z7392,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4512,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1282 u81 81),(R Z5271 u84 84),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2245,(R (R (R Z6310 u34 34) u85 85) u98 98),Z2245,Z2245⟩,⟨(R u63 Z3140 63),(R Z7729 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u40 Z357 40),(R Z4782 u84 84),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u76 Z1439 76),Z5532,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u49 Z2510 49),(R (R Z6842 u34 34) u98 98),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3319⟩,⟨⟨(R u76 Z611 76),Z4882,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1812,Z5653,Z1812,Z1812⟩,⟨(R u49 Z2707 49),Z7117,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3620⟩,⟨⟨(R u79 Z786 79),Z5149,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2024 u104 104),Z5766,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2998,(R (R (R (R Z7451 u34 34) u85 85) u98 98) u118 118),Z2998,Z2998⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4620,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1310 u18 18),(R (R Z5297 u84 84) u106 106),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R Z2317 u47 47),(R (R Z6536 u34 34) u98 98),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3200,(R (R Z7756 u34 34) u98 98),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z446 65),Z4823,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1504,Z5550,Z1504,Z1504⟩,⟨Z2541,(R Z6928 u70 70),Z2541,Z2541⟩,Z3380⟩,⟨⟨(R u79 Z657 79),(R Z5061 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1852,Z5679,Z1852,Z1852⟩,⟨(R u63 Z2824 63),Z7164,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3718⟩,⟨⟨Z961,Z5171,Z961,Z961⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z5789 u106 106),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u63 Z3036 63),(R (R Z7592 u34 34) u98 98),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z4028⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4692,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1364,Z5455,Z1364,Z1364⟩,⟨(R u48 Z2349 48),(R (R Z6720 u70 70) u94 94),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3249 127),Z7841,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4842 u106 106),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5579,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2633 113),(R (R (R Z6992 u34 34) u70 70) u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3515⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z5103,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1905,Z5722,Z1905,Z1905⟩,⟨(R Z2881 u24 24),(R Z7349 u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3773⟩,⟨⟨Z1129,(R Z5225 u84 84),Z1129,Z1129⟩,⟨Z2137,(R Z5817 u106 106),Z2137,Z2137⟩,⟨Z3086,(R (R Z7647 u34 34) u98 98),Z3086,Z3086⟩,(R (R Z4227 u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4432,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1236,(R Z5256 u84 84),Z1236,Z1236⟩,⟨Z2223,(R (R Z6058 u70 70) u94 94),Z2223,Z2223⟩,⟨Z3114,(R (R (R Z7696 u34 34) u94 94) u98 98),Z3114,Z3114⟩⟩,⟨⟨(R u15 Z320 15),(R Z4769 u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1405,Z5511,Z1405,Z1405⟩,⟨Z2384,(R (R Z6808 u34 34) u98 98),Z2384,Z2384⟩,(R u63 Z3271 63)⟩,⟨⟨(R u76 Z599 76),Z4868,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1765,Z5616,Z1765,Z1765⟩,⟨Z2687,(R (R (R Z7072 u34 34) u85 85) u98 98),Z2687,Z2687⟩,Z3591⟩,⟨⟨(R u79 Z753 79),Z5135,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u40 Z1940 40),Z5752,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u113 Z2958 113),(R (R (R Z7424 u34 34) u85 85) u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3859⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4556,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1287 u81 81),(R Z5276 u84 84),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u48 Z2253 48),(R (R Z6410 u34 34) u98 98),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u127 Z3154 127),(R (R Z7737 u34 34) u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4804,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1453,Z5536,Z1453,Z1453⟩,⟨(R u49 Z2524 49),(R (R (R Z6846 u34 34) u98 98) u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3324⟩,⟨⟨(R u76 Z615 76),(R Z4887 u106 106),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1817,Z5657,Z1817,Z1817⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z7123 u94 94),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3661⟩,⟨⟨(R u79 Z792 79),Z5155,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2029,(R Z5771 u106 106),Z2029,Z2029⟩,⟨Z3009,(R Z7487 u85 85),Z3009,Z3009⟩,Z3980⟩⟩,⟨⟨⟨Z141,Z4640,Z141,Z141⟩,⟨Z1317,(R Z5305 u84 84),Z1317,Z1317⟩,⟨Z2328,(R (R Z6552 u34 34) u98 98),Z2328,Z2328⟩,⟨(R Z3224 u118 118),(R (R Z7760 u34 34) u98 98),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u65 Z452 65),Z4827,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1512,Z5557,Z1512,Z1512⟩,⟨(R u113 Z2569 113),(R (R Z6971 u70 70) u94 94),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3417⟩,⟨⟨Z669,(R (R Z5066 u84 84) u106 106),Z669,Z669⟩,⟨(R (R Z1865 u98 98) u104 104),Z5705,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R u127 Z2840 127),(R Z7304 u85 85),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3735⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R Z5177 u106 106),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u40 Z2053 40),(R Z5797 u106 106),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u127 Z3050 127),Z7626,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4135⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4728,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1371,Z5465,Z1371,Z1371⟩,⟨Z2353,(R Z6730 u70 70),Z2353,Z2353⟩,⟨(R u127 Z3253 127),Z7847,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u76 Z499 76),Z4849,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1618,Z5587,Z1618,Z1618⟩,⟨Z2645,(R (R (R Z6997 u34 34) u70 70) u98 98),Z2645,Z2645⟩,Z3524⟩,⟨⟨(R u15 Z727 15),(R Z5108 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1912,Z5726,Z1912,Z1912⟩,⟨Z2912,(R (R Z7353 u34 34) u98 98),Z2912,Z2912⟩,Z3799⟩,⟨⟨(R Z1154 u24 24),(R Z5233 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2143,Z5826,Z2143,Z2143⟩,⟨Z3093,(R (R Z7651 u34 34) u98 98),Z3093,Z3093⟩,(R Z4244 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4448,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1260,(R Z5260 u84 84),Z1260,Z1260⟩,⟨Z2236,Z6124,Z2236,Z2236⟩,⟨Z3119,(R Z7718 u94 94),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z335 79),(R Z4773 u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1421,Z5519,Z1421,Z1421⟩,⟨(R (R Z2397 u106 106) u112 112),Z6826,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u76 Z603 76),Z4873,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1789,Z5626,Z1789,Z1789⟩,⟨(R Z2696 u84 84),(R Z7096 u94 94),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3602⟩,⟨⟨Z758,Z5139,Z758,Z758⟩,⟨(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118),Z5756,(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118),(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118)⟩,⟨Z2978,(R (R Z7440 u85 85) u94 94),Z2978,Z2978⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4580,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1292,(R Z5283 u84 84),Z1292,Z1292⟩,⟨Z2276,(R (R Z6456 u34 34) u98 98),Z2276,Z2276⟩,⟨(R u127 Z3165 127),(R (R Z7742 u34 34) u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4814,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1471,Z5541,Z1471,Z1471⟩,⟨(R u113 Z2528 113),(R Z6881 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3357⟩,⟨⟨(R u15 Z621 15),Z4892,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u40 Z1825 40),Z5663,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2775 u22 22),(R (R Z7129 u34 34) u98 98),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3696⟩,⟨⟨(R u86 (R u82 Z907 82) 86),Z5159,(R u86 (R u82 Z907 82) 86),(R u86 (R u82 Z907 82) 86)⟩,⟨(R u40 Z2037 40),Z5777,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R Z3015 u106 106),Z7575,(R Z3015 u106 106),(R Z3015 u106 106)⟩,Z3995⟩⟩,⟨⟨⟨Z164,(R Z4661 u106 106),Z164,Z164⟩,⟨Z1324,Z5428,Z1324,Z1324⟩,⟨Z2339,(R (R (R Z6562 u34 34) u98 98) u118 118),Z2339,Z2339⟩,⟨(R (R Z3228 u94 94) u118 118),(R (R (R Z7764 u34 34) u98 98) u118 118),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨Z478,Z4832,Z478,Z478⟩,⟨(R Z1525 u22 22),Z5564,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2597 49),(R Z6979 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3456⟩,⟨⟨Z690,(R Z5071 u84 84),Z690,Z690⟩,⟨(R (R Z1870 u98 98) u104 104),Z5709,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨(R u127 Z2849 127),(R Z7332 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3759⟩,⟨⟨Z980,Z5190,Z980,Z980⟩,⟨Z2108,Z5804,Z2108,Z2108⟩,⟨(R u127 Z3061 127),(R Z7638 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4164 u106 106)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4754,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1388,Z5472,Z1388,Z1388⟩,⟨Z2358,Z6744,Z2358,Z2358⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4853,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1629,Z5597,Z1629,Z1629⟩,⟨Z2665,(R Z7027 u70 70),Z2665,Z2665⟩,Z3553⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z5115,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1919,Z5731,Z1919,Z1919⟩,⟨(R u49 Z2927 49),(R (R Z7358 u34 34) u98 98),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3814⟩,⟨⟨(R Z1181 u85 85),(R Z5237 u84 84),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2152,(R Z5841 u106 106),Z2152,Z2152⟩,⟨Z3097,(R Z7683 u118 118),Z3097,Z3097⟩,(R Z4344 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4484,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1267,(R Z5267 u84 84),Z1267,Z1267⟩,⟨Z2241,Z6168,Z2241,Z2241⟩,⟨Z3123,(R (R Z7725 u94 94) u118 118),Z3123,Z3123⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4777 u84 84) u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u76 Z1430 76),(R Z5525 u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6836 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u76 Z607 76),Z4877,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1799,(R Z5637 u106 106),Z1799,Z1799⟩,⟨Z2700,(R Z7107 u94 94),Z2700,Z2700⟩,Z3616⟩,⟨⟨(R u15 Z766 15),Z5145,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1977,(R Z5761 u106 106),Z1977,Z1977⟩,⟨Z2989,(R (R (R Z7447 u34 34) u85 85) u98 98),Z2989,Z2989⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4600,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1300,(R Z5290 u84 84),Z1300,Z1300⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z6518 u94 94),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3194,(R (R (R Z7746 u34 34) u98 98) u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z434 65),Z4818,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1496 u94 94),Z5545,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2534 113),(R (R (R Z6891 u34 34) u70 70) u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3373⟩,⟨⟨(R u79 Z646 79),Z4902,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u40 Z1835 40),Z5671,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R Z2779 u22 22),(R (R Z7134 u34 34) u98 98),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3706⟩,⟨⟨Z922,Z5164,Z922,Z922⟩,⟨(R u48 (R u40 Z2041 40) 48),Z5782,(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R u63 Z3019 63),(R Z7584 u94 94),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z4012⟩⟩,⟨⟨⟨Z174,(R Z4672 u106 106),Z174,Z174⟩,⟨(R Z1337 u94 94),Z5443,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2344,(R (R Z6568 u34 34) u98 98),Z2344,Z2344⟩,⟨(R u63 Z3238 63),(R (R (R Z7768 u34 34) u98 98) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z483 u12 12),Z4837,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5571 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2622 113),(R (R Z6987 u70 70) u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3505⟩,⟨⟨Z704,(R Z5095 u106 106),Z704,Z704⟩,⟨Z1896,Z5715,Z1896,Z1896⟩,⟨Z2859,(R Z7341 u118 118),Z2859,Z2859⟩,Z3764⟩,⟨⟨(R Z995 u24 24),(R (R Z5215 u84 84) u106 106),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2131 u106 106),Z5810,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3071,(R Z7642 u94 94),Z3071,Z3071⟩,Z4188⟩⟩,⟨⟨⟨Z269,Z4758,Z269,Z269⟩,⟨Z1393,Z5486,Z1393,Z1393⟩,⟨(R u48 Z2362 48),(R (R Z6769 u34 34) u98 98),(R u48 Z2362 48),(R u48 Z2362 48)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z550 79),Z4858,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u88 Z1650 88),(R Z5601 u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2669,(R Z7033 u70 70),Z2669,Z2669⟩,Z3561⟩,⟨⟨(R u79 Z745 79),(R Z5120 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1924,(R Z5736 u106 106),Z1924,Z1924⟩,⟨(R u113 Z2940 113),Z7365,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3828⟩,⟨⟨(R u88 Z1217 88),(R Z5244 u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2189,(R Z5850 u106 106),Z2189,Z2189⟩,⟨Z3105,(R Z7687 u118 118),Z3105,Z3105⟩,Z4388⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31076 ok31076)
