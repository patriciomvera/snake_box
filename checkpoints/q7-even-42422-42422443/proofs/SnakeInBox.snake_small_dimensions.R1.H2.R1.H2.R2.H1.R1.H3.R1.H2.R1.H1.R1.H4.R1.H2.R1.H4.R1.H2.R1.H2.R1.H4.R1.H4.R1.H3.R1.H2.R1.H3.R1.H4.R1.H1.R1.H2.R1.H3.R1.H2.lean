import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s15310 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 105014769303560) (lf 155655) (lf 155655)) (node (lf 64324987412517) (lf 972880883537641492) (lf 64324987412517) (lf 64324987412517)) (lf 1958123) (lf 3441021)) (node (node (lf 5301985295) (lf 122607492284454) (lf 5301985295) (lf 5301985295)) (node (lf 1135012671898730652) (lf 846774590507466790) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 9150697582724241866934) (lf 16644595832)) (node (node (lf 1253401) (lf 134155385634932) (lf 1253401) (lf 1253401)) (node (lf 13893165199) (lf 1098981670956892220) (lf 13893165199) (lf 13893165199)) (lf 17249050873) (lf 95661001654316)) (node (node (lf 10805813393) (lf 2550431756) (lf 10805813393) (lf 10805813393)) (lf 51133398294557) (lf 3547567) (lf 14630469684))) (node (node (node (lf 7158066364012550996100) (lf 105013292728332) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2039991) (lf 1098959680724336660) (lf 2039991) (lf 2039991)) (lf 16040911023) (lf 1116982327450206224)) (node (node (lf 1812111379) (lf 105014769516586) (lf 1812111379) (lf 1812111379)) (node (lf 1441222253865320480) (lf 846770192997908522) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 8389615675) (lf 1134986279256752144)) (node (node (lf 12550643867) (lf 134148203315208) (lf 12550643867) (lf 12550643867)) (node (lf 1089990970954113218) (lf 1098997070428012626) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 3326217) (lf 900822184887795756)) (node (node (lf 56628540203047) (lf 118758664650764) (lf 56628540203047) (lf 56628540203047)) (lf 876647) (lf 3539279) (lf 12885590080))) (node (node (node (lf 2617368583) (lf 14966128652) (lf 2617368583) (lf 2617368583)) (node (lf 138001260109995) (lf 118759201587236) (lf 138001260109995) (lf 138001260109995)) (lf 16577880275) (lf 136352529055788)) (node (node (lf 29138736029715) (lf 118760075132988) (lf 29138736029715) (lf 29138736029715)) (node (lf 47834058006599) (lf 972880885550907442) (lf 47834058006599) (lf 47834058006599)) (lf 68727329235005) (lf 138548666662936)) (node (node (lf 103914386186389) (lf 4966367240) (lf 103914386186389) (lf 103914386186389)) (lf 65426781003847) (lf 3440927) (lf 138546787287084)) (node (node (lf 33538124898317) (lf 14496071692) (lf 33538124898317) (lf 33538124898317)) (lf 1990891) (lf 3318163) (lf 13825114190))) (node (node (node (lf 5033517067) (lf 1098983322371915796) (lf 5033517067) (lf 5033517067)) (node (lf 35738221977645) (lf 6979878948) (lf 35738221977645) (lf 35738221977645)) (lf 1135043461982863588) (lf 13087801408)) (node (node (lf 1237015) (lf 1004418178912763974) (lf 1237015) (lf 1237015)) (node (lf 40136939708425) (lf 945859281344299068) (lf 40136939708425) (lf 40136939708425)) (lf 2105535) (lf 9150422815860589019164)) (node (node (lf 1826977) (lf 115454224400392) (lf 1826977) (lf 1826977)) (lf 119311374549144) (lf 3408175) (lf 102262098051124)) (node (node (lf 30240126951443) (lf 891794094777729044) (lf 30240126951443) (lf 30240126951443)) (lf 7047274567) (lf 3539313) (lf 12818571300)))) (node (node (node (node (lf 1106053) (lf 105015977410568) (lf 1106053) (lf 1106053)) (node (lf 64325524299797) (lf 118757188468756) (lf 64325524299797) (lf 64325524299797)) (lf 16846250155) (lf 3473791)) (node (node (lf 13892706439) (lf 122608834625574) (lf 13892706439) (lf 13892706439)) (node (lf 532543) (lf 118759872757798) (lf 532543) (lf 532543)) (lf 13872528070710259515496) (lf 702640710196887568)) (node (node (lf 10268893333) (lf 134155384815720) (lf 10268893333) (lf 10268893333)) (node (lf 1646737) (lf 118761349333060) (lf 1646737) (lf 1646737)) (lf 3187075) (lf 100059182432300)) (node (node (lf 1335331) (lf 4966350860) (lf 1335331) (lf 1335331)) (lf 1567303803656110108) (lf 3293509) (lf 12214501430))) (node (node (node (lf 4630585349) (lf 14965587980) (lf 4630585349) (lf 4630585349)) (node (lf 16711688345) (lf 6174326820) (lf 16711688345) (lf 16711688345)) (lf 202318730371182) (lf 13087473688)) (node (node (lf 5570256915) (lf 122606955757610) (lf 5570256915) (lf 5570256915)) (node (lf 565315) (lf 972880885014036522) (lf 565315) (lf 565315)) (lf 8255135803) (lf 85772107743256)) (node (node (lf 12550627467) (lf 945837291111350280) (lf 12550627467) (lf 12550627467)) (node (lf 8929206034056095482002) (lf 134154915053660) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3490065) (lf 1116994970222805036)) (node (node (lf 32438747488267) (lf 118759201587212) (lf 32438747488267) (lf 32438747488267)) (lf 942187) (lf 3277139) (lf 12885819456))) (node (node (node (lf 13355901063) (lf 122605478920212) (lf 13355901063) (lf 13355901063)) (node (lf 9224227824150620029082) (lf 103358656905252) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16309182643) (lf 13086916660)) (node (node (lf 46732801187861) (lf 122608834625604) (lf 46732801187861) (lf 46732801187861)) (node (lf 118211393167559) (lf 891810587452407858) (lf 118211393167559) (lf 118211393167559)) (lf 17249050869) (lf 85767544471580)) (node (node (lf 103364630364308) (lf 891806189405683720) (lf 103364630364308) (lf 103364630364308)) (lf 12618104422856248573974) (lf 3195173) (lf 16643981356)) (node (node (lf 61026049810471) (lf 108858631045132) (lf 61026049810471) (lf 61026049810471)) (lf 1990819) (lf 3309923) (lf 14362001492))) (node (node (node (lf 80999653353768227677749252) (lf 105014769303588) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 68723839311917) (lf 14496120868) (lf 68723839311917) (lf 68723839311917)) (lf 138555110105316) (lf 117658683621460)) (node (node (lf 3691175955) (lf 14966030410) (lf 3691175955) (lf 3691175955)) (node (lf 14497161414) (lf 1098981670956597308) (lf 14497161414) (lf 14497161414)) (lf 2056383) (lf 864776897878818844)) (node (node (lf 1826971) (lf 118760543928328) (lf 1826971) (lf 1826971)) (lf 51133398278219) (lf 3522871) (lf 105560632983604)) (node (node (lf 92487031301390908245950482) (lf 81370840072212) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 16577781959) (lf 3309941) (lf 122609640030271)))) (node (node (node (node (lf 1597573) (lf 14965882888) (lf 1597573) (lf 1597573)) (node (lf 11437512784544503578646) (lf 9002902902068126203924) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1957999) (lf 89619861700624)) (node (node (lf 9346855575561) (lf 14497079334) (lf 9346855575561) (lf 9346855575561)) (node (lf 1581247) (lf 6174572582) (lf 1581247) (lf 1581247)) (lf 1693423836756607080) (lf 79168327221264)) (node (node (lf 14563877013) (lf 103358119641096) (lf 14563877013) (lf 14563877013)) (node (lf 50033483997203) (lf 14496268356) (lf 50033483997203) (lf 50033483997203)) (lf 3285391) (lf 113254932578348)) (node (node (lf 417827) (lf 6979616780) (lf 417827) (lf 417827)) (lf 778331) (lf 3162443) (lf 105565599039546))) (node (node (node (lf 4630683653) (lf 12818350092) (lf 4630683653) (lf 4630683653)) (node (lf 33539064487979) (lf 93463454760996) (lf 33539064487979) (lf 33539064487979)) (lf 7852679251) (lf 100066497314860)) (node (node (lf 12013707411) (lf 122607492481074) (lf 12013707411) (lf 12013707411)) (node (lf 1630403) (lf 891806189405896746) (lf 1630403) (lf 1630403)) (lf 16980598971) (lf 10200907800)) (node (node (lf 33537051025421) (lf 103358119837704) (lf 33537051025421) (lf 33537051025421)) (lf 64327135158341) (lf 3326229) (lf 1116998268757737516)) (node (node (lf 102816082649227) (lf 103359059558412) (lf 102816082649227) (lf 102816082649227)) (lf 1925349) (lf 3490135) (lf 13422461000))) (node (node (node (lf 9740205138888510980100) (lf 122605479215124) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 35738222026805) (lf 103360267517988) (lf 35738222026805) (lf 35738222026805)) (lf 66528305913909) (lf 138551552344116)) (node (node (lf 83418980840616371656237060) (lf 122609640030276) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 118211393151111) (lf 9002902918560800620594) (lf 118211393151111) (lf 118211393151111)) (lf 1056887) (lf 864776894657495068)) (node (node (lf 270351) (lf 97862709297160) (lf 270351) (lf 270351)) (lf 118211661586583) (lf 3326245) (lf 11677368366)) (node (node (lf 16040452239) (lf 14496268300) (lf 16040452239) (lf 16040452239)) (lf 7047258149) (lf 3309929) (lf 16643981396))) (node (node (node (lf 1171471) (lf 14965882916) (lf 1171471) (lf 1171471)) (node (lf 68723570810909) (lf 1098993765584617508) (lf 68723570810909) (lf 68723570810909)) (lf 16712130803) (lf 1597524)) (node (node (lf 10268893319) (lf 122610043732050) (lf 10268893319) (lf 10268893319)) (node (lf 12175328513094792527882) (lf 945859282015502396) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 1958079) (lf 109961632350236)) (node (node (lf 1318945) (lf 1098993765584617480) (lf 1318945) (lf 1318945)) (lf 51133398212635) (lf 3277117) (lf 1135017065582231604)) (node (node (lf 1089973376620322978) (lf 1098959680723795988) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 13282160193960349040712) (lf 3424633) (lf 12817891336)))) (node (node (node (node (lf 1204363) (lf 14966030344) (lf 1204363) (lf 1204363)) (node (lf 1107989974220161174) (lf 118757188665364) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 7449731119) (lf 981874338628845584)) (node (node (lf 1187983) (lf 14966128678) (lf 1187983) (lf 1187983)) (node (lf 1581121) (lf 108857825738790) (lf 1581121) (lf 1581121)) (lf 16712114393) (lf 9664102416)) (node (node (lf 6107144219) (lf 115454223941640) (lf 6107144219) (lf 6107144219)) (node (lf 102158438020456222141603906) (lf 134148203970628) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 3178761) (lf 138546787024940)) (node (node (lf 10773348923200854310916) (lf 846770192460890124) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1827031) (lf 3342667) (lf 138550948364346))) (node (node (node (lf 1006706695) (lf 14967046156) (lf 1006706695) (lf 1006706695)) (node (lf 103916399648923) (lf 1098971775351734308) (lf 103916399648923) (lf 103916399648923)) (lf 16577896691) (lf 1335340)) (node (node (lf 12013756563) (lf 1099000916571226162) (lf 12013756563) (lf 12013756563)) (node (lf 11953940559313576148996) (lf 118758665060394) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 9298289549712696230074) (lf 105563317338136)) (node (node (lf 51129237020685) (lf 14495809544) (lf 51129237020685) (lf 51129237020685)) (lf 51132995510293) (lf 3490073) (lf 1135017065582231596)) (node (node (lf 1053944578863022218) (lf 103361072824332) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 1925351) (lf 3539291) (lf 13422690376))) (node (node (node (lf 2885787659) (lf 122610043224084) (lf 2885787659) (lf 2885787659)) (node (lf 33539064504349) (lf 4966613028) (lf 33539064504349) (lf 33539064504349)) (lf 112434676543674628493180980) (lf 100066497790006)) (node (node (lf 85772108734610) (lf 14966128708) (lf 85772108734610) (lf 85772108734610)) (node (lf 8486466154191170060422) (lf 1098976173398655026) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2105595) (lf 7084387479601361141788)) (node (node (lf 1319067) (lf 945859281344233480) (lf 1319067) (lf 1319067)) (lf 9076798001593970114710) (lf 3162411) (lf 12214255668)) (node (node (lf 1581201) (lf 134148203970572) (lf 1581201) (lf 1581201)) (lf 2007269) (lf 3441009) (lf 16912449648))) (node (node (node (lf 3154239499) (lf 12818645028) (lf 3154239499) (lf 3154239499)) (node (lf 139101174472891) (lf 6980075556) (lf 139101174472891) (lf 139101174472891)) (lf 16577880247) (lf 14631067738)) (node (node (lf 12282159239) (lf 1099000918718709842) (lf 12282159239) (lf 12282159239)) (node (lf 43435743043599) (lf 118759873118268) (lf 43435743043599) (lf 43435743043599)) (lf 8658067521) (lf 10469670940)) (node (node (lf 2214797329) (lf 134148203970568) (lf 2214797329) (lf 2214797329)) (lf 122060489244826) (lf 3440961) (lf 688180)) (node (node (lf 33538661834789) (lf 972875385979420692) (lf 33538661834789) (lf 33538661834789)) (lf 8255266891) (lf 3187075) (lf 12818087944))))) (node (node (node (node (node (lf 155659) (lf 122606955347976) (lf 155659) (lf 155659)) (node (lf 64324987412501) (lf 846758099980615700) (lf 64324987412501) (lf 64324987412501)) (lf 2056427) (lf 3359103)) (node (node (lf 9731956871) (lf 122608163455014) (lf 9731956871) (lf 9731956871)) (node (lf 138551150198940) (lf 97861098684454) (lf 138551150198940) (lf 138551150198940)) (lf 2039929) (lf 16913031292)) (node (node (lf 13745439023113) (lf 14966128732) (lf 13745439023113) (lf 13745439023113)) (node (lf 1071978770998018190) (lf 118760543928388) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 17249050817) (lf 819750793317302316)) (node (node (lf 12953329821) (lf 93461307228172) (lf 12953329821) (lf 12953329821)) (lf 68725718605853) (lf 3178821) (lf 917556))) (node (node (node (lf 1089541) (lf 122605478772748) (lf 1089541) (lf 1089541)) (node (lf 16711606425) (lf 93461307244580) (lf 16711606425) (lf 16711606425)) (lf 16040714415) (lf 89620398571544)) (node (node (lf 3422724115) (lf 122606955561002) (lf 3422724115) (lf 3422724115)) (node (lf 1581245) (lf 7305757423382114566186) (lf 1581245) (lf 1581245)) (lf 8255332411) (lf 119856431841296)) (node (node (lf 14698127515) (lf 81366276538376) (lf 14698127515) (lf 14698127515)) (node (lf 981902380672499858) (lf 115455700992082) (lf 981902380672499858) (lf 981902380672499858)) (lf 3244301) (lf 102260219002924)) (node (node (lf 10847144907794593103878) (lf 93464662720524) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 942183) (lf 3162451) (lf 1135012667535818816))) (node (node (node (lf 4764917767) (lf 134153237331980) (lf 4764917767) (lf 4764917767)) (node (lf 138001260044443) (lf 97862709297188) (lf 138001260044443) (lf 138001260044443)) (lf 16577880243) (lf 11678277678)) (node (node (lf 29139004497941) (lf 122608163717180) (lf 29139004497941) (lf 29139004497941)) (node (lf 47834057990151) (lf 846774592655032370) (lf 47834057990151) (lf 47834057990151)) (lf 114852675792889672658288700) (lf 85765396987932)) (node (node (lf 103914654638229) (lf 115454224154632) (lf 103914654638229) (lf 103914654638229)) (lf 47834326425623) (lf 3490079) (lf 14362001452)) (node (node (lf 33538124849165) (lf 6174572556) (lf 33538124849165) (lf 33538124849165)) (lf 1925315) (lf 3514795) (lf 1135020364117213262))) (node (node (node (lf 11476787339) (lf 1099000914557960212) (lf 11476787339) (lf 11476787339)) (node (lf 35738221977629) (lf 134148203773988) (lf 35738221977629) (lf 35738221977629)) (lf 138555110105330) (lf 13423370312)) (node (node (lf 1677910035) (lf 108864469794886) (lf 1677910035) (lf 1677910035)) (node (lf 57729259986953) (lf 118759872823356) (lf 57729259986953) (lf 57729259986953)) (lf 2056439) (lf 7379562406379015110684)) (node (node (lf 1269911) (lf 14496071688) (lf 1269911) (lf 1269911)) (lf 136354006220952) (lf 3162419) (lf 900825483422728244)) (node (node (lf 32439150206995) (lf 945837291111481364) (lf 32439150206995) (lf 32439150206995)) (lf 7047274535) (lf 3178869) (lf 14965792806)))) (node (node (node (node (lf 1138821) (lf 122608163454984) (lf 1138821) (lf 1138821)) (node (lf 64324987297813) (lf 81370035027988) (lf 64324987297813) (lf 64324987297813)) (lf 2072811) (lf 3506559)) (node (node (lf 13892968591) (lf 14965882918) (lf 13892968591) (lf 13892968591)) (node (lf 516155) (lf 1098981670956531750) (lf 516155) (lf 516155)) (lf 1693423836756623476) (lf 7084252365015470014480)) (node (node (lf 119307280507029) (lf 2416017416) (lf 119307280507029) (lf 119307280507029)) (node (lf 13826064528) (lf 115454895603780) (lf 13826064528) (lf 13826064528)) (lf 3195139) (lf 102258474123308)) (node (node (lf 303139) (lf 115454224138252) (lf 303139) (lf 303139)) (lf 12839492372788973043740) (lf 3342661) (lf 117659958689846))) (node (node (node (lf 2483134469) (lf 105014769303564) (lf 2483134469) (lf 2483134469)) (node (lf 2039961) (lf 801734195516096548) (lf 2039961) (lf 2039961)) (lf 1657395039200723048) (lf 10940022812)) (node (node (lf 5570453523) (lf 105014769811498) (lf 5570453523) (lf 5570453523)) (node (lf 581699) (lf 846770194608521258) (lf 581699) (lf 581699)) (lf 16980599027) (lf 83566373732376)) (node (node (lf 14698111115) (lf 1098959680723648520) (lf 14698111115) (lf 14698111115)) (node (lf 51132995625029) (lf 134154915053672) (lf 51132995625029) (lf 51132995625029)) (lf 3522833) (lf 900825483422728236)) (node (node (lf 90067113590792198824411146) (lf 97862709297164) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 876579) (lf 3359063) (lf 138551351017536))) (node (node (node (lf 108861718642823) (lf 1004400583371014164) (lf 108861718642823) (lf 108861718642823)) (node (lf 9224227824150619963546) (lf 103359059558436) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 2007157) (lf 119857706909748)) (node (node (lf 83418980732527781374738436) (lf 12818399300) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 127007486189767) (lf 118759201734706) (lf 127007486189767) (lf 127007486189767)) (lf 17249050813) (lf 10469343260)) (node (node (lf 103364831715476) (lf 118758664650760) (lf 103364831715476) (lf 103364831715476)) (lf 119311441748167) (lf 3227941) (lf 16912449580)) (node (node (lf 11142328850567594852366) (lf 134148203823116) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 8929278100447367282850) (lf 3342691) (lf 14630469716))) (node (node (node (lf 9887580933094851559428) (lf 105015977410596) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 68723839311901) (lf 118761349333028) (lf 68723839311901) (lf 68723839311901)) (lf 8121147479) (lf 117660831105108)) (node (node (lf 5838659603) (lf 14966128714) (lf 5838659603) (lf 5838659603)) (node (lf 58829979639883) (lf 891816087292264508) (lf 58829979639883) (lf 58829979639883)) (lf 2023663) (lf 9150449837458353291292)) (node (node (lf 1564823) (lf 6979928072) (lf 1564823) (lf 1564823)) (lf 67626206978131) (lf 3359035) (lf 109956800512052)) (node (node (lf 92487031319405306755432466) (lf 1098959680723779604) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 135255904018630) (lf 3342709) (lf 14967046207)))) (node (node (node (node (lf 1138823) (lf 122609640030216) (lf 1138823) (lf 1138823)) (node (lf 11437512784544503480342) (lf 972892978165727252) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 7584211023) (lf 89619861766160)) (node (node (lf 18143082815497) (lf 14967046182) (lf 18143082815497) (lf 18143082815497)) (node (lf 1564859) (lf 134148203773990) (lf 1564859) (lf 1564859)) (lf 16712130805) (lf 9664036880)) (node (node (lf 14563942553) (lf 4563501064) (lf 14563942553) (lf 14563942553)) (node (lf 63228026216531) (lf 14496366660) (lf 63228026216531) (lf 63228026216531)) (lf 3293443) (lf 5637570604)) (node (node (lf 1400995) (lf 134148203511820) (lf 1400995) (lf 1400995)) (lf 778327) (lf 3244363) (lf 864793390553235514))) (node (node (node (lf 4630814725) (lf 14965833740) (lf 4630814725) (lf 4630814725)) (node (lf 94905178124558541550665754) (lf 945849385739436068) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7852679219) (lf 100060054863916)) (node (node (lf 14161191059) (lf 118760075051058) (lf 14161191059) (lf 14161191059)) (node (lf 1728707) (lf 118758664863786) (lf 1728707) (lf 1728707)) (lf 16846315739) (lf 900803493190074392)) (node (node (lf 51129237069837) (lf 4563697672) (lf 51129237069837) (lf 51129237069837)) (lf 46734814781461) (lf 3375385) (lf 1135012667535654956)) (node (node (lf 837765199679471754) (lf 945859281344233484) (lf 837765199679471754) (lf 837765199679471754)) (lf 1990885) (lf 3539287) (lf 1117002666804412488))) (node (node (node (lf 9740205143286557491204) (lf 945860935041040404) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 35738222026797) (lf 103361072824356) (lf 35738222026797) (lf 35738222026797)) (lf 68727329169461) (lf 107214598209590)) (node (node (lf 86321931657363) (lf 14967046212) (lf 86321931657363) (lf 86321931657363)) (node (lf 8486466157489772093634) (lf 9002956961756329164850) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1056879) (lf 900805692213329948)) (node (node (lf 221207) (lf 1098976173398310920) (lf 221207) (lf 221207)) (lf 8191327264458147414166) (lf 3162407) (lf 11677630510)) (node (node (lf 1071961176664260750) (lf 14496366604) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 7852564549) (lf 3506539) (lf 16912449620))) (node (node (node (lf 1140973579) (lf 122609640030244) (lf 1140973579) (lf 1140973579)) (node (lf 68723570745373) (lf 14496268324) (lf 68723570745373) (lf 68723570745373)) (lf 16712130791) (lf 136352529055828)) (node (node (lf 14429659287) (lf 122609640112210) (lf 14429659287) (lf 14429659287)) (node (lf 12175328519691862294538) (lf 945859282820808764) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 9445859000902036996286) (lf 9298059818845317169180)) (node (node (lf 2214830105) (lf 14496268296) (lf 2214830105) (lf 2214830105)) (lf 104576584825608357357961242) (lf 3350935) (lf 113255335444532)) (node (node (lf 1089971177395601554) (lf 6936777493816350752788) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 13282196222757368004680) (lf 3449251) (lf 14965374984)))) (node (node (node (node (lf 1597579) (lf 12818645000) (lf 1597579) (lf 1597579)) (node (lf 1581239) (lf 1098997066267262996) (lf 1581239) (lf 1581239)) (lf 16040943823) (lf 10939924496)) (node (node (lf 1319057) (lf 134153237332006) (lf 1319057) (lf 1319057)) (node (lf 1441187619047702560) (lf 1098993765584617510) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 17249018073) (lf 1134986279256490000)) (node (node (lf 6107389979) (lf 14495612936) (lf 6107389979) (lf 6107389979)) (node (lf 102158438002440724053245970) (lf 134148204068932) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 3211529) (lf 837769590141796396)) (node (node (lf 10773348927598900822020) (lf 93463052107788) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 1827023) (lf 3359055) (lf 900825484228100160))) (node (node (node (lf 1543577607) (lf 12818546700) (lf 1543577607) (lf 1543577607)) (node (lf 103916399583387) (lf 846774590507466788) (lf 103916399583387) (lf 103916399583387)) (lf 16846332147) (lf 1597484)) (node (node (lf 14161240211) (lf 122608163520572) (lf 14161240211) (lf 14161240211)) (node (lf 97926681115941660810297348) (lf 118758665158698) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 2072701) (lf 109961363914776)) (node (node (lf 51131384569877) (lf 6174310408) (lf 51131384569877) (lf 51131384569877)) (lf 64327672045589) (lf 3522841) (lf 13825065004)) (node (node (lf 8633913991695749628042) (lf 1098981670956531724) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 1990887) (lf 3178845) (lf 138551887888456))) (node (node (node (lf 5033271307) (lf 122605479362580) (lf 5033271307) (lf 5033271307)) (node (lf 68723570860085) (lf 115454224400420) (lf 68723570860085) (lf 68723570860085)) (lf 139104933028083) (lf 12483584058)) (node (node (lf 83572884127876) (lf 134153237332036) (lf 83572884127876) (lf 83572884127876)) (node (lf 8486466157489704943750) (lf 1098976173398753330) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2105591) (lf 7379535384781250838556)) (node (node (lf 1319063) (lf 118759872757768) (lf 1319063) (lf 1319063)) (lf 136903762043081) (lf 3195179) (lf 864793387331960884)) (node (node (lf 12886327440) (lf 801722100888141844) (lf 12886327440) (lf 12886327440)) (lf 1892455) (lf 3457393) (lf 12818571272))) (node (node (node (lf 5301723147) (lf 14966128676) (lf 5301723147) (lf 5301723147)) (node (lf 139100906021021) (lf 134148203970596) (lf 139100906021021) (lf 139100906021021)) (lf 16577781975) (lf 14631329882)) (node (node (lf 14429642887) (lf 14497079388) (lf 14429642887) (lf 14429642887)) (node (lf 12322920488879339945998) (lf 1098997068951617596) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 8658034801) (lf 85769423847452)) (node (node (lf 4362346521) (lf 846758097832804364) (lf 4362346521) (lf 4362346521)) (lf 1126021967331868826) (lf 3473729) (lf 7516880948)) (node (node (lf 33538661834773) (lf 801722104512135188) (lf 33538661834773) (lf 33538661834773)) (lf 8255266859) (lf 3219847) (lf 14965571592))))) (node (node (node (node (node (lf 286739) (lf 105015306240008) (lf 286739) (lf 286739)) (node (lf 33538661720085) (lf 9002857866071852417044) (lf 33538661720085) (lf 33538661720085)) (lf 1925291) (lf 3383707)) (node (node (lf 11745222795) (lf 12818350118) (lf 11745222795) (lf 11745222795)) (node (lf 138551351550108) (lf 1098976173398310950) (lf 138551351550108) (lf 138551351550108)) (lf 66528440393833) (lf 1135043458626453624)) (node (node (lf 18143619751945) (lf 134155384815708) (lf 18143619751945) (lf 18143619751945)) (node (lf 1695945) (lf 1098987168514752580) (lf 1695945) (lf 1695945)) (lf 141304157634752) (lf 837765192095219756)) (node (node (lf 10805780625) (lf 103358119837708) (lf 10805780625) (lf 10805780625)) (lf 68725718556701) (lf 3195205) (lf 16643981364))) (node (node (node (lf 872488965) (lf 12818087948) (lf 872488965) (lf 872488965)) (node (lf 1581209) (lf 103358119854116) (lf 1581209) (lf 1581209)) (lf 1076488969238724782) (lf 107212584615960)) (node (node (lf 5570207763) (lf 1004418177033715754) (lf 5570207763) (lf 5570207763)) (node (lf 1581217) (lf 846770193400561706) (lf 1581217) (lf 1581217)) (lf 8255266907) (lf 138548129792016)) (node (node (lf 12550627475) (lf 801722100888010760) (lf 12550627475) (lf 12550627475)) (node (lf 1089988771729391762) (lf 1098993765584699474) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 3293453) (lf 12482723884)) (node (node (lf 10847144912192639614982) (lf 1098971775351734284) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 843843) (lf 3195219) (lf 117660629778496))) (node (node (node (lf 4765048839) (lf 122605478903828) (lf 4765048839) (lf 4765048839)) (node (lf 7010609527555859234970) (lf 97863514603556) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 16846315731) (lf 13087653934)) (node (node (lf 46731190542357) (lf 105015977771068) (lf 46731190542357) (lf 46731190542357)) (node (lf 98531217785703672605851654) (lf 846774593460338738) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16980599029) (lf 864776894657429532)) (node (node (lf 87971467575444) (lf 846770192460890120) (lf 87971467575444) (lf 87971467575444)) (lf 12618104422856248672326) (lf 3522847) (lf 14630469676)) (node (node (lf 1433647) (lf 6979878924) (lf 1433647) (lf 1433647)) (lf 1925283) (lf 3162467) (lf 117661569302606))) (node (node (node (lf 11476885643) (lf 12818104356) (lf 11476885643) (lf 11476885643)) (node (lf 68723839311925) (lf 108858631045156) (lf 68723839311925) (lf 68723839311925)) (lf 136355885498596) (lf 13825761358)) (node (node (lf 3691192343) (lf 122609640030282) (lf 3691192343) (lf 3691192343)) (node (lf 57729259970569) (lf 103360267583548) (lf 57729259970569) (lf 57729259970569)) (lf 2056431) (lf 864776895999770652)) (node (node (lf 1269903) (lf 6174572552) (lf 1269903) (lf 1269903)) (lf 1117012018962432152) (lf 3227955) (lf 105558753935412)) (node (node (lf 32439284424723) (lf 118757188206612) (lf 32439284424723) (lf 32439284424723)) (lf 6912794663) (lf 3195253) (lf 14965833791)))) (node (node (node (node (lf 1204357) (lf 12818350088) (lf 1204357) (lf 1204357)) (node (lf 1499191) (lf 81370840334356) (lf 1499191) (lf 1499191)) (lf 2072805) (lf 3539327)) (node (node (lf 7600842263877932630150) (lf 115461539381286) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 516151) (lf 115454224400422) (lf 516151) (lf 516151)) (lf 1693419988264583272) (lf 702640712344371216)) (node (node (lf 14563877015) (lf 93461307031560) (lf 14563877015) (lf 14563877015)) (node (lf 1728595) (lf 115455700910148) (lf 1728595) (lf 1728595)) (lf 3219847) (lf 105557411659820)) (node (node (lf 319523) (lf 14495809548) (lf 319523) (lf 319523)) (lf 1567320846287667228) (lf 3162439) (lf 7379562422871689527354))) (node (node (node (lf 4630618117) (lf 105015306240012) (lf 4630618117) (lf 4630618117)) (node (lf 136352328237208) (lf 846770192460890148) (lf 136352328237208) (lf 136352328237208)) (lf 202318730371176) (lf 13087506460)) (node (node (lf 10134659219) (lf 105015306387506) (lf 10134659219) (lf 10134659219)) (node (lf 614467) (lf 846770195413827626) (lf 614467) (lf 614467)) (lf 16980599019) (lf 864774695634173976)) (node (node (lf 14698373275) (lf 93461307228168) (lf 14698373275) (lf 14698373275)) (node (lf 64327672045651) (lf 134148204068956) (lf 64327672045651) (lf 64327672045651)) (lf 3277077) (lf 105558753935404)) (node (node (lf 90068884478223274941366282) (lf 1098976173398310924) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 106994141370981130044981282) (lf 3408215) (lf 8043708267617806041160))) (node (node (node (lf 40133852274697) (lf 105013293121556) (lf 40133852274697) (lf 40133852274697)) (node (lf 9224227823600260169882) (lf 945859281344233508) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 68727597867093) (lf 1597492)) (node (node (lf 83418980840614172431630340) (lf 14965882948) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 127008023060679) (lf 97862709444658) (lf 127008023060679) (lf 127008023060679)) (lf 16980549821) (lf 1116978477548273692)) (node (node (lf 270363) (lf 93465468026888) (lf 270363) (lf 270363)) (lf 135804250415303) (lf 3260709) (lf 900815587817979950)) (node (node (lf 11745452175) (lf 115454895603724) (lf 11745452175) (lf 11745452175)) (lf 7852597349) (lf 3178857) (lf 1117012562409111636))) (node (node (node (lf 9887652990688889487364) (lf 12818350116) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 33538661785629) (lf 115454895603748) (lf 33538661785629) (lf 33538661785629)) (lf 8121147447) (lf 688163)) (node (node (lf 5838921751) (lf 134155384815690) (lf 5838921751) (lf 5838921751)) (node (lf 58829174300683) (lf 9002902924058358759484) (lf 58829174300683) (lf 58829174300683)) (lf 2023647) (lf 9298023790048298139676)) (node (node (lf 1564815) (lf 134148203823112) (lf 1564815) (lf 1564815)) (lf 51133398278171) (lf 3391803) (lf 13422362676)) (node (node (lf 133603213631667) (lf 81368424169492) (lf 133603213631667) (lf 133603213631667)) (lf 66527500755017) (lf 3252619) (lf 14966128703)))) (node (node (node (node (lf 1204359) (lf 14967046152) (lf 1204359) (lf 1204359)) (node (lf 12282388631) (lf 945837291782946836) (lf 12282388631) (lf 12282388631)) (lf 7584210991) (lf 819744752043212816)) (node (node (lf 1224996691971784716) (lf 14966030374) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1564855) (lf 945864778902454310) (lf 1564855) (lf 1564855)) (lf 16712130777) (lf 819734300642934800)) (node (node (lf 972865490711134356) (lf 108856348868616) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 50033618214931) (lf 134154915053636) (lf 50033618214931) (lf 50033618214931)) (lf 3318163) (lf 426028)) (node (node (lf 1466531) (lf 93461307244556) (lf 1466531) (lf 1466531)) (lf 778319) (lf 3260747) (lf 9150449853951027707962))) (node (node (node (lf 1212549) (lf 14965882892) (lf 1212549) (lf 1212549)) (node (lf 94905178124558541550600218) (lf 118758664650788) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 8255332403) (lf 102259078152236)) (node (node (lf 12013723795) (lf 122607492628530) (lf 12013723795) (lf 12013723795)) (node (lf 11953940565910847266882) (lf 93465468239914) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 16846250203) (lf 83568521281560)) (node (node (lf 51129505521677) (lf 108856349065224) (lf 51129505521677) (lf 51129505521677)) (lf 64327135158293) (lf 3424537) (lf 109956800512044)) (node (node (lf 1053944579064422562) (lf 118759872757772) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1876163) (lf 3391835) (lf 1135017065582329928))) (node (node (node (lf 9740205143287027277828) (lf 1004418175557320724) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 35738222026781) (lf 1098981670956531748) (lf 35738222026781) (lf 35738222026781)) (lf 112434676557187077582389332) (lf 981884785264377910)) (node (node (lf 86321931657349) (lf 14966030404) (lf 86321931657349) (lf 86321931657349)) (node (lf 7896134315035445444742) (lf 1098997068280528946) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 974959) (lf 10469408796)) (node (node (lf 221199) (lf 103358656905224) (lf 221199) (lf 221199)) (lf 9076798002144061571222) (lf 3211559) (lf 100061195714612)) (node (node (lf 1581231) (lf 134154915053580) (lf 1581231) (lf 1581231)) (lf 7852564517) (lf 3285391) (lf 138546787516500))) (node (node (node (lf 3154255887) (lf 14497079332) (lf 3154255887) (lf 3154255887)) (node (lf 95509714830349899919687724) (lf 14496366628) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 16712130775) (lf 138551552344148)) (node (node (lf 12282159251) (lf 122609640210514) (lf 12282159251) (lf 12282159251)) (node (lf 1695823) (lf 9002956967253887303740) (lf 1695823) (lf 1695823)) (lf 8658067577) (lf 927827290783072284)) (node (node (lf 2214830097) (lf 14496366600) (lf 2214830097) (lf 2214830097)) (lf 138003407855771) (lf 3375425) (lf 117653516222516)) (node (node (lf 1089973376418857106) (lf 801722102096216084) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 1925227) (lf 3506553) (lf 105013292728328)))) (node (node (node (node (lf 1335443) (lf 134153237331976) (lf 1335443) (lf 1335443)) (node (lf 12953510041) (lf 81370840530964) (lf 12953510041) (lf 12953510041)) (lf 16040943791) (lf 13087408144)) (node (node (lf 1204243) (lf 134155384815654) (lf 1204243) (lf 1204243)) (node (lf 1441222253865320508) (lf 134154915053606) (lf 1441222253865320508) (lf 1441222253865320508)) (lf 1153058410315284696) (lf 900799095949033488)) (node (node (lf 10537361555) (lf 6174113800) (lf 10537361555) (lf 10537361555)) (node (lf 102158438020455122562727954) (lf 118760544206918) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 3227913) (lf 100061195714604)) (node (node (lf 88255274414894044026257412) (lf 891806189405683724) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 843877) (lf 3440975) (lf 109964048269376))) (node (node (node (lf 2617319431) (lf 14966030348) (lf 2617319431) (lf 2617319431)) (node (lf 138001394393259) (lf 97861098684452) (lf 138001394393259) (lf 138001394393259)) (lf 16443662547) (lf 10939662380)) (node (node (lf 14161436819) (lf 122608163569724) (lf 14161436819) (lf 14161436819)) (node (lf 11953940565910645915652) (lf 846774591044419634) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 68727732084829) (lf 10201235480)) (node (node (lf 51131384569869) (lf 6979616776) (lf 51131384569869) (lf 51131384569869)) (lf 64327135043605) (lf 3490077) (lf 688172)) (node (node (lf 33538124898341) (lf 108856349327372) (lf 33538124898341) (lf 33538124898341)) (lf 1892547) (lf 3244381) (lf 9298276015816687157320))) (node (node (node (lf 2885804043) (lf 105013293416468) (lf 2885804043) (lf 2885804043)) (node (lf 33539064438813) (lf 14496071716) (lf 33539064438813) (lf 33539064438813)) (lf 139104933028069) (lf 13087752250)) (node (node (lf 85771907383428) (lf 134155384815684) (lf 85771907383428) (lf 85771907383428)) (node (lf 1646665) (lf 891816085010546748) (lf 1646665) (lf 1646665)) (lf 2105583) (lf 102265050841116)) (node (node (lf 1319055) (lf 103360267517960) (lf 1319055) (lf 1319055)) (lf 119311441666201) (lf 3244331) (lf 102260219002932)) (node (node (lf 1466419) (lf 846758097832935444) (lf 1466419) (lf 1466419)) (lf 7449944167) (lf 3482023) (lf 122605479125012))) (node (node (node (lf 3154239495) (lf 134155384815652) (lf 3154239495) (lf 3154239495)) (node (lf 105565801365660) (lf 134148204068900) (lf 105565801365660) (lf 105565801365660)) (lf 16577781943) (lf 1335408)) (node (node (lf 14429905047) (lf 14967046248) (lf 14429905047) (lf 14429905047)) (node (lf 12322920488879339913230) (lf 103361073086524) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 8658034753) (lf 138548935098396)) (node (node (lf 4362346513) (lf 118757188075532) (lf 4362346513) (lf 4362346513)) (lf 137453853434010) (lf 3506497) (lf 138546787287092)) (node (node (lf 64325524299827) (lf 9002812830075578630164) (lf 64325524299827) (lf 64325524299827)) (lf 7181262891) (lf 3375485) (lf 12818104328))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 122607492284424) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 64325524299813) (lf 945837291111743508) (lf 64325524299813) (lf 64325524299813)) (lf 16040943787) (lf 3441023)) (node (node (lf 11745222791) (lf 14965833766) (lf 11745222791) (lf 11745222791)) (node (lf 1564735) (lf 103358656905254) (lf 1564735) (lf 1564735)) (lf 70926621122665) (lf 684626311687372816)) (node (node (lf 1261025489527685140) (lf 134153237332072) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1695889) (lf 14496120900) (lf 1695889) (lf 1695889)) (lf 3162371) (lf 11677319212)) (node (node (lf 864779649611399312) (lf 4563697676) (lf 864779649611399312) (lf 864779649611399312)) (lf 1567320846287716436) (lf 3260741) (lf 16912449588))) (node (node (node (lf 2483101701) (lf 14965571596) (lf 2483101701) (lf 2483101701)) (node (lf 2040001) (lf 14495825956) (lf 2040001) (lf 2040001)) (lf 202317723713640) (lf 89620398637080)) (node (node (lf 5570224147) (lf 118760074985514) (lf 5570224147) (lf 5570224147)) (node (lf 2105537) (lf 7748479281151949111338) (lf 2105537) (lf 2105537)) (lf 8255266875) (lf 702645107706527768)) (node (node (lf 14698111123) (lf 81368424022024) (lf 14698111123) (lf 14698111123)) (node (lf 1089990970752647314) (lf 1098993765584797778) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 3326221) (lf 102262098051116)) (node (node (lf 32438747504683) (lf 846774590507466764) (lf 32438747504683) (lf 32438747504683)) (lf 843811) (lf 3227987) (lf 119859653066816))) (node (node (node (lf 13355835527) (lf 105013292875796) (lf 13355835527) (lf 13355835527)) (node (lf 9224227824150620029098) (lf 1098976173398310948) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16846315699) (lf 100066497314868)) (node (node (lf 46732801155093) (lf 122608163815484) (lf 46732801155093) (lf 46732801155093)) (node (lf 98531217821732469624815622) (lf 9002857882564526833714) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16980598973) (lf 900805692213264412)) (node (node (lf 103364831715482) (lf 93463052107784) (lf 103364831715482) (lf 103364831715482)) (lf 12618104422856248672278) (lf 3178789) (lf 917548)) (node (node (lf 25841409253391) (lf 134148203773964) (lf 25841409253391) (lf 25841409253391)) (lf 1990851) (lf 3195235) (lf 119860592590926))) (node (node (node (lf 24740957921293) (lf 14965588004) (lf 24740957921293) (lf 24740957921293)) (node (lf 35738221912093) (lf 1098987168514752548) (lf 35738221912093) (lf 35738221912093)) (lf 138554908754148) (lf 13826023502)) (node (node (lf 5838675991) (lf 14967046218) (lf 5838675991) (lf 5838675991)) (node (lf 14564270279) (lf 103361072889916) (lf 14564270279) (lf 14564270279)) (lf 2056415) (lf 105563585773596)) (node (node (lf 1564827) (lf 134148203773960) (lf 1564827) (lf 1564827)) (lf 136354006106264) (lf 3424567) (lf 12885426228)) (node (node (lf 63225878470707) (lf 81370034765844) (lf 63225878470707) (lf 63225878470707)) (lf 16040911047) (lf 3277173) (lf 14965882943)))) (node (node (node (node (lf 1335429) (lf 14965833736) (lf 1335429) (lf 1335429)) (node (lf 65424633258023) (lf 1098959680724041748) (lf 65424633258023) (lf 65424633258023)) (lf 16913350884) (lf 1335363)) (node (node (lf 1187857) (lf 122609640030246) (lf 1187857) (lf 1187857)) (node (lf 516143) (lf 14496071718) (lf 516143) (lf 516143)) (lf 1693423836756623464) (lf 9150287701274697891856)) (node (node (lf 10805780629) (lf 97859890413576) (lf 10805780629) (lf 10805780629)) (node (lf 50033618231379) (lf 1098993765584617540) (lf 50033618231379) (lf 50033618231379)) (lf 3260675) (lf 109955995041836)) (node (node (lf 352291) (lf 6174310412) (lf 352291) (lf 352291)) (lf 1826911) (lf 3342663) (lf 864793388674187322))) (node (node (node (lf 2483200005) (lf 105015977410572) (lf 2483200005) (lf 2483200005)) (node (lf 1531963) (lf 93463052107812) (lf 1531963) (lf 1531963)) (lf 1990771) (lf 4496719916)) (node (node (lf 10403094675) (lf 122607492431922) (lf 10403094675) (lf 10403094675)) (node (lf 680003) (lf 9002857878166480322602) (lf 680003) (lf 680003)) (lf 16980599003) (lf 83568521216024)) (node (node (lf 1286173) (lf 97859890610184) (lf 1286173) (lf 1286173)) (lf 51132995624981) (lf 3293461) (lf 12885426220)) (node (node (lf 90068884532266470469812234) (lf 103358656905228) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 1892581) (lf 3424599) (lf 981894675970031688))) (node (node (node (lf 9739988966106397196292) (lf 122605479165972) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1548349) (lf 118759872757796) (lf 1548349) (lf 1548349)) (lf 68727597867061) (lf 10939662388)) (node (node (lf 83418980840616371454885892) (lf 115461539381316) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 127008023109831) (lf 1098976173398458418) (lf 127008023109831) (lf 127008023109831)) (lf 1153060609606975676) (lf 1134992876326191132)) (node (node (lf 270359) (lf 118759201587208) (lf 270359) (lf 270359)) (lf 135804116164807) (lf 3309861) (lf 95663149187118)) (node (node (lf 16040452267) (lf 115455700910092) (lf 16040452267) (lf 16040452267)) (lf 7047258181) (lf 3211625) (lf 917588))) (node (node (node (lf 9887652997285959254020) (lf 14965833764) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 68723570810925) (lf 115455700910116) (lf 68723570810925) (lf 68723570810925)) (lf 7986667575) (lf 1335380)) (node (node (lf 10268893331) (lf 118761350226002) (lf 10268893331) (lf 10268893331)) (node (lf 12175256455500754599946) (lf 103361072939068) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2023615) (lf 900805693018800156)) (node (node (lf 8191210140627507527822) (lf 115454895603720) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 67626206978123) (lf 3522875) (lf 109958679560244)) (node (node (lf 837769598262853778) (lf 945837291111497748) (lf 837769598262853778) (lf 837769598262853778)) (lf 66528037642313) (lf 3375481) (lf 12818645087)))) (node (node (node (node (lf 1335431) (lf 12818546696) (lf 1335431) (lf 1335431)) (node (lf 16577388723) (lf 9002956945263654748180) (lf 16577388723) (lf 16577388723)) (lf 7449960527) (lf 864780748316999696)) (node (node (lf 1224996691971784712) (lf 12818645030) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1564847) (lf 118760543928358) (lf 1564847) (lf 1564847)) (lf 17249018101) (lf 79170474770448)) (node (node (lf 3959660571) (lf 4966154248) (lf 3959660571) (lf 3959660571)) (node (lf 63228026183699) (lf 6980075588) (lf 63228026183699) (lf 63228026183699)) (lf 3326211) (lf 7516618796)) (node (node (lf 10773132750418740527108) (lf 103358119854092) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 1827035) (lf 3293515) (lf 12482936890))) (node (node (node (lf 1105927) (lf 14497079308) (lf 1105927) (lf 1105927)) (node (lf 103916399648939) (lf 93464662720548) (lf 103916399648939) (lf 103916399648939)) (lf 7718199347) (lf 119857706909740)) (node (node (lf 14161207443) (lf 122607492726834) (lf 14161207443) (lf 14161207443)) (node (lf 11953868501719538221060) (lf 891806191687614506) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 16846119099) (lf 10200973336)) (node (node (lf 33537050976269) (lf 115454224138248) (lf 33537050976269) (lf 33537050976269)) (lf 64327672045637) (lf 3473689) (lf 13422362668)) (node (node (lf 1053937981793255562) (lf 103360267517964) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 1876131) (lf 3440987) (lf 119860189937736))) (node (node (node (lf 1138699) (lf 118760074805268) (lf 1138699) (lf 1138699)) (node (lf 33539064504365) (lf 108856349327396) (lf 33539064504365) (lf 33539064504365)) (lf 112434528969722038816768052) (lf 13087719478)) (node (node (lf 702645114753925252) (lf 12818645060) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 8486430125394151096454) (lf 97863514947634) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 115457138689183988937637950) (lf 85769423585308)) (node (node (lf 86441664369572614215221262) (lf 891816085010481160) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 9076798002144061472918) (lf 3309863) (lf 963870381587218484)) (node (node (lf 1433745) (lf 6980075532) (lf 1433745) (lf 1433745)) (lf 6778560549) (lf 3375473) (lf 14630649946))) (node (node (node (lf 5301739535) (lf 14966030372) (lf 5301739535) (lf 5301739535)) (node (lf 106115557187741) (lf 134154915053604) (lf 106115557187741) (lf 106115557187741)) (lf 16577880279) (lf 14362894422)) (node (node (lf 14429642899) (lf 1098993770618060882) (lf 14429642899) (lf 14429642899)) (node (lf 61028197556295) (lf 118759873019964) (lf 61028197556295) (lf 61028197556295)) (lf 8658067569) (lf 981870486714220572)) (node (node (lf 4362346525) (lf 134154915053576) (lf 4362346525) (lf 4362346525)) (lf 137453853434066) (lf 3408193) (lf 119852807913524)) (node (node (lf 8929061901273685835922) (lf 7305712375291212873748) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 7449960523) (lf 3539321) (lf 122605478772744)))) (node (node (node (node (lf 1597587) (lf 134155384815624) (lf 1597587) (lf 1597587)) (node (lf 1499289) (lf 1098959680724238356) (lf 1499289) (lf 1499289)) (lf 16040911055) (lf 89619862257680)) (node (node (lf 1543675923) (lf 860290894329774122) (lf 1543675923) (lf 1543675923)) (node (lf 11806492703664705601568) (lf 6936777505910978658346) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 8389615707) (lf 9664364560)) (node (node (lf 10537361547) (lf 6979420168) (lf 10537361547) (lf 10537361547)) (node (lf 133605092909203) (lf 118761349414994) (lf 133605092909203) (lf 133605092909203)) (lf 3293449) (lf 12214255660)) (node (node (lf 30239724199943) (lf 945849385739436044) (lf 30239724199943) (lf 30239724199943)) (lf 876645) (lf 3490127) (lf 9298059838636526469184))) (node (node (node (lf 4764803079) (lf 12818645004) (lf 4764803079) (lf 4764803079)) (node (lf 102816351084699) (lf 891810587452260388) (lf 102816351084699) (lf 102816351084699)) (lf 16443662515) (lf 136350381572140)) (node (node (lf 1220629) (lf 1004418178241675324) (lf 1220629) (lf 1220629)) (node (lf 1630279) (lf 846774591447072818) (lf 1630279) (lf 1630279)) (lf 70926889558109) (lf 119856968712216)) (node (node (lf 85837127663781805736280084) (lf 134148203511816) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1761367) (lf 3359007) (lf 136347495596076)) (node (node (lf 24741897609229) (lf 115454224400396) (lf 24741897609229) (lf 24741897609229)) (lf 1892515) (lf 3277149) (lf 963883575726997582))) (node (node (node (lf 2885902347) (lf 122605479460884) (lf 2885902347) (lf 2885902347)) (node (lf 68723570860061) (lf 6174572580) (lf 68723570860061) (lf 68723570860061)) (lf 1135043461982863588) (lf 12886237248)) (node (node (lf 85772108734596) (lf 122608834658374) (lf 85772108734596) (lf 85772108734596)) (node (lf 57729259987013) (lf 103359059623996) (lf 57729259987013) (lf 57729259987013)) (lf 2105567) (lf 837755300114546716)) (node (node (lf 1564833) (lf 103361072824328) (lf 1564833) (lf 1564833)) (lf 136354006221000) (lf 3359023) (lf 12482723892)) (node (node (lf 32439284441139) (lf 81368424153108) (lf 32439284441139) (lf 32439284441139)) (lf 7986815079) (lf 3506545) (lf 14965792804))) (node (node (node (lf 5301723143) (lf 105015306240038) (lf 5301723143) (lf 5301723143)) (node (lf 138551351550138) (lf 846770192460890150) (lf 138551351550138) (lf 138551351550138)) (lf 16577650871) (lf 1597552)) (node (node (lf 7896026202252887867526) (lf 134154915668084) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16040714439) (lf 1098981670956793916) (lf 16040714439) (lf 16040714439)) (lf 8657969217) (lf 1116978477548830748)) (node (node (lf 10805813401) (lf 1098959680723648524) (lf 10805813401) (lf 10805813401)) (lf 68725718605909) (lf 3522881) (lf 14362001460)) (node (node (lf 29140480991253) (lf 846758098370002964) (lf 29140480991253) (lf 29140480991253)) (lf 13355992209000575352874) (lf 3416479) (lf 14965587976))))))
set_option maxRecDepth 524288 in
private def p15310 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x13ca5c5c44309e52e260c18b66970f0fcc28685488c0b01d420a8604822f045c2508234970b10140da45a9873216a25bfc0d501a600822e3c5c716db16bc1a44b6389fe2d8a294c5510b150dee25b837a812b0a7c294809496c72d045a6c5e108512d2e096837c9693048c1be44d3825a12dc1be442d89d60d5a213c42d09a6109a5a0c177166b13fc14f45298a5215f2306c5d50855182e257837c8bc315fc2f045398726160a295c5390af9025e29580968c1314442c3460782ae1722302c095085214ae29585e08c07175421445ff817a17e622481f48be7002400a80dc8bdb0b8c5b645e787222dfa2eec02916c5176e0c58b408b870aa45a645c183162d222cfc0311695065e0c5819685430a2415041cb851e072a0d7c18f035d06b60c781ac858f0aac1634213851a084a0d2c18d0349068e0c681a285e30ab4178419b8316066a0d5c18f035506760c5819c83d706440f5429d85120a7214dc289053516061588b3485730aa415c42b585520ad215ec2a905790c6e157831a858b0aac1624319855e0c6217dc39505f514fe2c0853e8aff16042bf456f8b0215ba2b4c5810ad114ee2c0853a8a57160429541578b86055a29ec5c30a7915ce2e1859e8a53170c29445398b8614e2003c573000d15462b985508a4f15cc29345218ae61482287c5c10a1d14962e085248bab17742ed45af8be616ba2dac5ff0b6915b62ff856c8b8b18142e245138c0a144a2b5c6050ad5174e2ea85e68b7f17542df45718baa15c22dec5ed0b79148e2f685228a8b17e42a243938bf20e4a2d1c5f90b45135e30484d68b97183426b45c98c16135a2e3c60709ad171630184d687ff174c1ff43ad8b8e0eb22a2c5c50759150e2e583ac8a8317241d641578a86055a29fc54502ad145e2a081568a2714fc0ab40078a2e001a287c513000d142e28780068a0f142c00343938a0e001a119c28b046508d6145823486e70e441b9434587260d121a3c393068d0d261c9834885fb0e5417e42ef855a0bba179c2ad05e50c76157831c9703064c5c04b7185262dc25b0c39916c12dce1498b7296fb0acc5be4b5b87fa2d6a5a7c449169d2d0e1548b4283a70a5c0e9430387360c0a0d9c193036506de0c981b6836b064c0da4377872e0dda234c19508d1086614a821886430acc190424d85260932123c293048d091614982448373064c0dc41ef832a07ba0f9c19503e50ca6159832886470acc19142d985620b621acc39906b10d5e1cc835686ab0e641aa41f7832a07da0f8c19503e107d60ca81f48377064c0dd42db85620b6a16bc2b105ad0b4e15882d285ab0ac416a432785660c9a1a9c39906a50dee1cb837a86f30e5c1bc437d872e0df25bbc2b316ed14b61cc852c829706540a545358be614d25c1c14102dd16c62e185b08acf17cc2b34a938b1217a24f7c9ef15252e060e68063036d2a36043808500410aee15482ba9427284c19a83311411284e509833d16110c96159832493df2e044f7833d15192e0619a833113d92c2e19a8b0a96ff046c254830f06e52dc6258824696af2dc452d89df065e297a54dc39906bd17c62f985f08e53287c58c833316491b861548031019a2d5c15d432588920c92366c7290dd61b8412986cc952727c454d833315252bd643188f9066623723caca0515ea0ccc5744325817a0c92398c9b312f60ccc4d747298f2a1cc412a872884930a4c1244b7d81660c9a5bdca6b065629725bcc39906c52dde1cb8399064107a60c881e88f2b0974133879496eb0acc059832496e712c41244b7196e2278c19589e696e30ce41998a6c96df0acc1924b6d87c200fc1f980530ba3174428fc5c10a3d2dae0c0827b16cd092e149824a96d30a4c258824a96cf04840a34b1d879e0fca589c18f00b206aa20ec421083a0f2a15bc2a9056d2c0e58e8b1305c62c0a5b2cb3505d12c7617282e116392d8e17283cf05752d86079835496bf05640b1811496bb0a4c21d843f048d2d6e0c78061035d16262e0858896830294017820b066a2d0406f80cc8a5f17042974b5987b213342304b578b1614c62b9853092df25bc4bc833112c92d5620a828f00ea072a5a9c4ad0a0213ca5a8c2b107360e6416d45638bf2158a5a7c0bd0651084614682108a37146c2c24b4d80520ae259dc2b1008e022c16d455f8c0a157a2cdcb3b0b3512b625684ab0795052e22480bd03e505260a4815902952d2e101833d0146033a5a4c3d103352d1e02885fb8a92146e2fd851a8b5716ac30285328a2b162428a8b458a9e06622c8c5910bf2160a5a1c3d300620cf415e4b4187aa082c0ce452d88fe03f41aa40df8a9a175429640d98a72170c2fa400d81be003406c4b399672043c06b4b39815a05bc08480d6815f0f2c212843b09e502b605780ad02dd154e59c8552967f0e6c2118302967b135c2158603167718142eb458d8bf21642284c5090b192ce62fc85cc8ab317e42ac45a981e605ba288c5110b51173e1f9850d8a1a173a2c9c5930bda169a2aac5fb0aa9165e28a85968ab715542fd855a8acb17e42a9455d8aca17b42ae40f581f203d40104b3781e203bc010429f85120a7a234c0b103e5118e23483b308c51e3e12b878e966b0b6418282da9667056c0b1814682bb05740b2814692d30b7c17289688333062c0cc4b31934e261410089ba965f138426c81210491) (q (ReplayFast.packedGroup 6 0x21541b48067072e2164351830909322a6a285c369086b0e5c3a24373805606621a0c36900b9084e05881f483d300ac1e88514822f0f5c41040d198120142003c00701a204041cc8c0111f9001e00388d881bf144428540079212037c606800704f6240c1b488ea800f09ec48483d3057a161c2e985830ac6162c06887ed07320e3c1cb88f505662d3c45b8341086614c41e982a90406167c051845908ae05cc08c843503d607a41c1837304be03942db85b90ace15bc29f8213000e045a2d7c5af0a2d09ee1cb87ca81bf0cf419886bf10bd034642088eb04f603444818c0311ea303c0b08169072e02fc09c814506d20cbc37b40d19206034401688d881a324240688c0b04f5034642f8139067621ec1ea820b01be03421a1c2bd0a5220821a0cc0710bd0be6058843f03e90bde1a1834105f20bdc30346bf980e23d203fc07b00fe0e4a13dc27b12060e5c60986be8d8308dc13f427b8d8221ec13d885f12061adc0ff88b70bf223d419786bc8bf30e641cb882684f709ec00645e9843208b213dc87b04f622dc46386b704021334484427b918e210413d84bb120602c40fa85f9085e10fc47a8909065a21ec1ea802b1822120c22a85e90b120af446c48c782c205a40a3800d0d6e231c42f820510f5304e1bf86bc98230e641b188fc981f23f4088885e981b00cc43d4c0b822223f2604c5230a391836150860d0af520e647e881505ca234a3f9c8390fe62102603c399072e02ca602c0a30dc204045bc4c03887a2dda059c0b30645300624c8362904f0acc5a747f39802209c1e782b90b0a143460184830b1614841cc836302021fcc029803d1051209e019882698070f3c41483e307e6300617287f297eb12dc096824a886b10d425081ea808b01140d1492580b62fd2491c9250402080c4914925924a082c4974bff87520c725fec3c103712d162928b4497f70a8c13f4bf9840e070c0ce4bf7895e0dda5ecc3d103312ee6089810d02dd2d0e1b3847506c1241e1f1803d0345225e1f082e3007e0b1242ec3e3175120ee1f082e307e5141e2aa8506905711fc5dc482180660672304c02b004e244a0f3c609057906a644b883680af20c441288211076077441681a91056028c0ff83d700660aa41498295052e1d543ae874f03ce066c2a3855100ad06a605181ff107614bc1498295052e1d543ae81a90e9d20ee19c883a835306a442e48f787ae00cc5fb485d87ae00cc154818d033e2f6202ec0ab00b9150e1eb8033033106861eb80330a2a0af202ec4370639015e297818d05260a5c0d0819f0a860e4c1fa8057037501062bf85f6800f063402e8041000d11861d8846083bb077441248538aca068a0eec1dd10a60f5c1ea88da90a723dc430885310ba241c10580331685241e42389069687066c2a7858916852fde5fb819a908f0a4c14a884691ef214c46b489b8416236a430c293052a2e9a2f5c89b0bd5214e1498295174e20c44488293052a23dc4298bf9066221825fcc033055214bc1f1829505221fd401e82e50bba162c2c285210a1a014c5e78b1c90c3211c43048f7906200cc5fc85c10a9e16245a180330b822244149829517f6211c47b4bfb8a9e162419982bc97f30a4c14a820b03e210fc4214bf78a9e162415e4bf586d20bca5f9c08f17a12fc602885d107e1228641881bf11412fbe29485c097db066c29482b897d700cc01487f89197016c4654be980520aec28d805097cf2f9c1e883cf10d92f9e46b83d710f12f961728b1c97c7039c5db80d981b2041a5f0c03f00a511861e0846097bf13345eb4bdd8012005406d4b97972e066a46dc293052a236c42388ac80db01640364bdb8b6217225ecc3930a8e066a5c3c3d1170e17022fdc5fb03312f26287854e913715440cd406180c20ff4179489185260a5443fc0bd089207da432c293052e2e12423c43f03e114be29788648ffb0164037454b8a46152a297c52f10fe1ff40ff88470402226c4488897852a0a440888499045922165e4819a8ffb225c1e88885006617042a7858905720b943fe4bd785260a4413f4bd585c60f8401f82c6819b033406fc0df03352f4e16f83e116392f4614b829103b52f161a58b74911b10dc055831a8a5f0a4c14a829103e207bc0a58ba7087e0274446884711360cd4105802f07aa066c2a7854d0a5e174c0668bc5179f04045e6c48304592f2e0ce8bc988ae2f1e2e9854c978b0a4c14a81f1085e10fc22b889a978710f45be4b8b851612842e2409582fa025218fc3bb05ae0c7c1ac4447888e2e2a5e0c181028d2efe02985fb03352ef601e802900a6146c15b437b825a0dea139c273034e045a5ddc0e708d60d1a4bec4130851084e072846d042504ee09d813d12f92ee607e8358976f11ac24540b7817602dc0b74bb5828e2d9c08f81b897670a4c090816e975f069c5d74bb1828602b25d7c1df153d15de11a829f0ada15da5d6c405036d2e3e13d8b8e96db10fc2324b4b96da04b45a5824a975712a45d14b918b8a2e425d4c03d03492e9e05881ee974b0acc1bc4ba3834e2d545d1823496db04ac1be459d96da16722d0c53f0b412e8e2b68560974314d428b4b9f822200325cec5270b152e6e286858497332bec500833d15c52d2e5a581b2972f14a415d4b958886120208ec11d023e00825c9c123028d2e462eb8428971f04845b44b8d88ee) (ReplayFast.packedGroup 6 0xb16290858e855b009c01e8bbe84f700cc5f642378fe620ca0f4c3d908c906960018822827b00cc15c4135820e14ac14f413387061f2a075cb9b163903460e981da812702ac0f5409185ca170a02ec4050371010e1f188668007001c1c7805d0006216c42887dd10c60ab402d83cd109e00b419b82bd0b06162c2c285650b1a1484293850d0152010c17983ab07ee0fe442487f7007a0b940498393163a014c0d280e9090a121c0758106808702a419b83cd005a0af42c385d30b06142415687dd07320e3c1cb836906de21541598b4f109606442198091090a121c2a283f705d617242d880d1068a0d1c16f8043058903461cc839b0f8902a61f18848812310cc22b8201108900160888b78800704f402e800703d2301c00282a9079e00b4001809111ca23b41958431057a160c0548545031621c2054c3e31115024600383cf0552301c1c7805b01a21fa447c80a9066e0b942ee80910b06162c2c285650b1a149c28682f30126223c1f1803d10ba068c5de83f307e211b420a80e5090e09ea068c02d065624942c882bc8153301c40940a789062f4a001c13d00ba07a40028007180e0e8400188e511f2016c1fb83f9102600b41e78337057a1614286858b0a42160c2848c070fd20e3c1cd82e5014e023c18582e711c200fc16383f300a612142438bdb1775029e19b8091005a0f3c15e858b0a4e024c17285850a1a1fa41c7806b02662f945f48485090e00ec303409185ca0f3c01c809080070ea409e805d03d200140168007079e0e3c19582bd0b06162c28485a30a4e03443f388ed10220b9417b831d0006000405380a9046e105c0498135012302445f441358b420bea049c02d026a024c0354237872e0e6c44b82370f590bde17287e7005a0f3c19582bd0b0a14342c1856507420e3c252836d111600f442e81a3177a0fcc5f483f108da105407284870122024c303423785ce237a075c53b0b95034609e805d03d200140168007079e0cac15e85830b460ea41d0805b06d20c6418e800101d6207c2c2850d0b16148401683cf05ca2f941f880d100a613ec5f140eb8752017409e81e9000a0cac0168007079e0af42c185a306d20c7404e834107fa161428685870b7e174c1fa83a101d60c4422a84c102222f94403880b10060bdc11b800b03710c461e782bd0b0e16fc2c58551070e113c2e042f781ae04bc1c440eb80ba04f40f480050656001c1b4839701d61fec17287ae81d7017409e81e9000a0cac0168007079e0af42c185a30b0a14341d082dd07e6001c243848507521f7c07587fa800b301c0038399119a237446883cd08620cb4188848302220d9418a800505ee21ba002c369055a24942ca85970a221504002831c862b0f8c44342f7871e1f941fb8007090a121c1fc84d70baa0e8401582dd065a10c41e6880f01d61694286842907e103ae1fb838f07f217242d882dd06d2016c1cb839b06320c7400080eb01520d2406882f70f8d034609a809301a201aa188c8dd180e23441968431000e0f343f2838f06220c54457886f03160c5c1d083fd11460dac2e785e486d7115425d84c1117608dc5fd4317865a0da421883cd055a24942ca85970ba614442a0845506320c741ee83df07c212f425f80eb0b8d0c5619684310682168c2f18457040221ba188c8dd180e23441968369000e0b74188831511920b8c4074315980e234402d839907360b4c16a8887077600dc0c6880f004a037c457822108d1037e15683410156037a0f4c1e911a50c461cb87cc84f70dc41b7860683d313b402e84df093a04f4003839b079e00b418882bd0b06162c2c285650a421434480827b090e224c1f18815007a21740d181e910720c520f4c815005a001c1e782dd07e2014c5f480e502f2041c20a81e8862b0c2c0478be886230cdc480427b92020cdc3e8413d80ba04f20f4c6030a6d04f609e8025103104f6482800711aa09ec60388f3086201fc1e688e900b60ab41cb8331057a160c2a287cb180e23cc156839907360c5417587be80ff0f8c44a405d800e300c03f82ad00b604f447988d5079e00b413d805d10320b9415c85830b1616342a881e905e60c441b541e987b20fd443b81990386103c26688c280bb001c285807f027a235401683cf180623cc02d816102d20e5c15e85830b1a168c18b82f300ba0ff445a88a905f208dc3bb8877028e230c0f4826d0ded0c5e13d83d9000e0f3c60188f3055a0e641cd83150cd61efc33482eb06d602ac18b88b50a8a10fc1ed846708160f2a18ac31506d70e4c44a803d103109ee0c58876827b01fc09e827b06d60cac21a83d910de06fc0e188a3062622ea1b5cc0306d610d213dc05b18060da41c088d106d60f3c016806f0a4e162c15c82e5102504f603f805b180609ec1b488d1079e00b415e858b0a4e0dac037813d070622fc26687d286d70f6443981c3037e22fc4528313899a0b0e202840e80ff300c47288e9119a0f3c016832b057a160c2d183d900fe0174458843f08ce13342cf813d117901fe4748c0311ca0cac01683cf057a160c157839907360dac3e487c10cda0c4c18a807f11ce16dc46f83e1058615141c9841700b20bec2b983fe8b6f0b9c3d882e51021167e0b08169099a051c45e887103861b22285cc0302c205a41cb885b10a2051442a83690a16167c37b832b109d167e428885b1806))) (q (ReplayFast.packedGroup 6 0x10aa2d0ca150662282a2cfc3d70755167627f82a087cb0f5c1f2459785c227222c8c5910dba094c365459587c62e1a2c8c26704aa1c92036c1bf00d913465b884d116e515be0df8a728ad313fc214423385620ba2108c17b02ee1aa20a9c28b08da077c2e585690ade08440a982328b1f17fc41542c985920d62020c041176d15f60bd81730d1515ce16b8358817b02f419342d185a2012a049c4330125159e16f80cc885f10bc0654535887e07ca12cc5350ed21e4c12c86e88ab713f43d440838106012a01fc03f007a2a5a2a9cb1504022b2a2a2caf915c60b944ad453d87ce0b4a29dc6b902e61b9a29bc46b0ead14d629a86d704aa1d8229ac26304a21b7a299c0b9047207ba203c407036d14c6032816e8a570f24193451b85ca246a217c44b085d142e28585328a2f004c16b40c3818605cc27a844f09ad14562d8857c827f099c0628381027d144e27a8173018a144622684d6802f005c16b429f82ee098c14f450b8232144a276c3bb0782109209fc173053e15e42be85350a7a04fa26bc0e508da0362268c129036d0fb61f68516897f1004207413f827e041a03fc41f00fd12f627a844d091512de13886c4894b031c22880d88923065415984490795123631186250795121e31f86410795121631c863b0795115e1048a7688ab080c520443594ca0b8453040c98d5e0324353442f89221344246441b80c606da1fac7bd0f6a11443b842c1810203b4160404595da2c045748a8b008a154c5e942fd88a61e12160c2c108de0bf206cc0d909150f760768346868b0f741a286c287bb030c06287128197032c1ee841b14f90b1601f8bd5058a01421d4c3f50751106e101820b14890bf62ce82fc820b006408f8104882f058c10c40a78a56029a1a4c46b06910f7606589e8819b03341ee43a796060e9a1ffc2e505c6295a1fecba1020d0fe60968125064d0fde429854687cb00cc1fb404587ca01121d2c0b907490fde28a813c80db00ac5a2806c87eb248c49581ff12a50a0e141837c827f054c09f43df84160f7a1f6c56704210f7e19e804287bb299c4f08203147d015628d8054875700f418f43a9924624fa1d3c97512d2258a141c12d02460a0a1d2c23903e90e8e506810314410e2e23680e50c0d0e262ad81a2870f00fc5f4436d85c20c7a1b5c5d100a10d1606386c8868712641b3431f8052014418ec51b0b850c6e2f885d885d7162404840df80b6037a0c8c02905ca00f448382eb00a1013e013804e81bf064406f409d8656027218cc4b71695010e1eb8042862f00b415e413d87ae04f218ac26716810c4e0138bd8862300cc30442fb85521772017c02f113102461e7809085ef0f5c19c804285e702b406e421188da084216ac04905a9056e0b1815b02890bb600a80f7063d011e023816e85570aac4fc81f913c90aae10281fb1481041606d814482070cdc19e8a1c819f0f8c0d140cd819a08040ff8a10819b27dc1058ad08197032c56d820b13f5032e10081ff1441030658282011591013e2fd804e8153111c0fa40a782f6041a04ec36906820e2c2de85a680ff106c1e5407b80ee104c17e404380660d0a01dc501093900e61ec8312805f00e401d802f110e0f3c16f80430576162c290807b005e00ec44382df00860f3c15d85850a1a224c08080a716f101ee5f087fe80e70da45ff8924808700cc433402f805e010c6018339066623ca021cc0311a20cbc46a402f910e010c01780bf007600c41cc8397067a2bd41598b4f06462ddc45c809d085e07fc476881f07a2062c155803f0336151c28483930a8a0bb444b4043808621bc19e887c8087010c601887280870ccc437403b90ce00e401d8043111e0ccc443404387320e5c1918b77002a0eec5a888888077010c44980730075010e05280a30086223c22488808077222415887ff004e0f440cd854d0ba6153c2c48399019a040403d82dd06ca120c24c889d0076115a03dc2bb110d01ce449820b040a07fc44e8881087e12645ac888280870e641cb809d014a0ca4447403b87320e5c2188433111e2d3c440403187c61ffc1f180310073000c414403187c20f8c021889d062a0b9401480310fc60f7c1ce83a3071e0cf410182bb0b06162c2d185310a4222042fc888f0072029401d403987c6010c44e8031040622042fc888f062a0b94014839d067a0aec2c185a30746030418e810507c20f8c18a8043113a00c419e80c100721f8c081838f07be0e8c1728029073a0aec2c185a3040622042fc888f06360d242d9853f06da01fa01cc2e500520e7415d8583074a0e9c01c839300e62fa2021c3e107c6224c00280a909320c5417280290fc60f7c1ce83a307320e3c6018363111e040419980a50576160c2c585a30a62148401dc31b063a032c08c805500a605d401d80390b5e0d22018c31507c60c44018833d06660bdc44e4031862200c41f083e311261f8c1ef839d07460e941d383db071e010c44e849905f60aec2c1858b0b4614c418c8b51006e1ffc18b88810bf2223c052831d06361b8406783930232039c1a4810505e601ec2d7431987c20f8c4444317980a224a17dc3e305ca1ffa021c3110062010c1ce82fa86230f8c449839d034a010c60380050066223c44e833105f72e5c1ce83a307da221217bcc03111d0bce1cd877285d7159428c42c780662e5a002c4990009) (q (ReplayFast.packedGroup 6 0xc3c1ee45318af20c14235c5770cc50376235846d0a61007e4e189cd06622762008c01f002203722aec2b30b8a2e2c24f85f8886f0ac4159846b08da175203bc07700ea1572055c43701550a26144828f0b8619122fcc67b06f619722bcc413082a157633385790c8907ae0b484f283cf00cc1eb81e7068102ae055823103d615745ad45eb840e081450d438980560e221f0c3e101d50c7618e805280c30da4030433394262c5450d833316410bde0db8b8e832f0bdc0cb45e38cae087431445db85620acc07280e70bab195c41586768b8f1a0427d867e8b87075433045b59222178c4854435886a27622d6c2b317ed15ee31683850ce10d4e15882b301e60d741a9457988460ac404583028a972c7c5888331165114fe197832b124d14e60918ba487a7022c59f439f87a60e7a298c653105619aa295c207148108260bf8bb283f707ec103819683f707ec4f581fd13b507ee0fd8209148d078e33981e28807100420184f2892314b4248847e8a53286c4f2820113f10fde1fb89e488cf03dc23344e988b611741e5446788ea0d52163c3d7058d03ae17280eb0121078e0f18a628863111419342f78402081c10589f2832f065c0ff8205158d065e50281f913f902861d883c108cd010e05280a117be010a050c8c1106e23ec43a8197116607e402184e902ce070c05082f711de215c1be8bc2808723fc43a883700860cdc47d4043832e22cc1008865114e06fc021419785260a5442388ff032e082c5d38856832f2244477884711fe10c40ee803305260a5414b8291174e07c40f78857078200640dd88a7037e065a1ccc399171907de22381f688ff03f423f8218821702b406d80dd02162e0a283c3d517f1135627d85790af617c42ea84d5091d0a3614680e50a7d0fde539833b14ed0cd601e83cf05ca2fa2160c1b300c614c2157c0bd105501ae5ce806a817702ec295811c83c719cc56781ff141d07861e78528833f00ac0ce854b00d106660c981d2832f176c19a8101179a1942052c86d03320b0441888cb0056067c4268197115a236c10580a4832f14bc14a81ff03c2065c384419f90da20c401588cb05820664297818d05260a545d388ad03c2065c319870903c6235c406803d0a0e21720cbc18d03ca077c0cf862f032d078614a82970e02077c38140a5852a0a4c43f88cf055e21b429781dd0056232c0528669101906660cc82c1109a21b4149870b03fe226a0ccc3f710da14bc0c68293052a0a5c16087050c6a067c41888cb00562e9c38588ad03c20e4c2a38be703310fde14982950e360b0643688651141063e20c82c08317063c02c8392814721dc0c588d5055200cc1eb83f7103223a441e800300b6028c2e18539007a00ba1fbc8d510320b94003439f86620c5c54985c6873b0f542f585c68147029405188b50bf223ca1c4c059035b0fdc1cf839d071206b21fbc19907ee151c1d0855903590fde1fb81988a1716d42d641078a16041a210c297084213ca284c90f1242080448541278256049c01044b3896612d41e543ed8a122f52050c32b0085027e050809f01460fb2342c45b08ba01fa339c673041608044fa467595622ad41718946886b263c10089aa87ff19d41ff84348ceb24f449982df12690d5e23d83568ce7277c1018a3c889f111c0f843f587ea0bf43b5844f0f6519461ea8bca8c93192433a868508a21942324c2fd0ce6113c32442fd889a0bf2222c445088213ca23bc47709e611141ac46db865a296a36bc33114d91b1619b833d13cd10ee21d843909e501060be84fd00820a822d5c0c5020e16ac1a346bf88e611c41e5434981ce0d2226ac4d508551ae622d803a8d5f0d4402482d88a7b0b4c29e86a987d213ca353c32b066e2c9a345c0d501a60a5c546816f023e2dfa336cb5f0289169611281da8aef13ec2d2445388a60dfc1878b248adb2b8457982e512b115862b0856d0e260944391456d84c2094c3ae45618e5a1e3c3b24017877e005a217c42f0e1e1cac1328738885f10bc3b182690ee110be130826f0f3d08d6209860682ab0ebc1dc840e82a30fbc27d842f063610aa0a6c253034e13fc20a814d039605440aa8576829b15842af856d0aea08d40a68b34853b13fc5a6829c8cd3062c01e81979792065a2bec1790af9156e27d855a85db11dc17644af895e2d22119c23316c91906571827b149d18fe52989b9037e2ab22eec6030c7e17740e0898b0662264a31fc1c3037a267c19889a484f70f5c13d463b9302070451146038c0606f40e1899a88b318ec22c89ea8c770cc419e89e28c4b05dc2b4462381ca039c3c545698ad21672304c3e705fe109229dc5910a75181e2b48b348bc3245416f891e8ad317842b44603945e07044c345fb838606f44ca45e5936a293c0df8aa88bc706f448645dd947228bc1988a328ba70cdc19589708ba30704496452987a629f208bc1170a5204f22e7c5cf124e24a4198892a8b9f173c19e833312e1173e4b3833512c111661998a70886710cc22c45c7886211622e0ca5b13be0cd4531404f807a013a2dec36706be03cc1ac45b9807a16de0138b47033501562e1802900a902f622480bc8b6700a45f780908a7716cc373425584aa1b8c395825d0f190846108853a8b671e4412e872e84ab16cc13382550e4116ce36382530db5169e0bd859c864702dc19145a587de) (ReplayFast.packedGroup 6 0x234c075881482671f44002c13306560cbc001884f000a234a099c0031806234419c8855000a23c2001c00302d204cc60382370676069211bc863067223720b4c32d06562372099c8f9066e2342001c16100061be427384df02661f4c267824f072e0e6c3e087cb0f9e0dbc1b8841302d22d8c3d0416982d204cc3e984e709be133c13c87970e7a1f3c1278ba303aa1d4a0b4c1d90d3d04ce0b086f9072e04ca001c1610df220d409c800282c305840b48145046e02fc001428b851629fc4cb81bf14490aee205840d03d50a6e0a5837a85330c4c01385470a9e15242b2851f0a1a21741068052851f11fc1164289844e076a134c01703320714101c2a303b5014e1f98bcf00a5011e0248046812b019c04a411d823a0512063ca55040628ea053c0c701ce029c14d409782f2013404b857684530f9c3544077845201da008c01109d102ee00880ba83f7004425941278022049a08ec011023907ae00886be83cf004434541e580221a1203fc01100fd0786008841c83bf00445a941cb802212b2057c011015d03d600880f4834f004459b4021802200820cac011079501ae016806b057506260b381ea82a70cac0f3414d849e07ea043c0870095046e0158506813b0f5c0f0407d88e21ae203cc011038a0664546401d85c60b1200bc639032600740cc81cb034e28b453f8079011e0c1c18480171542251455183d7007a0db203cc1cb003a01e41468199032a064c03e84af013a086c0c48659175e193a04ec09d00f20a3403e84af039600740cc81950326086c0c481a7153e046c32a81df0c95046e08d8baa813b01f40cc861f082a089c04e84fb0c4102760e58079051a12bc30c84a907220074113821b0c4218540a98612803b18e40e582570332069c0a6808f03260a2c1838309002e180c00e81c307ae26742da82e10b71007603c828d1782048c09784bb0792065400e8193145628c451b809d064e28ca0e5c19503260a345b8865a829b06540c9828d16e2196c146807900fa12bc0a682570313066414783c9076e0f141df8227044a086c308863d0c6e121c246863100ea10541c88288829b01e4146807d095e066414786130c9e192c03a84150722046c2548227044a086c3c2862704d2191a03cc63900f206540c9828d16e206640d3865a80f301e431c407d833207140ed4079832a064c1468b710cb60a640ec862b04ba066432f860f0cfa0c5420a814d0aea129c251855f039601f403c8193145a065454f8a7f03122ab44a283e307a2009c2a083ad0a1e15540f28ba885330a6431581950326097454f899900ce185c10d861503be184a14cc199038a0a640ed42f784022aba146c3b7078a103a129c18317250666321819903aa197a0ccc64303ae19f4321828d0cca104c0cc861b02fa181a0ccc643049e066432d82f70cbe094c31c42f783aa190a159c4130ad1091633c862b070219ba0ccc19503260914123816509ca0662158c4130c4908d60be8234851b022c2118198851312a408d826982f213ec1c542298a16179a10ecaff14a2080456141758f761bc41c187b6827f0f8c1e883f2823313ac26e849c820f11cc1f540ed89fe183206ec0dd12aa0b8c57340dd85c20b7c4af40118c9a004406e80ed0cfe08a433082610af20a7206ec62901ba03b433f84ff04c205ec2ed8135018e19c2076c3c7076a0f0c1de848481bb198411380108103078c2b380ca80ef11bc1ee404189ca133a00dc2e5156d004602080dd0ce20a242ed85ad0cf6020430e817900ee03b408385c30022197406e801b07860bdc31641078102187402081790bb61a0421b867109fa129432640ed8722041a040c0dd0b5a19ec02080110cba19c434083c7076a0f0c1de8b6b0c5a020427e813f0909020606e85ad0cf6004432e8b6b0c5a04640208671018a05cc18386670722176c14485c30c8a02041fe404184d20c24008865d01da037433882690d02006c1e18b8f036e170c30e8041051903b606e85ad04d21a043388289086e18a430e862d0cf601dc146811902ea0e4410e865707ba03b42d7421d8c3a1a0410e8661008319342288040851b18a41a98676850300a418e42698cc61a042e3867f0af20fbc2158681086e19c42ec85f1091211443264107818a041a06ec6830ce2004415980dd06fe17e206ec2690ce21a0422684f500220acc32e843706f619ec24f84c301ba1802134c3c7076a0f0c1de82810cc209a424242818d0210dc14484f505020e5433882990b86191420c855d0bde12f2140c0110d020acc333865d051210dc341830506f613d433f86630cf615e41f78391093e2cf2139c46d0915097e572833115e1053e27184ce8023053c008862c829f14e40a740dd8be212f2008c28d0d0604bc2bd825f0d0213d4250828d0022037432484c30c0217c42454011878e0ed4146845f0d02004412f844d05661e5427a84a1098617f42b5812f045e09cc14c828084e7170c1e383b507860ef43228273090900460978010851b16b40a740dd8d020ac415980dc851717ec31d414f8cfe19ec2e3828b0d020ac415983910952046c21b86710af217142e485750bae16c4298828d0cae20ac33b830f17760d1c0a785e30b3a1982146c3910b8e15e434084370b9216c42e285d70b9619c41ee86770af20a34184846a851b1874185807706a618a40bc828c87bb)))) (q (q (ReplayFast.packedGroup 6 0x107620e8a7b03f22b621dfc3bf08df11bc0fe852a88df2b540fc8a76877f2bec5608201149d0e8e1d181f284e30fd4231827102ea2bfa1c4c32d1611090e114819482f305e41c440e78eb21dfc35b86d508de039a0fbc065048500be2048241005e07da031c003013e018c01040a180c602821acc41b077d0b461b082d706b10b2e16582cf06c103ee12084b8811303ec04482d084e309c424b404b82ca012a16fcabb05be2aca274c19f064112e620484b889cf02d40f944e594e609ec58844df975a11e2175c90705d6155a261c4230116074a209c0a304521202203c4d301790c7620987c080f725f42cd807a8493073c20341f5816a07d20d8c247049206c418e427189861e7c13886e289af09943e944a78782129a261c26504c61bca12dc79104b61eaa22cc4590b8100ae0158594897b12f452f423d847a09fa25ecb1904022b3211cc2150472027a24fc14d040e07e4567414d94c607f451e40c7829a031a247cacb16122c1c0558ab2883313dc3e9432f89de138424e42af855e0d8a054c1f509da02a205ac0b5093d0bee20c82fb06760cba246c3d9058a131420741898312123a21dc4d30bfd0e8e05c80b5087607c2081c3a302061232216c4ed0319036606c83b5002d077e21681de82070e8c0818339165912de28084ce88430a54210413793a204dc50c44b389c6136424e44ad86562c82254cae3022e293a22ac50108a9129e1d9840e891b2c6c19d8b1680e705cc0394031840a00c204ac26701290e2627a851082f705ec2524279837e0e220d2c17f0349039e0b980e684df09bc24640cd89f60332078c50304f1021e0788086894b10542b4413582f604d2073c0e70b55128e0bf866c89432c4458a833b141111264f681ff150509ae22484a104ca09ac36a441d840e07f4521432f865e107458744a18ece09c437344498dfa1eac131878687f311241fc85fe893f02e404f42ed83de0bb40f842ab8556280452781ff158106ee03281ba88331ca420c8b0b05f5125e369876304d61dc2247c0b705810e661cc80a2891b123425b873288ab07ac22a84c501450c56142831504fd0a8628a82a0891b099413186ce89171c7c3a1818f0e75029e0bd80a68913263c0e08a36890f070c0de89a288ef219423b425d84ba1b42242c325066511ee55589b7037e29420d4c1a900ad11e62f28479134206f44c644798382070c51a447790d620bc0df889e88a71eac3d287a708a61d9a0efc1df06ae0652239c47b07d50b3623d82cc88e32ae42b789d088770a4c04f43b9809203cc16d423b83da06520d9c43b03660a4c11481b30476017a0d9c1b503660ee428b426f84c209b413786ec88d70d94191445f80ca06e21d2c3a5013d0e1e27d848e819b13d43ec4081819a078c1d48081070d0efe1df827288ab07ac24e444f858a103a21dc409087511360a0809e889703f404f4447881a102c1ee4445813a078a21dc23d036910de0cf8b6e8867044c08881448863000c16c442b83020512210c3dd01450b8e17185e105ca165a171c9bd138a0b8c489433d86720cf453d441d86720bea20cc2fb067a1ca21ccc39908f60652191c5290646115453b42cd859a0faa201c351013d0fc60cf83e7816e2dba1f0c33d06762c4216bc22905ad0f7623e8479032907ee0fd8127824e0df21ebc493092e028a1e5c93914ea0b9452e40cb83c60ea417280ca878f10140ca43c594ba279419c8a728267052c06681e307c20ea207fc1330286050407f43c38476019402e43bf8476027a1dec1c503320a5c265840b081a067c0ca43b5898e132c05143ad853e08b41cdc4950936028a1c8c9b9072226ba1c9c0a510120b9446242df85ca252a00dc67505be006c4a442df85be0b844a640dd81ba0e4c56e439793a6146c4e04395879e015207fc0ff013d0e4e57582e512ad0e461728910871f07ac06c438b899206321a0ca2d14a2292c51d8a4d14aa0cdc030859306810e0652982e512610dd610589ba86e300f41f18bf086df082c57d436d82c207ca1a9c20703f22b4a0c4c3750311090e12181b8868f07ec1be432789a60ca2191c529041607fc56a431d824a008205dc12301750c560c080e4818f065c06389dc86270f3410085b6858f0b94163430f8032036a17dc2fb061e285c19b8a06861f0cac1968a0e85f7168450f4279896209e426740a180ca027a023c3d90142103a001c003008d08a6001822885e7000c22742c58006100a160c0030861082600182088217000c085429f80062ee2139c003058107de00181f6846f000c21041e780060c8a0efc00308ed02a600180a8834b000c0f3419f800611120c6c003087505be001853c82d3000c17941618006111a099c003176103960018bb2816f000c05b40d98006077a062c003167102be00180ae815b000c05640a3800613ca04fc00302dd01ce06284d680bf000c02382d6806304dc0e1819e805f00640dc40038006028a003c58d0b4601ca002c3d5040210ca001c007000612645bc8133000a112c0b08225043e1e84017877909fa09cc2fb857f053e1be2017c0050f11001e0b48133000600bc0c6800700620014225838f1072234c3f5881505520bec1e7803d00522ef42c1858517d21594286817910ba241c1f880e508da01d427d80d90916027c2fa85ef0726055c2af805f16a905a624180070062) (q (ReplayFast.packedGroup 6 0x67c209414588fa08da025c03502b60514025811c84ef28d41f28ab284df24ec4bc820112a1094e4bb894f040224e20f5c9d5135208044c64011802207ac11b424b95f20f8c544424992b62b8c5de8a88847712b4198423387a20a620fdc53107ca136a0e6c7790f0e0dfc3c0414d84ee2e2204ac41f059d01de0c983c680e301c4112806080e3076c14b806106ba040416e8269060a0b9c04381110226087c0a48035013a08cc3c282b10ab61de4225832500e2103408b804107d6072c0fd81b103ce097403b81cd06760532038c4a707ce01c436a8767012a1a62119c0c702960bec39e87a104c21f3c109c31d0539082e06384a704de0a6c1c1820a829b08ec4dd40f5864e0172017c249005d03c65c280f1058502ce187805c80c30c1403082dd05d202cc0ea821b054e0a9407a800d06de05340b8c3c504f612820a6c061023f0dbc3bc40f5852205740a48b8903120c3c277805d077e02aa059c06105d20afc16e826903b608b40598187001a03d41fc80c70562190436a82670ecd03d600683330a5a0dbc15040b3845a052418780f501660d2423f840700b902ce05983b316e903d60a4812f045a083404e82dd04b614b43bc83bf070e085c07a800904660eec0aa8213097605c408f87a104c205341c6423b955e06fc52a40ab88f202aa0f8c457091211ea0cec041097d05e62e88930828f24ec49f83371265023603389ba80c30234030800c817309b42c882570db10186030811700821034205808d04d2057459980b9045a03440a38218829b16ec2df85650b0e0ad44aa8ae710ba2a1a0a3c363061e0b3411d805c823f1cec39782b30e8d01860468061173d03de26181da80c3023405f82e700c203dc0bc4061894e023416e81f1045a11a412981831712051c08f805d00c22df41e6851f16620d040df82f7153d0186097819d16fa0adc03083410a3d0186102814d005201820f8c2e701ef0d8c21d847e811b09a4252808d081a02e60208503099e072c1668362811b129404680b90f0901ce3c287190d561b0c389870905fa01ca05cc21b03aa052427d80cd0a0e1e0a046c363094e129410d829103aa0a94063814b03e607c42738019002a02e407b8bad011a092c27182c88a0f1c540a486b70daa05cc03386050ea11296116836303b611fc0a4818707f2145221dc43b06c50e764df839d138d121e20284d1170911661e981da82fb05f4347402f805e028a158c70d0e2e1b0c15887108897116428385ce883b07cc0f880b916d109762c8875b04ba1c321fcc295083a0c941fc81cd089507460e881da80ef1de43af87810efe01dc3ac4457890e11ea1e6c2570bba1e5a0a7c14f0ecd0996132896e83df02d40f7436f86de17ac22b89e487132cec0e9417d8dd605f437f420b940629441058afe870f2bdc594820714e50dbe500836f149d0e0e28b8383071102ce059812309490cee19d8386813b142c04e8a63079a298229ccae511ee2942213c22d084e163c1b14537852607ba0c4c0b70311144e1f48b9489b7297456581f915c5045626d811507d21602236c10701b1001e2d18007111a2afa1c0c3811491105e236853685370a6c0f842af845a0abc14743dd87ba07b420b8b728a231b144f544fb8d0e1a54344869b0a261a5a21dc82b08760aba26ec69f0d4a0dfc35141fd948a294c0fe8a7c82f31e1434c87790eb21adc0bc8786885313ec21444b9801a2e620ddc14716ce06ea0d5c231035510b6264842d08c912a623282fa888b111404044a596ea02cc1dd8346884f087c110828e870f0cdc4ff428f851e0d8a07ac30f01b603d4058821886370fbc213831b070d123e2888af287070e0c3eb87a70f8e08d435143d589820e720cec4b907ca147a020c4dd0081001618883d5033a2f1c002414f8f0612943a8411789b6053a055c4a90156045c247453196f629ca239c491043203e411942cf859e11ca295c109013d000e00181a484470d7c1118360869311fc20e852c85431e1435a877b0eea1d942be84fb05420d22187c00b061d05f60be856884f300f413c452980b2023c0184507855a27ba237c46f0807141c57b4189831213ac1a7843683130b1430484370312100a0bdc6b30e9a1dbc0bd87628a4f072c267451f94922af41008ae88a371d9c3a886b702f61e0a28bc6fb0dca1a3411a86f48a2b0b9c415450b813a0f541e88b1a87131e8c3ea87c3046a1a8215bc389056e142a288caef158a2b9c0a98a528a1f257457282e515f912b635384ac84b7096c2a5450b8db6298a256cb0d065a2c6a1c4ca7b0dae297a198cb2d162e0cc4591425f84be2bfa132c5d312c20cb44b3425b84b60cdc1c4425b895a2c52128c25b04ca09443cc450795f60cdc57144f38f4213cc1288b8f0f2d03ce079835509b6045226bc4d70f4113f6091837889e71e8413186f885e712c4179411589c613ac1cc40ef88d207cc0778114883b107405e421382922d9c109441d97ea17fa10ec41d043913be0068b67174d0d4e0fc8353040e0cac56744b983f2081c1f28ace856f0cdc1958a70840b24fc0fe892e815729ac51a8a69015629020ffc9b1040e272a037c06f03fe13ba037c2050971018615b85830b161634293806f1312262c4c78061130501be3fe806f00b628c20ffc1ff07ca2af2277c9dd07ca27fa25cc1f907ca27d224bc14b018d) (ReplayFast.packedGroup 6 0xc640b485a903ce0ccc08f402b802e06140eb8021043e00ac077814b07820ecc079847900c100ae0eb822b044a0084080808f0056029c18c8b7101cd02060578396801f0894142827d09620c1c184822b0042087c0c2808f0132049420584cb081a027426980ed001e16a404f82d503ce0424040400f82c62d7c2f9816905ae003c0ef80b7074e04b612d87b080570efc01540e784d6151413840a7814e100c07340b782ce059405b408185f602043b587750eaa1d3c0c78772816f02dc09641338e960e1436540d9884a0362096c3e709da10da094c017039612da092c46307b20c1c21640cd80ca08fc5fe81f4804300840eb80990456089410f8111030a0c1c18480cd08c60f64205842d16da11942688be710ca10f40948255014e0494383412988ee0e4c39b41258e2a04040478b71024a0964366841502a1049639e850f0ada2d5c195853f009e1122066c35f022204f406382b505da0a4c14f812101da141427980cc80ab027406580548043089413e809905260a7c0968125043e14cc09481d704560a1413e84b10526044401a810d06120d7c26684cb081a102c099824500420e643048082826704040478133027b1e143b687790f060fbc0814133813a01c402a40ed816a03b2093c1191261048611f81ee823308140fc820712a5044e08986c704c61caa089c26104da1b8a038c071097a0b94137405583c601541d4410b890e0b0a076c4e709da0a6a00dc3ff003606fc17140e7814e0a2c31f85450172039c0df8a49072a05e2073c5b5066a26ba05cc945066a2a82057c2df00da0f2a002c201000902ae27184d90919029e05c825c80fb0dec0dc84b506ed01c653c8b2d04022b5a030c0610e6d01be1f784d480c3122c383402b8e2e1b0c387870d0e021e1420a83ef02ee03b2001c26917a2000c1ec80470992131401584990926116c12182e88057000c5e88047099213341ec82dd04d211945b683bb078210e421e838b060a02bc0e781d516ba00ac239822d020202ac030847903f501862b08248808b2b841b48ade8057000c1ec846517a2011c2668305077609a41e084c9087202bc1c581cf16ba0754208843d16da0b74173828f02260444025802b16ae011403781f101721cc40df8a9f154a2a9c0a98aa0808b0974038402b8ac20332001c0450056089c0ed80030a022f4403082e9023212cc12d8229077a12da030c045005608ac11382210906000c5e882e706b61254206846d082201040e8824f00c201c403d81430216002407f407b820604cc17d40718ece0a743c14061973e061c13e82fb09a6079a022c02b044e076c001850117a201141748119096600ec03e822908ea2cec0e9840d00ed01161138bd105ce125422c840d08da0ac4020402b80062f4416e829903b6071401582e9008a040410f830500c2096c0a5807108de132c263822907720ef420881d1039e01ec251817f089901ee080807108de027413e822f049a05645af8169004607ac13c82b90b06156403d808700aa0a04033803d02fa114454e408792ee0cdc4b9407b962609da038c09d028d0186182829901ce0a6401582e9057e000c022821f060a018408b807116c2052c1df40718006010414c802b05d20afc022830500c2076c03883bb07720b6c59d83890026017410485f306dd01c614c802b05d20afc022821f060a029c030c7850ab601ea022c00300c2132c263829903b608b40a2824f005609a4205840d060a111c248823508e60c9412d402b8532076c0018bd104d20b9c038824f0996131c022812106ba044c0888087006a049c066802b05f5048614c82e7084e134c157404585ce1162015c4e903a2079a001c2dd094e0c140018221044e08ac02282e909660afc01581210592096a090c4a7014f039c0b8402b814e096c0a584b30906129c38a802b08ea12740908283039a1392090c64108f209ac59780bd81660522053c77d0eca13e403d40458006089c0ed81c5045608842418305094e027416e82e706b600ac05e8045049e09fc2698321056e0bec132831108d2048425e80c1095a17b441d84530b9a029c1f64121827a16142868121095a0cac09f8bd315290486198813f17a62a62022c2b508d22dd410e82cf056e0cdc1a98044817b02f4073c24f019b084c3e740bd817a02fc3d086bd0c461f3c26b8419026902f60a4820a80571de405e80cd04fe134c0e683210662007c52f802b1521033638a8779019a00345ba84fd056e073415040cd8ef20bec0a4830d01cd02f613d833d056e2dd42884003860a0554253809d17a209a417b82e9057e0a640ed80cd017a087c1dc817104fe0a1409084a302fe000a0b8c3bf08d20dba05ec29905ee0c142538061045a0acc13f825b09a602f423f8320819b0c1416e8785019a05c4080807b028f0b3413d8147050200f4513407b8ef61a5c03d877282e30c1425382dd00c20acc127827f04b605c42698b7c8533089414c42f785ce01c4151827f050a04842698433055d0b3e24f851e859b258c52e82ad151d09e64b18ab314ba270413c8a8e8427084c3d042c9829611bc1418b7d06450ad624b82fa85670184158c24f046905c60b882358f9e1e843e082350d3d0a96241838f07b6087415b8265095a0d4c075851e8543007c0e1825e853714dc1b64243858a090a06bc14101ad0a661518060846f))) (q (ReplayFast.packedGroup 6 0x121a008c1d700720f64161801116da042a008c19307b2140420284c50022042c0db8019044214d2041c477104a0704434407b88021092015c02b0d25009e4958a2113d601ec0138bd90a9e16240488a0e80f727c44bf81c3140a283c17282eb0b3e0714047820280eb04441a1407389ee13fc13a407182620ff2037c17302ee1ab2029cacf15b6014c2a785890122254a029cadb135a2b3c02982e512a5014e0378acf148e070c5638953148e00cc1e882b90b0a14342c585210b06159454283e3007a217410682a300a501be5238543159d018e4bb8b1505ca2caa004c00903aa01ba011ca8b144a0804540400987b2008c004840d050a09ac2018063000609ac142822b0a8a0fd439a869d011a1bba031c023000600241ec8063081a0a1413584b90a8a1cd43b5869d0dde019c061406f8046076c037802300060024151821b044e1034006807301360074378406f80461692035c7850d561c5c387870100d61a42031c0090019013623c806e80772dbc12d402383b200ea004c009004600ee00783d900360f6414a832f0459008e0ec8009800610341ec83b307620ebc03a80090616076c5e880f701160f4c031802309a6048c1be84fd0bfe138c25986af0bd1008e026825b16fa00ec011404d8ef200ec5ee8b7d0b0214b4234807109ba1af40268252807705243608322801301d40ed8bd1000610341ec83b707660ec41d7830b01ee022c21183d30012018c116807b08d200ec065407b87b20ebc03d827f0786020c0a187b10646008a041c0e508620d44096407b87b210bc20187b080c705fc251805517690026110821f0a0a01ec23f82d90eda02a4004801501f20efc06b814300c501ee10b80a300c209042ff84fc80eb000c1d880750546060c5da84c3061501d60c183d907660ec4151821b037611e40b8871480df052404d86ca80d701d420a809680cb0b9411d403b88ea052c233803b094e07ca02fc193034e06e40db80790411012616184cd00be219416184c709961334202819300ca0ed4210804905760bec03583d3060a144c1af80ba80d710140c98bad0836004c08a830280930b0c1e1860b0996131c2028865032601941da842100920aec11b801907a62eb202fc42301e2012e18381da8093067c1cc8328807f06844b2402b809a1ac2011c4a102060fdc2d98086803b15141cb81c30795001619b8004803700fc11081d90906012400d80170046102c064840d0082029c25b8117025212ac25883db03ae0074041846d023203bc1678bc501d60a940d081fc803b006c01f82210046029c024804103ae121c08b8501081a102c00b830903b2039c097818102ba020c00e846d03120a92011c01b03b2003c011826b03022d9c0eb82510a35008e024803f0442129c234815500360c1c18481d9001e075c073812f03022f0459980cd024600742018bdd16fa12542b98360803b0274047807b009602dc59882cf00b201aa00dc049007e0c1c184822103b2120c05f800f011e093c02f840b098e103426581d701da06040a084af16d62e9c0da8099015a027c070806f17ba036c01580ff05ae008c19f8475003603643d880b707b60adc11d8265003a03ac060405f849e0124183830903b202fc0078155050a06040a081d700be026418a80e1061e2eb4037801b0f721eec27b879d026a1aea05bc00f02f501be00786b1016e1d1a01fc0ed030200fc0eb81d9001e0c24066836708f201bc39b40ef84c2095c3c8406f801e1d243a386b100de169c397404b80f60e440368380807f07640078049001a06041838141001e08b404783090132027c04e80fd042a0d9416a83a700961db42a98253007e0c7a076c04901cf003c00640cd96662d9c13940c392f60dd44c2409b813604ec09b409b940226d409c8af680e7030c039813301362862039c78500e613d438c40c38d7a1cfc3a0871d0d92030c38940cb890a1ec2064c01701730aec01d40a78a02010417984b681370d14064407b94fe02e455640658996131c20583988097297451383ab1271012600780490096086c11081d706120524108836706de053a025c04b001e076404c81d7013608b41d183bb07820ecc22184a7060e0362025c049018e07640eb80828093003c0eb81d90132026c18483070096088402480cd0996131c0ad80a7043211fc275836700c9012e1838309013602640ec81d7001e023c11684830092132c26380ed0a3602741d480cb03c6012c18f803705ad012e03d8444809300d41468315050a012c024811c80cb05bc03283a70f610336007821104fa08e423f83650646053a05dc3230ef102de39784ff026902be10a80ae816b11fc07e80af819a027a054c47f08d5029e10a80b5015207b41d24083801e146a040c60b02aa0d1a032c36307e20cca030c16101f6028a021c34f07d21104240402186d60fca007c02100860444010800f02ce10aa02ac1410a55008601081d704560492015cb7d09da0b02010c00f004202640c281d70056087c184808f0212082404f809d174e09cc0a08081077e1db2015c111004308ac00784a3030a0c2404c821f001e043410481ef013e075c080808f06be00841a5812505f601543bc4021806a003c0c2804b010602ec1db83c9095219ba007c00f0042010a007c18503ae0c1c184822b0042003c04c812500562eb45c2800b00ca) (q (ReplayFast.packedGroup 6 0x54c487401184ca00444ae803f038624ea008c01112e2014c49f896d02a6259a008c0111262049c49b893309820e7a008c09d002e00442cc858d0aa2160c0cd8317059d005e2ab85650b12151c18b811b12a90046008896b019e2502008c05b05e20bbc1d083690346250a007c34b0b02004c00a80f4801b08f41e180868017000c185800500be002c1e9804a8017000c185800500be03dc001830b0602001402f800f0016087c02a8029022201441e1800d00560044598876c802300ac2018058801b018c2a283970796081c0e187148017000c18582ff001e002c002805f04d208b400684470145003600780b3001e000c1858005022e017c17f800b045a00345998219016210340338077012a0d9401d8011002e018c00e83cb040e1c5200bc76d0e6e09843cd40118a8a1ec2005c40b04d2002c02784b10079003e001830b000a017c0ed830105fe102c2068269009205240078187002201cc165808e802308b403c80b5015e0d941558778801f00d4115821f001e009c08f400f80de01d4028845f018e02343b687850112105c18d8782800b000c134802d008d000e00d8011008e001405284cd048e000c0ec853b001e120c24c8056801f00440238005014a1334123800306120764007853b002e102c26483d9045a075c21084110c120374019400380060c1c0aa801b03ae0f64052807b081e021423040038006006a02fc503044a086c11381d9081a0a8c0ea836700be01ac00e876c80bf05c41dd807080830d9c004400b844e09a402f822b00160a2424a807f0082020c258830b017a03da048c8f703860e7203fc0a308460c2a019c7b9053a1e72016c03305fe00b203cc367004d01d620481f680e3005c293405f801602e201fc03f1275015605d8055044a042408880d301aa05fc007826900f2025c07280130012129c02e809a80ab015411281090222034c06a800f017601e4004840b0006067402f80d080ab034c06a805500f202ea036c25f0a71019e1e0806680a3059402840678766024202ac10f00a901460ac80ac805304240878066804b00a41888933004a261a027c50100a101362478afc807313ac0218302806710342058269098a1324266830507a600cc03f8195013e0c0c083809901760d941d384790e6d00ce266800308b610e421e80390b7a02ec006804c805f0a9c282402d814a132403680b6805300b401480331215006610388f6800b001421f81e8800b133421f84930a0208840f9841d003200ba001c4c9098a13341ec80a700d20524001843f05f202840a68b6b03b5000e00580a7000613340a48b330062013c266801707b21314264843d06ce2dd405583570009013e26284c9014e01a426683d9009e05240188b3300ea0d5423c8737074e01c417f82d28007131426480a700d202ec211800f00060c2a05dc00f0b49029e21c83d908ca002e28084c50016133400b8051857601a2005c4cd002e131422d845d0a0202840f2828909d6028400b80ab001e06040a48bc11666002c5ee8123061201441d384df0e6d02860e2819903c1002e0058104812f04240d2405f82fe028402f4051801e025c0288b7c804f12840538027143102de1ec84c9081601c40ca409b84d2076c0f080d0800b001404d40a1800a0282057c005015d02d600280b480ab001402a40ad800a0482030c00500c102ae0028242805f00140174097800a025a054c005089d029600280aa814700141da409f800a0e62047c00508a9021e00283ac810b00141eb4083800a0e6a039c005071d01c6002822880df001414f406d800a0632034c0050145019e002809e80b31a7439a80670ddd015e57c895b15c6092c07540278672009a028c00509da067a027c1cf021500f600281b9036a117c0058019010a0312013c337004d00c618480028037001400d402b82261c3c3b182670da500860158736800b001401e8021006202943fc87f502d6057c14b808717be200440e81bf07bd001601e8021006202940b5815f052e21843fc8805010e2f5c5ef8801097620740df8005102d00f63f88021814a00a4297829505222f9c01081dd0352209441f8843105a0b9410082ad179e1652010cbe70a5e02940188295052200f45e8808f001e2f34010403d90f22fcc5e8852f09c2057c14b859f00da0b7417088ab11c60c1c0d9403190ca015c297803d014a00a45f382a909e205b4143829100e6020c02887ef118a22ac43c805906e606b42a3854f038e062c29280d1011e00c4027806902e6038c038405190ca01cc04180570a5e00f4052802917ce0aa4278816d050e0a4417280a90fc221ac434805901a2023c0078051032200841b885190a3a071c0e485650316148c214885d01d201a42ef806f0262055a054c52f05ca0f8c01e8291046501ce02b852f007a02940ee81a9104a20fc421882d05ca2fcc189405790ca206c052852f05260a1c14a8beb10121fe43ed8801037a2f642a3854d0ab215c402b88610fe2201402c81f9046206ac38d81af0392083c1fd872700e62e4202bc7f9101221944008be700ae1fd42948bd0810702a40414021807a00a41e783e305ca0082054c1c308ed029e25083e106722ca204dc2c5032900e62668038813310145c0409796860b42048c3c907b9023600b81b080232194008801a810f10144328358807321941c5843f039e) (ReplayFast.packedGroup 4 0xc4001830b000a09a40058001044e086c003800d00120a9c15180a9001e096c23c873c801f010c01c83a702ca057439b808102ea11c2006c225044e0d9a003c001044a089c005804105850006001800b094e0554185800505ea076c07b81c508460f4c1618009001e003419f834d0022001c0348061047a000415b87790f620b3c0fe82e5024d001e24d802e8003009400082cf0e2a001c00b801d0031004603e812b06f1001e132895512ce2594260809080030274012801304ca004447b82bd00020464284821d0b06001c4ac4013802e007c3b6806511ed0036001800b02aa129c18580f703b60f4c1618009001e108c04581c5004a001417a82230b02003401b8013002a017403e81f3045e004400b8019003600740e6801f832e044401081c3009a0bac011401d859e1c540e180450f01006e04e82b70036296452d80df1479006e15e85830aca158c00d8a7d148a07f40498a6e8037241c172842f1449006610e871500da070c5148a5f05d629e200bc019002e10d44e1801f058e275a00cc985130e00644c84017802e271c4d782cf137e0cb41ea401780360cac00b81ff11ed006e4d989cf00330b94217401782a60cac0298019134d004601280111232245c48e890b1226)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15310 : (runProg 6 (evenMask 217) (s15310,get4 s15310 0) p15310).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h44 h48 h84 h86 h88 h90 h92 h102 h104 h106 h112 h118
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u82 := (R u92 (R u88 (R u84 Z1007 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1013 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u101 := (R u118 (R u104 (R u102 Z1953 102) 104) 118)
  have u98 := (R u118 (R u104 (R u102 Z1962 102) 104) 118)
  have u110 := (R u118 (R u104 (R u102 Z1964 102) 104) 118)
  have u70 := (R u118 (R u104 (R u102 Z1966 102) 104) 118)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u120 := (R u118 (R u104 (R u88 Z2901 88) 104) 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s15310 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5970 u68 68),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1297,(R Z7123 u44 44),Z1297,Z1297⟩,(R u118 (R u113 Z2727 113) 118),Z3876⟩,⟨⟨(R u15 Z320 15),(R Z6244 u83 83),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1550 u86 86),(R Z7321 u83 83),(R Z1550 u86 86),(R Z1550 u86 86)⟩,Z3068,(R (R Z4716 u48 48) u112 112)⟩,⟨⟨Z565,(R Z6688 u44 44),Z565,Z565⟩,⟨(R u104 Z2010 104),(R Z7731 u116 116),(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u127 Z3291 127),(R (R Z5313 u86 86) u90 90)⟩,⟨⟨(R u79 Z786 79),(R (R (R Z6901 u70 70) u82 82) u83 83),(R u79 Z786 79),(R u79 Z786 79)⟩,Z2355,Z3620,(R (R (R Z5577 u48 48) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z6030 u70 70),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z7171 u116 116),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,(R u127 Z2850 127),Z4042⟩,⟨⟨(R u1 Z411 1),(R Z6310 u98 98),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1631 u24 24) u28 28),(R Z7434 u98 98),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,(R u63 Z3128 63),(R Z4888 u106 106)⟩,⟨⟨(R u79 Z647 79),(R (R Z6730 u68 68) u70 70),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z2130 u106 106),(R Z7836 u44 44),(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3359,(R Z5353 u86 86)⟩,⟨⟨Z935,(R (R Z6941 u44 44) u70 70),Z935,Z935⟩,(R u49 Z2514 49),Z3688,(R (R (R Z5734 u48 48) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z6092 u70 70) u116 116),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1491,(R (R Z7222 u44 44) u82 82),Z1491,Z1491⟩,(R u113 Z2952 113),(R Z4308 u86 86)⟩,⟨⟨Z462,(R Z6514 u44 44),Z462,Z462⟩,⟨Z1770,(R Z7583 u44 44),Z1770,Z1770⟩,Z3196,(R (R Z5053 u48 48) u112 112)⟩,⟨⟨Z703,(R (R (R Z6771 u68 68) u83 83) u101 101),Z703,Z703⟩,Z2203,Z3463,(R (R Z5402 u86 86) u106 106)⟩,⟨⟨Z1084,(R (R (R Z6996 u44 44) u70 70) u98 98),Z1084,Z1084⟩,(R u113 Z2534 113),Z3756,(R (R (R Z5819 u48 48) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z6166,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1511,(R (R (R Z7254 u82 82) u98 98) u116 116),Z1511,Z1511⟩,(R Z3013 u90 90),(R (R Z4540 u48 48) u112 112)⟩,⟨⟨Z512,Z6580,Z512,Z512⟩,⟨Z1822,(R Z7691 u98 98),Z1822,Z1822⟩,(R u127 Z3252 127),Z5136⟩,⟨⟨(R u79 Z746 79),(R (R Z6842 u68 68) u98 98),(R u79 Z746 79),(R u79 Z746 79)⟩,(R (R Z2290 u106 106) u112 112),Z3538,(R (R Z5529 u90 90) u120 120)⟩,⟨⟨Z1238,(R Z7044 u82 82),Z1238,Z1238⟩,(R u49 Z2597 49),Z3832,(R Z5887 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5986 u68 68),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1307,(R (R Z7132 u44 44) u98 98),Z1307,Z1307⟩,(R u113 Z2744 113),Z3884⟩,⟨⟨(R u79 Z344 79),(R Z6260 u83 83),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z7348 u44 44) u83 83),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R Z3092 u44 44),(R Z4754 u90 90)⟩,⟨⟨(R u92 Z594 92),(R Z6708 u116 116),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u104 (R u102 Z2069 102) 104),(R (R Z7754 u44 44) u98 98),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,Z3318,(R (R Z5327 u86 86) u90 90)⟩,⟨⟨Z811,(R (R (R Z6909 u70 70) u82 82) u101 101),Z811,Z811⟩,(R (R Z2370 u38 38) u48 48),Z3639,(R (R (R Z5634 u48 48) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z6040 u70 70) u83 83),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u92 Z1439 92),(R (R (R Z7184 u82 82) u83 83) u110 110),(R u92 Z1439 92),(R u92 Z1439 92)⟩,(R (R (R Z2883 u24 24) u40 40) u54 54),(R (R Z4108 u48 48) u112 112)⟩,⟨⟨(R u1 Z424 1),(R Z6336 u110 110),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7439 u44 44),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u63 Z3140 63),(R (R Z4917 u48 48) u112 112)⟩,⟨⟨(R u79 Z658 79),(R Z6742 u68 68),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z2135,(R (R Z7845 u44 44) u110 110),Z2135,Z2135⟩,Z3397,(R Z5361 u86 86)⟩,⟨⟨Z1037,(R (R Z6966 u44 44) u70 70),Z1037,Z1037⟩,(R u49 Z2518 49),Z3703,(R (R (R Z5747 u48 48) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6108 u83 83),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1496,(R (R Z7238 u82 82) u98 98),Z1496,Z1496⟩,(R u113 Z2958 113),(R (R Z4396 u90 90) u106 106)⟩,⟨⟨Z478,(R Z6536 u98 98),Z478,Z478⟩,⟨Z1796,(R Z7588 u98 98),Z1796,Z1796⟩,(R u118 Z3214 118),(R (R Z5081 u86 86) u106 106)⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R Z6784 u68 68),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,(R Z2214 u44 44),Z3489,(R (R (R Z5413 u48 48) u86 86) u112 112)⟩,⟨⟨Z1142,(R (R Z7006 u70 70) u116 116),Z1142,Z1142⟩,(R u113 Z2538 113),Z3773,(R (R (R Z5839 u48 48) u106 106) u112 112)⟩⟩,⟨⟨⟨Z268,(R Z6174 u82 82),Z268,Z268⟩,⟨Z1515,(R (R (R Z7267 u44 44) u82 82) u101 101),Z1515,Z1515⟩,(R (R Z3017 u90 90) u106 106),(R Z4650 u106 106)⟩,⟨⟨(R u15 Z524 15),(R (R Z6616 u101 101) u110 110),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R (R Z1868 u68 68) u98 98) u116 116),(R Z7696 u98 98),(R (R (R Z1868 u68 68) u98 98) u116 116),(R (R (R Z1868 u68 68) u98 98) u116 116)⟩,(R u127 Z3256 127),(R Z5145 u120 120)⟩,⟨⟨(R u79 Z750 79),(R (R Z6851 u44 44) u68 68),(R u79 Z750 79),(R u79 Z750 79)⟩,Z2300,Z3579,(R (R Z5539 u90 90) u120 120)⟩,⟨⟨Z1259,(R (R Z7050 u82 82) u116 116),Z1259,Z1259⟩,(R u113 Z2634 113),Z3848,Z5930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z6000 u68 68) u101 101),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1364 u28 28),Z7144,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2806,(R Z3986 u86 86)⟩,⟨⟨Z354,(R (R Z6274 u44 44) u83 83),Z354,Z354⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z7358 u83 83) u98 98) u110 110),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R (R Z3097 u28 28) u44 44),(R (R Z4785 u86 86) u90 90)⟩,⟨⟨(R u92 Z607 92),(R (R Z6720 u68 68) u70 70),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z2090,(R (R (R Z7759 u44 44) u98 98) u110 110),Z2090,Z2090⟩,Z3324,(R (R Z5332 u86 86) u90 90)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z6914 u70 70) u82 82) u116 116),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u63 (R u15 Z2417 15) 63),Z3661,(R (R Z5659 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z6062 u70 70) u98 98),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1452,(R (R Z7194 u82 82) u101 101),Z1452,Z1452⟩,(R u49 Z2920 49),(R Z4262 u86 86)⟩,⟨⟨(R u65 Z440 65),(R Z6420 u101 101),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7444 u98 98),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u127 Z3154 127),(R (R (R Z4948 u48 48) u86 86) u112 112)⟩,⟨⟨Z679,(R (R Z6753 u68 68) u82 82),Z679,Z679⟩,Z2144,Z3420,(R Z5371 u86 86)⟩,⟨⟨Z1063,(R (R Z6984 u70 70) u101 101),Z1063,Z1063⟩,(R u113 Z2526 113),Z3722,(R (R (R Z5770 u48 48) u106 106) u112 112)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z6140 u101 101),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1501,(R (R Z7244 u82 82) u110 110),Z1501,Z1501⟩,Z2981,(R Z4420 u90 90)⟩,⟨⟨Z485,(R Z6548 u98 98),Z485,Z485⟩,⟨Z1809,Z7604,Z1809,Z1809⟩,(R u63 Z3233 63),(R Z5104 u90 90)⟩,⟨⟨(R u15 Z728 15),(R (R Z6814 u68 68) u110 110),(R u15 Z728 15),(R u15 Z728 15)⟩,Z2230,Z3496,(R (R (R Z5427 u48 48) u90 90) u112 112)⟩,⟨⟨(R u88 Z1165 88),(R (R (R Z7027 u44 44) u70 70) u110 110),(R u88 Z1165 88),(R u88 Z1165 88)⟩,(R u49 Z2545 49),Z3799,(R (R (R Z5848 u48 48) u106 106) u112 112)⟩⟩,⟨⟨⟨Z300,(R (R Z6204 u82 82) u101 101),Z300,Z300⟩,⟨Z1519,(R Z7282 u82 82),Z1519,Z1519⟩,(R u127 Z3045 127),(R (R (R Z4660 u48 48) u106 106) u112 112)⟩,⟨⟨(R u79 Z543 79),(R Z6656 u44 44),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1894 u38 38),(R Z7719 u110 110),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u127 Z3261 127),(R (R Z5153 u48 48) u112 112)⟩,⟨⟨Z758,(R Z6873 u68 68),Z758,Z758⟩,Z2304,Z3602,(R Z5550 u90 90)⟩,⟨⟨(R Z1283 u90 90),(R Z7067 u83 83),(R Z1283 u90 90),(R Z1283 u90 90)⟩,(R Z2670 u20 20),Z3860,(R (R Z5954 u68 68) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6016 u68 68) u110 110),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1393 u83 83),(R (R Z7163 u44 44) u110 110),(R Z1393 u83 83),(R Z1393 u83 83)⟩,(R u63 Z2826 63),Z4030⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z6284 u83 83) u116 116),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1606,(R (R Z7366 u83 83) u110 110),Z1606,Z1606⟩,(R u92 Z3113 92),(R (R (R Z4822 u48 48) u90 90) u112 112)⟩,⟨⟨(R u15 Z622 15),(R (R Z6725 u68 68) u70 70),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2104,(R (R Z7765 u98 98) u110 110),Z2104,Z2104⟩,Z3351,(R (R Z5339 u86 86) u90 90)⟩,⟨⟨(R Z887 u20 20),(R Z6935 u70 70),(R Z887 u20 20),(R Z887 u20 20)⟩,(R u127 (R u79 Z2446 79) 127),Z3670,(R (R Z5704 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z6084 u44 44) u70 70),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1479,(R Z7201 u82 82),Z1479,Z1479⟩,(R u113 Z2940 113),(R (R (R Z4298 u48 48) u86 86) u112 112)⟩,⟨⟨(R u65 Z449 65),Z6448,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1735 u38 38),(R (R Z7479 u44 44) u110 110),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z3175,(R (R Z5008 u48 48) u112 112)⟩,⟨⟨Z689,(R (R (R Z6759 u44 44) u68 68) u82 82),Z689,Z689⟩,Z2154,Z3437,(R Z5381 u86 86)⟩,⟨⟨(R Z1074 u86 86),(R (R Z6989 u70 70) u116 116),(R Z1074 u86 86),(R Z1074 u86 86)⟩,(R u113 Z2530 113),Z3741,(R (R (R Z5783 u48 48) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z6152 u44 44),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1506,(R (R (R Z7249 u82 82) u98 98) u101 101),Z1506,Z1506⟩,Z2990,(R Z4458 u120 120)⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R (R Z6560 u98 98) u116 116),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1815,(R Z7629 u110 110),Z1815,Z1815⟩,(R u127 Z3248 127),Z5127⟩,⟨⟨(R u79 Z742 79),(R Z6833 u68 68),(R u79 Z742 79),(R u79 Z742 79)⟩,Z2241,Z3517,(R (R (R Z5517 u48 48) u90 90) u112 112)⟩,⟨⟨(R u88 (R u84 Z1225 84) 88),(R (R Z7033 u70 70) u110 110),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,(R u118 (R u113 Z2572 113) 118),Z3828,(R (R (R Z5870 u48 48) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u15 Z314 15),(R (R Z6222 u82 82) u116 116),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1530,(R (R (R Z7287 u82 82) u110 110) u116 116),Z1530,Z1530⟩,(R u127 Z3057 127),(R (R Z4694 u48 48) u112 112)⟩,⟨⟨(R u79 Z555 79),Z6672,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1990,(R (R Z7724 u44 44) u116 116),Z1990,Z1990⟩,(R u63 Z3268 63),(R (R (R Z5174 u48 48) u106 106) u112 112)⟩,⟨⟨(R u15 Z763 15),(R (R Z6880 u68 68) u110 110),(R u15 Z763 15),(R u15 Z763 15)⟩,(R (R Z2343 u101 101) u110 110),Z3616,(R (R (R (R Z5568 u48 48) u90 90) u106 106) u112 112)⟩,⟨⟨Z1293,(R Z7102 u44 44),Z1293,Z1293⟩,(R u49 Z2717 49),Z3866,(R (R Z5962 u68 68) u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5972 u68 68),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1298,(R Z7124 u110 110),Z1298,Z1298⟩,(R u118 (R u113 Z2731 113) 118),Z3880⟩,⟨⟨(R u79 Z331 79),(R Z6252 u83 83),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z7322 u83 83) u98 98),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,Z3071,(R (R Z4720 u48 48) u112 112)⟩,⟨⟨Z567,(R (R Z6692 u110 110) u116 116),Z567,Z567⟩,⟨(R Z2029 u101 101),(R (R Z7736 u44 44) u98 98),(R Z2029 u101 101),(R Z2029 u101 101)⟩,(R u127 Z3294 127),(R Z5314 u86 86)⟩,⟨⟨(R u79 Z787 79),(R (R Z6902 u70 70) u82 82),(R u79 Z787 79),(R u79 Z787 79)⟩,Z2358,Z3632,(R (R (R (R Z5581 u48 48) u90 90) u112 112) u120 120)⟩⟩,⟨⟨⟨Z35,(R Z6032 u70 70),Z35,Z35⟩,⟨(R u92 Z1430 92),(R (R Z7173 u82 82) u83 83),(R u92 Z1430 92),(R u92 Z1430 92)⟩,(R u127 Z2852 127),(R Z4058 u86 86)⟩,⟨⟨(R u1 Z414 1),(R Z6312 u98 98),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 (R u88 Z1643 88) 92),Z7435,(R u92 (R u88 Z1643 88) 92),(R u92 (R u88 Z1643 88) 92)⟩,(R u63 Z3137 63),(R (R Z4894 u48 48) u112 112)⟩,⟨⟨(R u79 Z648 79),(R (R Z6731 u68 68) u82 82),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z2131 u106 106),(R (R Z7837 u110 110) u116 116),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3375,(R (R Z5356 u86 86) u106 106)⟩,⟨⟨(R Z940 u20 20),(R (R Z6942 u70 70) u110 110),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u49 Z2515 49),Z3697,(R Z5737 u106 106)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z6098 u70 70),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1493,(R (R Z7223 u82 82) u110 110),Z1493,Z1493⟩,(R u113 Z2953 113),(R (R Z4354 u48 48) u112 112)⟩,⟨⟨Z471,(R Z6520 u110 110),Z471,Z471⟩,⟨Z1783,(R Z7584 u110 110),Z1783,Z1783⟩,Z3200,(R (R Z5074 u86 86) u90 90)⟩,⟨⟨Z709,(R (R Z6773 u68 68) u83 83),Z709,Z709⟩,Z2204,Z3465,(R (R (R Z5404 u48 48) u86 86) u112 112)⟩,⟨⟨Z1093,(R (R (R Z6997 u70 70) u98 98) u110 110),Z1093,Z1093⟩,(R u113 Z2535 113),Z3763,(R Z5822 u106 106)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6168,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1512,(R (R Z7256 u82 82) u98 98),Z1512,Z1512⟩,(R (R Z3014 u90 90) u106 106),(R (R Z4576 u48 48) u112 112)⟩,⟨⟨(R u15 Z513 15),(R Z6590 u116 116),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1828,(R (R Z7692 u44 44) u98 98),Z1828,Z1828⟩,(R u127 Z3253 127),Z5138⟩,⟨⟨(R u79 Z747 79),(R (R (R Z6843 u44 44) u68 68) u98 98),(R u79 Z747 79),(R u79 Z747 79)⟩,(R (R Z2291 u106 106) u112 112),Z3553,(R Z5532 u90 90)⟩,⟨⟨Z1241,(R Z7047 u82 82),Z1241,Z1241⟩,(R u49 Z2598 49),Z3842,(R Z5890 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5988 u68 68),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1308,(R (R Z7133 u98 98) u110 110),Z1308,Z1308⟩,(R u118 (R u102 Z2787 102) 118),Z3885⟩,⟨⟨(R u79 Z346 79),(R (R Z6264 u83 83) u101 101),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7352 u83 83),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R (R Z3094 u28 28) u44 44),Z4757⟩,⟨⟨Z595,(R (R (R Z6714 u68 68) u70 70) u82 82),Z595,Z595⟩,⟨(R (R (R u104 Z2081 104) u112 112) u120 120),(R (R Z7755 u98 98) u110 110),(R (R (R u104 Z2081 104) u112 112) u120 120),(R (R (R u104 Z2081 104) u112 112) u120 120)⟩,Z3319,(R (R Z5328 u86 86) u90 90)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z6911 u70 70) u82 82),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R Z2373 u38 38),Z3641,(R (R Z5639 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6042 u70 70),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z7189 u82 82),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,(R (R Z2884 u24 24) u40 40),(R (R Z4174 u48 48) u112 112)⟩,⟨⟨(R u1 Z426 1),(R Z6338 u116 116),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7440 u110 110),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z3151 127),(R (R Z4938 u86 86) u90 90)⟩,⟨⟨(R u79 Z659 79),(R Z6747 u68 68),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2141,(R (R Z7847 u44 44) u116 116),Z2141,Z2141⟩,Z3399,(R Z5363 u86 86)⟩,⟨⟨Z1044,(R (R Z6967 u70 70) u110 110),Z1044,Z1044⟩,(R u49 Z2520 49),Z3716,(R (R Z5749 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z6120,(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1497,(R (R Z7240 u82 82) u101 101),Z1497,Z1497⟩,Z2965,(R Z4402 u90 90)⟩,⟨⟨Z481,(R (R Z6538 u98 98) u101 101),Z481,Z481⟩,⟨Z1797,(R (R Z7592 u44 44) u98 98),Z1797,Z1797⟩,(R u118 Z3218 118),(R (R (R Z5084 u48 48) u86 86) u112 112)⟩,⟨⟨(R (R Z723 u70 70) u110 110),(R (R Z6788 u44 44) u68 68),(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,Z2217,Z3491,(R (R (R Z5414 u48 48) u86 86) u112 112)⟩,⟨⟨(R Z1153 u24 24),(R (R Z7015 u70 70) u101 101),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u113 Z2540 113),Z3774,(R (R (R Z5843 u48 48) u106 106) u112 112)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z6190 u82 82),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1516,(R (R Z7278 u44 44) u82 82),Z1516,Z1516⟩,(R u63 Z3024 63),(R Z4652 u106 106)⟩,⟨⟨(R u15 Z525 15),(R (R Z6620 u101 101) u116 116),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1885,(R Z7702 u116 116),Z1885,Z1885⟩,(R u127 Z3257 127),Z5146⟩,⟨⟨(R u79 Z752 79),(R (R (R Z6860 u68 68) u101 101) u116 116),(R u79 Z752 79),(R u79 Z752 79)⟩,Z2301,Z3589,(R (R Z5544 u90 90) u106 106)⟩,⟨⟨Z1260,(R Z7052 u82 82),Z1260,Z1260⟩,(R (R Z2645 u83 83) u116 116),Z3849,(R Z5934 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6008 u68 68),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1366 u28 28),(R Z7158 u44 44),(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R u63 Z2814 63),(R Z3994 u90 90)⟩,⟨⟨Z364,(R (R Z6276 u44 44) u83 83),Z364,Z364⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z7361 u83 83) u98 98),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u92 Z3101 92),(R (R (R Z4795 u48 48) u86 86) u112 112)⟩,⟨⟨(R u92 Z610 92),(R (R (R Z6721 u68 68) u70 70) u98 98),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z2095,(R (R (R Z7760 u44 44) u98 98) u116 116),Z2095,Z2095⟩,Z3325,(R (R (R Z5333 u86 86) u90 90) u106 106)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z6916 u70 70) u82 82),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R u63 (R u15 Z2420 15) 63),Z3665,(R Z5660 u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z6064 u70 70) u98 98),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1470,(R Z7196 u82 82),Z1470,Z1470⟩,(R u49 Z2921 49),(R Z4263 u86 86)⟩,⟨⟨(R u65 Z441 65),(R Z6430 u44 44),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7448 u44 44) u98 98),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u127 Z3162 127),(R Z4969 u90 90)⟩,⟨⟨Z680,(R (R (R Z6754 u68 68) u82 82) u98 98),Z680,Z680⟩,Z2145,Z3432,(R Z5372 u86 86)⟩,⟨⟨(R Z1070 u86 86),(R Z6986 u70 70),(R Z1070 u86 86),(R Z1070 u86 86)⟩,(R u113 Z2527 113),Z3724,(R Z5772 u106 106)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z6146,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1502,(R (R Z7245 u82 82) u116 116),Z1502,Z1502⟩,Z2984,(R Z4444 u106 106)⟩,⟨⟨Z486,(R (R Z6552 u44 44) u98 98),Z486,Z486⟩,⟨Z1812,Z7622,Z1812,Z1812⟩,(R u63 Z3234 63),(R Z5105 u90 90)⟩,⟨⟨(R u15 Z731 15),(R Z6817 u68 68),(R u15 Z731 15),(R u15 Z731 15)⟩,Z2237,Z3498,(R (R (R Z5490 u48 48) u106 106) u112 112)⟩,⟨⟨(R Z1181 u83 83),(R (R (R Z7028 u44 44) u70 70) u116 116),(R Z1181 u83 83),(R Z1181 u83 83)⟩,(R u49 Z2549 49),Z3808,(R (R (R Z5849 u48 48) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u15 Z302 15),(R Z6212 u82 82),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1520,(R (R (R Z7283 u44 44) u82 82) u110 110),Z1520,Z1520⟩,(R u127 Z3049 127),(R Z4668 u106 106)⟩,⟨⟨(R u79 Z545 79),(R Z6660 u110 110),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1896 u38 38),(R Z7720 u116 116),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u127 Z3263 127),Z5156⟩,⟨⟨(R u15 Z759 15),(R (R (R Z6874 u44 44) u68 68) u110 110),(R u15 Z759 15),(R u15 Z759 15)⟩,Z2318,Z3613,(R (R Z5559 u90 90) u106 106)⟩,⟨⟨(R Z1285 u90 90),Z7096,(R Z1285 u90 90),(R Z1285 u90 90)⟩,(R Z2671 u20 20),Z3861,(R (R Z5956 u68 68) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z6018 u68 68) u116 116),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z7166 u44 44),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,(R u127 Z2846 127),(R (R Z4034 u48 48) u112 112)⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z6290 u83 83),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R (R Z1627 u24 24) u28 28),(R Z7387 u83 83),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,(R u92 Z3116 92),(R Z4825 u90 90)⟩,⟨⟨(R u15 Z634 15),(R (R (R Z6726 u44 44) u68 68) u70 70),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2107,(R (R Z7767 u98 98) u116 116),Z2107,Z2107⟩,Z3352,(R Z5340 u86 86)⟩,⟨⟨(R Z888 u20 20),(R (R Z6936 u70 70) u98 98),(R Z888 u20 20),(R Z888 u20 20)⟩,(R u127 (R u79 Z2447 79) 127),Z3680,(R Z5710 u106 106)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z6086 u70 70) u110 110),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1481,(R Z7216 u82 82),Z1481,Z1481⟩,(R u113 Z2943 113),(R (R (R Z4300 u48 48) u86 86) u112 112)⟩,⟨⟨(R u65 Z450 65),(R Z6496 u98 98),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1736,(R (R Z7480 u44 44) u116 116),Z1736,Z1736⟩,Z3177,(R (R Z5017 u48 48) u112 112)⟩,⟨⟨Z690,(R (R (R Z6760 u68 68) u82 82) u110 110),Z690,Z690⟩,Z2155,Z3439,(R (R (R Z5393 u48 48) u86 86) u112 112)⟩,⟨⟨Z1075,(R Z6991 u70 70),Z1075,Z1075⟩,(R u113 Z2531 113),Z3742,(R (R Z5785 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z6156 u110 110),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1507,(R (R Z7251 u82 82) u98 98),Z1507,Z1507⟩,Z2992,(R (R Z4498 u48 48) u112 112)⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z6566 u98 98),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1817,(R Z7631 u116 116),Z1817,Z1817⟩,(R u127 Z3249 127),Z5128⟩,⟨⟨(R u79 Z743 79),(R (R Z6834 u44 44) u68 68),(R u79 Z743 79),(R u79 Z743 79)⟩,Z2276,Z3519,(R Z5521 u90 90)⟩,⟨⟨(R (R u88 (R Z1232 u86 86) 88) u120 120),(R Z7040 u82 82),(R (R u88 (R Z1232 u86 86) 88) u120 120),(R (R u88 (R Z1232 u86 86) 88) u120 120)⟩,Z2594,Z3829,(R Z5875 u68 68)⟩⟩,⟨⟨⟨(R u15 Z315 15),(R (R Z6224 u82 82) u116 116),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1536,(R (R Z7289 u82 82) u110 110),Z1536,Z1536⟩,(R u127 Z3061 127),(R (R Z4696 u48 48) u112 112)⟩,⟨⟨(R u79 Z556 79),(R (R Z6674 u44 44) u110 110),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z2001 u40 40),(R Z7726 u44 44),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u63 Z3269 63),(R (R Z5175 u106 106) u120 120)⟩,⟨⟨(R u15 Z764 15),(R Z6890 u70 70),(R u15 Z764 15),(R u15 Z764 15)⟩,(R Z2344 u110 110),Z3617,(R (R (R Z5569 u90 90) u106 106) u120 120)⟩,⟨⟨Z1294,(R Z7104 u116 116),Z1294,Z1294⟩,(R u49 Z2718 49),Z3868,(R (R Z5964 u68 68) u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5978 u68 68),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1305,Z7127,Z1305,Z1305⟩,(R u118 (R u113 Z2733 113) 118),Z3881⟩,⟨⟨(R u79 Z340 79),(R (R Z6254 u83 83) u98 98),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z7331 u83 83),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,Z3073,Z4732⟩,⟨⟨Z576,(R Z6700 u110 110),Z576,Z576⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z7740 u98 98),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,(R (R Z3316 u112 112) u120 120),(R Z5315 u86 86)⟩,⟨⟨(R u79 Z789 79),(R (R Z6906 u70 70) u82 82),(R u79 Z789 79),(R u79 Z789 79)⟩,Z2367,Z3633,(R (R (R Z5582 u48 48) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z6034 u70 70) u82 82),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R (R Z7177 u82 82) u83 83),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,(R Z2855 u120 120),(R Z4060 u86 86)⟩,⟨⟨(R u1 Z415 1),Z6328,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u92 (R u88 Z1649 88) 92),(R Z7436 u101 101),(R u92 (R u88 Z1649 88) 92),(R u92 (R u88 Z1649 88) 92)⟩,(R u63 Z3138 63),(R (R Z4900 u48 48) u112 112)⟩,⟨⟨(R u79 Z656 79),(R Z6735 u68 68),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z2133 u106 106),(R Z7839 u110 110),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3378,(R (R (R Z5359 u48 48) u86 86) u112 112)⟩,⟨⟨(R Z941 u20 20),(R Z6945 u70 70),(R Z941 u20 20),(R Z941 u20 20)⟩,(R u49 Z2516 49),Z3699,(R (R Z5739 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6104 u82 82),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1494,(R (R Z7224 u82 82) u116 116),Z1494,Z1494⟩,(R u113 Z2955 113),(R (R Z4356 u48 48) u112 112)⟩,⟨⟨Z472,(R Z6522 u116 116),Z472,Z472⟩,⟨Z1788,(R Z7585 u116 116),Z1788,Z1788⟩,(R u118 Z3208 118),(R Z5077 u86 86)⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R Z6782 u68 68),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,(R Z2210 u44 44),Z3467,(R (R (R Z5408 u48 48) u86 86) u112 112)⟩,⟨⟨Z1129,(R (R (R Z6998 u70 70) u98 98) u116 116),Z1129,Z1129⟩,(R u113 Z2536 113),Z3765,(R (R Z5824 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z6170 u82 82) u83 83),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1513,(R (R Z7262 u82 82) u116 116),Z1513,Z1513⟩,(R (R Z3015 u90 90) u106 106),(R (R Z4634 u48 48) u112 112)⟩,⟨⟨(R u15 Z518 15),(R Z6608 u101 101),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1834,(R (R Z7693 u98 98) u110 110),Z1834,Z1834⟩,(R u127 Z3254 127),(R Z5141 u106 106)⟩,⟨⟨(R u79 Z748 79),(R (R (R Z6844 u68 68) u98 98) u110 110),(R u79 Z748 79),(R u79 Z748 79)⟩,(R Z2293 u112 112),Z3557,(R (R Z5535 u90 90) u106 106)⟩,⟨⟨Z1247,(R (R Z7048 u44 44) u82 82),Z1247,Z1247⟩,(R u49 Z2610 49),Z3843,(R Z5914 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5990 u68 68) u98 98),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1341,(R (R Z7134 u98 98) u116 116),Z1341,Z1341⟩,(R u118 (R u102 Z2796 102) 118),Z3886⟩,⟨⟨Z349,(R Z6270 u83 83),Z349,Z349⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7356 u83 83) u98 98),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R (R Z3095 u28 28) u44 44),(R Z4761 u106 106)⟩,⟨⟨(R u92 Z601 92),(R (R Z6716 u68 68) u70 70),(R u92 Z601 92),(R u92 Z601 92)⟩,⟨Z2083,(R (R Z7756 u98 98) u116 116),Z2083,Z2083⟩,Z3320,(R (R Z5329 u86 86) u90 90)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z6912 u44 44) u70 70) u82 82),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R (R Z2374 u38 38) u48 48),Z3642,Z5653⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6050 u70 70),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u92 (R Z1443 u90 90) 92),(R Z7191 u82 82),(R u92 (R Z1443 u90 90) 92),(R u92 (R Z1443 u90 90) 92)⟩,(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R Z4176 u48 48) u112 112)⟩,⟨⟨(R u65 Z434 65),(R Z6410 u98 98),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7441 u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z3152 127),(R Z4941 u86 86)⟩,⟨⟨(R u79 Z660 79),(R (R Z6749 u68 68) u82 82),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2142,(R (R Z7850 u110 110) u116 116),Z2142,Z2142⟩,Z3417,(R (R Z5366 u86 86) u106 106)⟩,⟨⟨Z1046,(R Z6970 u70 70),Z1046,Z1046⟩,(R u49 Z2524 49),Z3718,Z5763⟩⟩,⟨⟨⟨Z159,(R Z6130 u98 98),Z159,Z159⟩,⟨Z1499,(R Z7242 u82 82),Z1499,Z1499⟩,Z2977,(R (R (R Z4408 u48 48) u90 90) u112 112)⟩,⟨⟨Z483,(R (R Z6540 u98 98) u101 101),Z483,Z483⟩,⟨Z1799,(R (R Z7593 u98 98) u110 110),Z1799,Z1799⟩,(R u118 Z3221 118),(R Z5086 u86 86)⟩,⟨⟨(R u15 Z726 15),(R (R Z6790 u68 68) u116 116),(R u15 Z726 15),(R u15 Z726 15)⟩,Z2223,Z3493,(R Z5421 u90 90)⟩,⟨⟨(R u88 Z1158 88),(R (R Z7023 u70 70) u110 110),(R u88 Z1158 88),(R u88 Z1158 88)⟩,(R u49 Z2543 49),Z3793,(R Z5845 u106 106)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R Z6194 u82 82) u98 98),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1517,(R (R Z7279 u82 82) u110 110),Z1517,Z1517⟩,(R u63 Z3025 63),(R (R (R Z4657 u48 48) u106 106) u112 112)⟩,⟨⟨(R u15 Z531 15),(R Z6628 u101 101),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1887,Z7704,Z1887,Z1887⟩,(R u127 Z3258 127),Z5147⟩,⟨⟨(R u79 Z754 79),(R (R Z6862 u68 68) u101 101),(R u79 Z754 79),(R u79 Z754 79)⟩,Z2302,Z3591,(R (R (R Z5547 u48 48) u90 90) u112 112)⟩,⟨⟨Z1274,(R (R Z7058 u83 83) u98 98),Z1274,Z1274⟩,Z2655,Z3854,(R Z5942 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6012 u44 44) u68 68),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u92 Z1370 92),(R Z7159 u110 110),(R u92 Z1370 92),(R u92 Z1370 92)⟩,(R u63 Z2815 63),Z3998⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z6280 u83 83) u110 110),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7364 u83 83),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u92 Z3107 92),(R Z4813 u90 90)⟩,⟨⟨(R Z613 u68 68),(R (R Z6722 u68 68) u70 70),(R Z613 u68 68),(R Z613 u68 68)⟩,⟨Z2096,(R (R Z7762 u44 44) u98 98),Z2096,Z2096⟩,Z3326,(R (R (R (R Z5336 u48 48) u86 86) u90 90) u112 112)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z6917 u70 70) u83 83),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R u63 (R u15 Z2421 15) 63),Z3666,Z5661⟩⟩,⟨⟨⟨(R (R (R (R Z87 u68 68) u70 70) u82 82) u98 98),(R (R Z6072 u70 70) u101 101),(R (R (R (R Z87 u68 68) u70 70) u82 82) u98 98),(R (R (R (R Z87 u68 68) u70 70) u82 82) u98 98)⟩,⟨Z1471,(R (R Z7197 u44 44) u82 82),Z1471,Z1471⟩,(R u49 Z2930 49),(R Z4267 u86 86)⟩,⟨⟨(R u65 Z446 65),(R Z6436 u110 110),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1733 u38 38),(R (R Z7450 u98 98) u116 116),(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R u127 Z3164 127),(R (R Z4972 u90 90) u106 106)⟩,⟨⟨Z686,(R (R Z6755 u68 68) u82 82),Z686,Z686⟩,Z2146,Z3434,(R (R Z5375 u86 86) u106 106)⟩,⟨⟨(R Z1071 u86 86),(R (R Z6987 u44 44) u70 70),(R Z1071 u86 86),(R Z1071 u86 86)⟩,(R u113 Z2528 113),Z3735,(R Z5773 u106 106)⟩⟩,⟨⟨⟨(R Z167 u20 20),Z6148,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1503,(R Z7247 u82 82),Z1503,Z1503⟩,Z2986,Z4450⟩,⟨⟨Z496,(R (R Z6556 u98 98) u110 110),Z496,Z496⟩,⟨Z1813,(R Z7626 u44 44),Z1813,Z1813⟩,(R u63 Z3241 63),(R (R (R Z5111 u48 48) u90 90) u112 112)⟩,⟨⟨(R u15 Z732 15),(R (R Z6829 u68 68) u98 98),(R u15 Z732 15),(R u15 Z732 15)⟩,Z2238,Z3500,(R (R Z5514 u90 90) u106 106)⟩,⟨⟨(R u88 (R u84 Z1213 84) 88),(R (R Z7030 u44 44) u70 70),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,(R u49 Z2550 49),Z3823,(R (R Z5851 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R Z6214 u44 44) u82 82),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1522,(R (R (R Z7284 u44 44) u82 82) u116 116),Z1522,Z1522⟩,(R u127 Z3050 127),(R Z4672 u106 106)⟩,⟨⟨(R u79 Z550 79),(R Z6664 u116 116),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1977,Z7722,Z1977,Z1977⟩,(R u63 Z3265 63),(R Z5165 u106 106)⟩,⟨⟨(R u15 Z760 15),(R (R (R Z6875 u44 44) u68 68) u116 116),(R u15 Z760 15),(R u15 Z760 15)⟩,Z2340,Z3614,(R (R Z5566 u90 90) u106 106)⟩,⟨⟨(R Z1286 u90 90),(R Z7097 u98 98),(R Z1286 u90 90),(R Z1286 u90 90)⟩,Z2700,Z3863,(R Z5958 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6026 u68 68),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u92 Z1426 92),(R (R Z7167 u110 110) u116 116),(R u92 Z1426 92),(R u92 Z1426 92)⟩,(R u127 Z2847 127),(R (R Z4036 u48 48) u112 112)⟩,⟨⟨Z406,(R Z6292 u83 83),Z406,Z406⟩,⟨(R (R Z1628 u24 24) u28 28),(R (R Z7391 u44 44) u83 83),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,(R Z3118 u116 116),(R Z4861 u106 106)⟩,⟨⟨(R u79 Z645 79),(R (R (R Z6727 u68 68) u70 70) u110 110),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z2108,(R (R Z7788 u44 44) u116 116),Z2108,Z2108⟩,Z3353,(R (R Z5345 u86 86) u106 106)⟩,⟨⟨Z889,(R Z6937 u70 70),Z889,Z889⟩,(R u49 Z2509 49),Z3683,(R (R Z5713 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6088 u70 70) u110 110),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1482,(R (R Z7217 u82 82) u98 98),Z1482,Z1482⟩,(R u113 Z2946 113),(R (R Z4302 u86 86) u120 120)⟩,⟨⟨(R u65 Z452 65),(R Z6504 u101 101),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1737 u38 38),(R Z7578 u98 98),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z3183,(R (R (R Z5038 u48 48) u106 106) u112 112)⟩,⟨⟨Z691,(R (R (R Z6761 u68 68) u82 82) u116 116),Z691,Z691⟩,Z2156,Z3456,(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112)⟩,⟨⟨Z1081,(R (R Z6992 u70 70) u98 98),Z1081,Z1081⟩,(R u113 Z2532 113),Z3745,Z5788⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z6158 u116 116),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1508,(R (R (R Z7252 u44 44) u82 82) u98 98),Z1508,Z1508⟩,Z3002,(R (R Z4500 u48 48) u112 112)⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z6568 u98 98),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1818,(R Z7688 u98 98),Z1818,Z1818⟩,(R u127 Z3250 127),(R (R Z5134 u48 48) u112 112)⟩,⟨⟨(R u79 Z744 79),(R (R Z6835 u68 68) u110 110),(R u79 Z744 79),(R u79 Z744 79)⟩,Z2277,Z3521,(R (R Z5525 u90 90) u106 106)⟩,⟨⟨Z1235,(R Z7042 u82 82),Z1235,Z1235⟩,(R u49 Z2595 49),Z3830,Z5882⟩⟩,⟨⟨⟨(R u15 Z317 15),(R Z6232 u82 82),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z7291 u82 82) u116 116),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,(R u127 Z3062 127),(R (R (R Z4710 u48 48) u112 112) u120 120)⟩,⟨⟨(R u79 Z557 79),(R (R Z6680 u44 44) u116 116),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z2002 u40 40),(R (R Z7727 u110 110) u116 116),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u63 Z3271 63),(R (R Z5189 u48 48) u112 112)⟩,⟨⟨(R u15 Z766 15),(R (R Z6896 u44 44) u70 70),(R u15 Z766 15),(R u15 Z766 15)⟩,(R (R Z2345 u101 101) u110 110),Z3618,(R (R Z5571 u90 90) u106 106)⟩,⟨⟨Z1295,Z7106,Z1295,Z1295⟩,(R u49 Z2719 49),Z3873,(R (R Z5966 u68 68) u83 83)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5980 u68 68),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1306,(R Z7131 u98 98),Z1306,Z1306⟩,(R u113 Z2739 113),Z3883⟩,⟨⟨(R u79 Z343 79),(R (R Z6256 u83 83) u98 98),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1553,(R (R Z7343 u83 83) u98 98),Z1553,Z1553⟩,Z3082,(R Z4737 u90 90)⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z6706 u116 116),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R (R (R Z7743 u44 44) u98 98) u101 101),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,Z3317,(R (R (R Z5323 u48 48) u86 86) u112 112)⟩,⟨⟨(R Z810 u112 112),(R (R (R Z6907 u70 70) u82 82) u98 98),(R Z810 u112 112),(R Z810 u112 112)⟩,(R (R Z2369 u38 38) u48 48),Z3637,(R (R (R Z5583 u48 48) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z6036 u70 70) u82 82),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R (R (R Z7183 u44 44) u82 82) u83 83),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,(R (R (R Z2882 u24 24) u40 40) u54 54),(R Z4066 u90 90)⟩,⟨⟨(R u1 Z421 1),(R Z6330 u44 44),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u92 (R u88 Z1650 88) 92),Z7438,(R u92 (R u88 Z1650 88) 92),(R u92 (R u88 Z1650 88) 92)⟩,(R u63 Z3139 63),(R Z4905 u86 86)⟩,⟨⟨(R u79 Z657 79),(R (R Z6738 u68 68) u98 98),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z2134 u106 106),(R Z7841 u116 116),(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3380,(R (R Z5360 u86 86) u120 120)⟩,⟨⟨Z1025,(R Z6960 u70 70),Z1025,Z1025⟩,(R u49 Z2517 49),Z3701,(R (R Z5743 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6106 u83 83),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1495,(R Z7226 u82 82),Z1495,Z1495⟩,(R u113 Z2956 113),(R Z4370 u90 90)⟩,⟨⟨Z475,(R Z6524 u116 116),Z475,Z475⟩,⟨Z1789,Z7587,Z1789,Z1789⟩,(R u118 Z3212 118),(R Z5078 u86 86)⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R (R Z6783 u68 68) u98 98),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,(R Z2212 u44 44),Z3488,(R (R (R (R Z5412 u48 48) u86 86) u112 112) u120 120)⟩,⟨⟨Z1141,(R (R Z7000 u70 70) u98 98),Z1141,Z1141⟩,(R u113 Z2537 113),Z3767,(R (R Z5828 u48 48) u112 112)⟩⟩,⟨⟨⟨Z261,(R (R Z6172 u82 82) u83 83),Z261,Z261⟩,⟨Z1514,(R Z7264 u82 82),Z1514,Z1514⟩,(R (R Z3016 u90 90) u106 106),(R (R Z4636 u48 48) u112 112)⟩,⟨⟨(R u15 Z519 15),(R (R Z6612 u44 44) u101 101),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u104 Z1849 104),(R (R Z7694 u98 98) u116 116),(R u104 Z1849 104),(R u104 Z1849 104)⟩,(R u127 Z3255 127),(R (R Z5144 u48 48) u112 112)⟩,⟨⟨(R u79 Z749 79),(R (R Z6847 u68 68) u98 98),(R u79 Z749 79),(R u79 Z749 79)⟩,(R (R Z2294 u106 106) u112 112),Z3575,(R (R (R Z5538 u48 48) u90 90) u112 112)⟩,⟨⟨Z1248,(R (R Z7049 u82 82) u110 110),Z1248,Z1248⟩,(R u113 Z2632 113),Z3847,(R Z5922 u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5992 u68 68) u98 98),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1356,(R Z7136 u98 98),Z1356,Z1356⟩,(R (R u118 (R Z2801 u86 86) 118) u120 120),(R (R Z3959 u48 48) u112 112)⟩,⟨⟨Z353,(R Z6272 u83 83),Z353,Z353⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z7357 u44 44) u83 83) u98 98),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R (R Z3096 u28 28) u44 44),Z4766⟩,⟨⟨(R u92 Z603 92),(R (R Z6718 u68 68) u70 70),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z2084,(R Z7758 u98 98),Z2084,Z2084⟩,Z3323,(R (R Z5330 u86 86) u90 90)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z6913 u70 70) u82 82) u110 110),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2401,Z3651,(R Z5656 u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6058 u70 70),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1447,(R (R Z7192 u82 82) u98 98),Z1447,Z1447⟩,Z2912,(R (R Z4259 u86 86) u90 90)⟩,⟨⟨(R u65 Z437 65),(R Z6412 u98 98),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7443,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z3153 127),(R (R Z4945 u86 86) u106 106)⟩,⟨⟨Z671,(R (R Z6751 u68 68) u82 82),Z671,Z671⟩,Z2143,Z3418,(R (R (R Z5369 u48 48) u86 86) u112 112)⟩,⟨⟨Z1048,(R (R Z6982 u70 70) u98 98),Z1048,Z1048⟩,(R u113 Z2525 113),Z3719,(R Z5769 u106 106)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z6132 u98 98),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1500,(R (R Z7243 u44 44) u82 82),Z1500,Z1500⟩,Z2978,(R (R Z4410 u90 90) u120 120)⟩,⟨⟨Z484,(R Z6546 u98 98),Z484,Z484⟩,⟨Z1808,(R Z7596 u98 98),Z1808,Z1808⟩,(R Z3226 u110 110),(R Z5087 u86 86)⟩,⟨⟨(R u15 Z727 15),(R (R Z6813 u44 44) u68 68),(R u15 Z727 15),(R u15 Z727 15)⟩,Z2229,Z3495,(R (R Z5424 u90 90) u106 106)⟩,⟨⟨(R u88 Z1159 88),(R (R Z7024 u70 70) u116 116),(R u88 Z1159 88),(R u88 Z1159 88)⟩,(R u49 Z2544 49),Z3794,(R (R (R (R Z5847 u48 48) u106 106) u112 112) u120 120)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R Z6196 u82 82) u98 98),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1518,(R (R Z7280 u82 82) u116 116),Z1518,Z1518⟩,(R u63 Z3037 63),(R (R (R Z4658 u48 48) u106 106) u112 112)⟩,⟨⟨(R u79 Z539 79),(R Z6654 u44 44),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1893 u38 38),(R (R Z7709 u101 101) u116 116),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u127 Z3259 127),(R Z5150 u106 106)⟩,⟨⟨(R u79 Z757 79),(R (R Z6870 u68 68) u110 110),(R u79 Z757 79),(R u79 Z757 79)⟩,Z2303,Z3596,(R (R Z5548 u90 90) u120 120)⟩,⟨⟨(R Z1282 u90 90),(R Z7062 u83 83),(R Z1282 u90 90),(R Z1282 u90 90)⟩,Z2664,Z3858,(R Z5943 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z6014 u68 68) u110 110),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u92 Z1371 92),Z7162,(R u92 Z1371 92),(R u92 Z1371 92)⟩,(R u63 Z2820 63),Z4006⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z6282 u83 83) u116 116),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z7365 u44 44) u83 83),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u92 Z3110 92),(R (R Z4819 u90 90) u106 106)⟩,⟨⟨(R u15 Z621 15),(R (R (R Z6723 u68 68) u70 70) u101 101),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2102,(R (R (R Z7763 u98 98) u110 110) u116 116),Z2102,Z2102⟩,Z3327,(R (R (R Z5337 u86 86) u90 90) u120 120)⟩,⟨⟨(R Z885 u20 20),(R (R Z6921 u70 70) u83 83),(R Z885 u20 20),(R Z885 u20 20)⟩,(R u127 (R u79 Z2443 79) 127),Z3668,(R (R (R Z5689 u48 48) u106 106) u112 112)⟩⟩,⟨⟨⟨Z88,(R (R Z6082 u44 44) u70 70),Z88,Z88⟩,⟨Z1478,(R (R Z7198 u82 82) u110 110),Z1478,Z1478⟩,(R u49 Z2932 49),(R Z4294 u86 86)⟩,⟨⟨(R u65 Z447 65),(R Z6440 u116 116),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1734 u38 38),(R Z7458 u116 116),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u127 Z3166 127),(R (R (R Z4975 u48 48) u90 90) u112 112)⟩,⟨⟨Z688,(R (R Z6758 u68 68) u82 82),Z688,Z688⟩,Z2153,Z3436,(R (R (R Z5378 u48 48) u86 86) u112 112)⟩,⟨⟨(R Z1072 u86 86),(R (R Z6988 u70 70) u110 110),(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R u113 Z2529 113),Z3737,(R (R Z5779 u48 48) u112 112)⟩⟩,⟨⟨⟨Z194,(R Z6150 u44 44),Z194,Z194⟩,⟨Z1505,(R (R Z7248 u82 82) u98 98),Z1505,Z1505⟩,Z2989,(R (R Z4456 u48 48) u112 112)⟩,⟨⟨(R Z506 u90 90),(R (R Z6558 u98 98) u116 116),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1814,(R (R Z7627 u110 110) u116 116),Z1814,Z1814⟩,(R u63 Z3247 63),(R (R Z5112 u90 90) u120 120)⟩,⟨⟨(R u15 Z741 15),(R Z6830 u68 68),(R u15 Z741 15),(R u15 Z741 15)⟩,Z2240,Z3505,(R Z5515 u90 90)⟩,⟨⟨(R u88 (R u84 Z1214 84) 88),(R (R (R Z7031 u70 70) u110 110) u116 116),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,(R u49 Z2551 49),Z3826,(R (R (R Z5863 u48 48) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R (R Z6220 u82 82) u110 110),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1529,(R (R Z7286 u44 44) u82 82),Z1529,Z1529⟩,(R u127 Z3056 127),(R (R Z4680 u48 48) u112 112)⟩,⟨⟨(R u79 Z551 79),Z6670,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1989,(R (R Z7723 u44 44) u110 110),Z1989,Z1989⟩,(R u63 Z3266 63),(R Z5173 u106 106)⟩,⟨⟨(R u15 Z761 15),(R (R Z6877 u44 44) u68 68),(R u15 Z761 15),(R u15 Z761 15)⟩,(R (R Z2342 u101 101) u110 110),Z3615,(R (R Z5567 u90 90) u106 106)⟩,⟨⟨Z1287,Z7098,Z1287,Z1287⟩,(R u49 Z2712 49),Z3864,(R Z5960 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6028 u68 68),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z7169 u110 110),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,(R u127 Z2849 127),(R Z4038 u120 120)⟩,⟨⟨(R u1 Z408 1),Z6306,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1630 u24 24),Z7412,(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u63 Z3127 63),(R (R (R Z4885 u48 48) u106 106) u112 112)⟩,⟨⟨(R u79 Z646 79),(R (R (R Z6728 u68 68) u70 70) u116 116),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z2125,(R (R Z7833 u44 44) u110 110),Z2125,Z2125⟩,Z3357,(R (R (R Z5348 u48 48) u86 86) u112 112)⟩,⟨⟨Z934,(R Z6940 u70 70),Z934,Z934⟩,(R u49 Z2510 49),Z3686,Z5716⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6090 u70 70) u116 116),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1490,(R Z7218 u82 82),Z1490,Z1490⟩,(R u113 Z2947 113),(R Z4306 u86 86)⟩,⟨⟨Z459,Z6512,Z459,Z459⟩,⟨Z1765,(R Z7580 u101 101),Z1765,Z1765⟩,Z3189,(R (R Z5047 u48 48) u112 112)⟩,⟨⟨Z694,(R (R Z6763 u68 68) u82 82),Z694,Z694⟩,Z2189,Z3460,(R (R Z5401 u86 86) u106 106)⟩,⟨⟨Z1082,(R (R Z6995 u70 70) u98 98),Z1082,Z1082⟩,(R u113 Z2533 113),Z3746,(R Z5817 u106 106)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z6160 u116 116),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1510,(R (R (R Z7253 u82 82) u98 98) u110 110),Z1510,Z1510⟩,(R Z3012 u106 106),(R (R Z4538 u48 48) u112 112)⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z6572 u101 101),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1821,(R (R Z7689 u98 98) u101 101),Z1821,Z1821⟩,(R u127 Z3251 127),(R Z5135 u120 120)⟩,⟨⟨(R u79 Z745 79),(R (R Z6836 u68 68) u116 116),(R u79 Z745 79),(R u79 Z745 79)⟩,(R (R Z2289 u106 106) u112 112),Z3536,(R (R (R Z5528 u48 48) u90 90) u112 112)⟩,⟨⟨Z1236,(R (R Z7043 u82 82) u98 98),Z1236,Z1236⟩,(R u49 Z2596 49),Z3831,(R Z5886 u82 82)⟩⟩,⟨⟨⟨(R u15 Z318 15),(R Z6242 u83 83),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z7296 u83 83),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,(R u127 Z3063 127),(R (R (R Z4712 u48 48) u112 112) u120 120)⟩,⟨⟨Z562,(R Z6686 u44 44),Z562,Z562⟩,⟨(R u104 Z2009 104),(R Z7729 u110 110),(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u63 Z3273 63),(R Z5190 u120 120)⟩,⟨⟨(R u79 Z785 79),(R Z6900 u70 70),(R u79 Z785 79),(R u79 Z785 79)⟩,Z2354,Z3619,(R (R (R Z5573 u48 48) u90 90) u112 112)⟩,⟨⟨Z1296,(R Z7118 u98 98),Z1296,Z1296⟩,(R Z2724 u54 54),Z3875,(R (R Z5968 u68 68) u83 83)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15310 ok15310)
