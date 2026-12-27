import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s34790 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227975) (lf 97862709346354) (lf 90117)) (node (lf 864779649611399312) (lf 95667712540696) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 129206375243915) (lf 7896134317226884448332) (lf 129206375243915) (lf 129206375243915)) (node (lf 16040714415) (lf 1062968266563772504) (lf 16040714415) (lf 16040714415))) (node (node (lf 3020136459) (lf 3408241) (lf 1062964968028782648) (lf 3020136459)) (node (lf 1089971177462849682) (lf 7084387479601361141788) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 14698569875) (lf 14966030344) (lf 14698569875) (lf 14698569875)) (node (lf 70926620893241) (lf 111055640920072) (lf 70926620893241) (lf 70926620893241))) (node (node (lf 99516071190675) (lf 119859854393388) (lf 1062957271984472132) (lf 99516071190675)) (node (lf 9224227824150619963546) (lf 918844280247222316) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1126021967331803290) (lf 909820589593149482) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2105535) (lf 801722103706828820) (lf 2105535) (lf 2105535))) (node (node (lf 12550643867) (lf 9297861653864642740240) (lf 12550643867) (lf 12550643867)) (node (lf 1663171) (lf 136351522422836) (lf 1663171) (lf 1663171)) (node (lf 66527500738633) (lf 1062954528037240892) (lf 66527500738633) (lf 66527500738633)) (node (lf 3522841) (lf 7785087014) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1597587) (lf 3440975) (lf 891810589734125618) (lf 1597587)) (node (lf 90068884532266470469812234) (lf 102264782405656) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 59929625468997) (lf 119860592590926) (lf 59929625468997) (lf 59929625468997)) (node (lf 2105585) (lf 7785480287) (lf 2105585) (lf 2105585))) (node (node (lf 5301723143) (lf 3506553) (lf 882808888037507132) (lf 5301723143)) (node (lf 103915996995733) (lf 8043681221830785957916) (lf 103915996995733) (lf 103915996995733)) (node (lf 103367511432038939215052822) (lf 122605479067668) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389615675) (lf 891820483057057800) (lf 8389615675) (lf 8389615675))) (node (node (lf 1677910023) (lf 878304194132918326) (lf 1062960570519355466) (lf 1677910023)) (node (lf 35738221912093) (lf 1117024657037197356) (lf 35738221912093) (lf 35738221912093)) (node (lf 1827023) (lf 1004410480989077554) (lf 1827023) (lf 1827023)) (node (lf 8657969217) (lf 7453331363877431509012) (lf 8657969217) (lf 8657969217))) (node (node (lf 4093878293) (lf 8855247882485865283600) (lf 4093878293) (lf 4093878293)) (node (lf 47834057990151) (lf 117659958689846) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040960235) (lf 122608700686404) (lf 16040960235) (lf 16040960235)) (node (lf 3326247) (lf 108859436351526) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764803079) (lf 3277145) (lf 1062947376379822130) (lf 4764803079)) (node (lf 61026049810471) (lf 136349643374616) (lf 61026049810471) (lf 61026049810471)) (node (lf 13893197967) (lf 122605479125012) (lf 13893197967) (lf 13893197967)) (node (lf 68727597867061) (lf 3758407688) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1187983) (lf 1597475) (lf 945859283626115132) (lf 1187983)) (node (lf 135252682399894) (lf 9150666010240467468316) (lf 135252682399894) (lf 135252682399894)) (node (lf 1777753) (lf 1062930883168428052) (lf 1777753) (lf 1777753)) (node (lf 68727732084829) (lf 111058459639816) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1253401) (lf 1080973874818842696) (lf 1253401) (lf 1253401)) (node (lf 139100905971869) (lf 9150503890549486485550) (lf 139100905971869) (lf 139100905971869)) (node (lf 1990887) (lf 107756703440952) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 8707773011286746021908) (lf 3293443) (lf 3293443))) (node (node (lf 221207) (lf 9150503874056812068880) (lf 221207) (lf 221207)) (node (lf 8486466157489704943750) (lf 136351925076026) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129722466349) (lf 1062972120894373958) (lf 62129722466349) (lf 62129722466349)) (node (lf 3309875) (lf 801734199140040746) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9740205138888510980100) (lf 3309923) (lf 1062957271447273528) (lf 9740205138888510980100)) (node (lf 32439284441139) (lf 7600842270470639566876) (lf 32439284441139) (lf 32439284441139)) (node (lf 1080977173958426768) (lf 97862910623752) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 16712130775) (lf 93465468026888) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161207443) (lf 107212853051420) (lf 891820486144081988) (lf 14161207443)) (node (lf 33539064487979) (lf 918834384642424876) (lf 33539064487979) (lf 33539064487979)) (node (lf 136903761928345) (lf 122609103093798) (lf 136903761928345) (lf 136903761928345)) (node (lf 1153060609606910140) (lf 81367618863124) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 87971199107220) (lf 16913031292) (lf 87971199107220) (lf 87971199107220)) (node (lf 11806208975238779568160) (lf 7379562419573154644020) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892455) (lf 12818743352) (lf 1892455) (lf 1892455)) (node (lf 3408145) (lf 882798990016725030) (lf 3408145) (lf 3408145))) (node (node (lf 1564815) (lf 85772107743256) (lf 1564815) (lf 1564815)) (node (lf 14564270277) (lf 9150666030031676768320) (lf 14564270277) (lf 14564270277)) (node (lf 1135037413930598604) (lf 972892981051457618) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3350935) (lf 7969876238833885413418) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3375433) (lf 846774592655032370) (lf 155659)) (node (lf 1482885) (lf 7527082313574408159256) (lf 1482885) (lf 1482885)) (node (lf 8634058124478226456770) (lf 8043744298613848326220) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 70926084186217) (lf 122610042962008) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5167751185) (lf 3506545) (lf 1062968266563715128) (lf 5167751185)) (node (lf 31339638579221) (lf 102265050841116) (lf 31339638579221) (lf 31339638579221)) (node (lf 14564352149) (lf 129755190755336) (lf 14564352149) (lf 14564352149)) (node (lf 113643749955258445950812216) (lf 6979780616) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12147925139) (lf 878300895061114926) (lf 8707836089169320017990) (lf 12147925139)) (node (lf 35738222026797) (lf 1080973869248479276) (lf 35738222026797) (lf 35738222026797)) (node (lf 68725718605853) (lf 1004421475568648234) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056383) (lf 846758097833099284) (lf 2056383) (lf 2056383))) (node (node (lf 12550627467) (lf 900799095143497744) (lf 12550627467) (lf 12550627467)) (node (lf 11953832472922519257092) (lf 9297996782744185028662) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 13282160193960349040712) (lf 909834889686761540) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3522845) (lf 972880879511109670) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409359877) (lf 3195219) (lf 909824989048946738) (lf 1409359877)) (node (lf 102266259726474) (lf 105563317338136) (lf 102266259726474) (lf 102266259726474)) (node (lf 13758980293) (lf 119861129461846) (lf 13758980293) (lf 13758980293)) (node (lf 7986896947) (lf 129757338304620) (lf 7986896947) (lf 7986896947))) (node (node (lf 11745239183) (lf 3391869) (lf 7969885255928744820796) (lf 11745239183)) (node (lf 1499191) (lf 7600977378459460927516) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 1004411578487455764) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980599027) (lf 107759119400968) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838659603) (lf 1080971125167358006) (lf 1062964968028962898) (lf 5838659603)) (node (lf 68723570810925) (lf 98967723868206) (lf 68723570810925) (lf 68723570810925)) (node (lf 876647) (lf 972882534818578482) (lf 876647) (lf 876647)) (node (lf 17249018097) (lf 846758100785922068) (lf 17249018097) (lf 17249018097))) (node (node (lf 85837127663781805736280084) (lf 7379535378184181071888) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 98531217821732469624815622) (lf 9150666024534118629430) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943819) (lf 107759924928580) (lf 16040943819) (lf 16040943819)) (node (lf 3391789) (lf 118753430536230) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4765048839) (lf 3490139) (lf 945859281344233528) (lf 4765048839)) (node (lf 16040452267) (lf 810733698323677212) (lf 16040452267) (lf 16040452267)) (node (lf 8781650092016033906830) (lf 122609640030271) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724918087124272316468) (lf 6174326792) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1812111379) (lf 878301992559493136) (lf 972880881390387260) (lf 1812111379)) (node (lf 35737953558553) (lf 11677319212) (lf 35737953558553) (lf 35737953558553)) (node (lf 66526426767385) (lf 122605479559188) (lf 66526426767385) (lf 66526426767385)) (node (lf 70926889558109) (lf 115456506216456) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 31337759285257) (lf 981897981551394894) (lf 31337759285257) (lf 31337759285257)) (node (lf 1135011022429913244) (lf 136351119769646) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1990851) (lf 118753161895992) (lf 1990851) (lf 1990851)) (node (lf 3178761) (lf 972858889547218964) (lf 3178761) (lf 3178761))) (node (node (lf 1319067) (lf 119856431841296) (lf 1319067) (lf 1319067)) (node (lf 40136939708425) (lf 9150485886046581620800) (lf 40136939708425) (lf 40136939708425)) (node (lf 110016382146554406048989228) (lf 972888583004946506) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3359031) (lf 909820588183715882) (lf 3359031) (lf 3359031)))) (node (node (node (lf 352267) (lf 3228009) (lf 108858631045176) (lf 352267)) (node (lf 63225878437907) (lf 6862999529118679597084) (lf 63225878437907) (lf 63225878437907)) (node (lf 1728595) (lf 14965735432) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 846774590507466760) (lf 16577781975) (lf 16577781975))) (node (node (lf 7748434236364146507923) (lf 900827138327379996) (lf 8707773037675025088580) (lf 7748434236364146507923)) (node (lf 94905178124558541550665754) (lf 1135007169977434156) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398278171) (lf 12818645030) (lf 51133398278171) (lf 51133398278171)) (node (lf 140754468831420) (lf 972858889278373908) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 118757994471574) (lf 6715299469142098378768) (lf 118757994471574) (lf 118757994471574)) (node (lf 11806492703664705568800) (lf 9150449850652492824628) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047274535) (lf 882808887433527356) (lf 7047274535) (lf 7047274535)) (node (lf 3522833) (lf 97862709297190) (lf 3522833) (lf 3522833))) (node (node (lf 2214830105) (lf 783709901133545496) (lf 2214830105) (lf 2214830105)) (node (lf 58829174317131) (lf 8855355999663247949896) (lf 58829174317131) (lf 58829174317131)) (node (lf 7584211047) (lf 115455701016658) (lf 7584211047) (lf 7584211047)) (node (lf 3473729) (lf 972870984980430890) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138821) (lf 3162443) (lf 7305793456577180106802) (lf 1138821)) (node (lf 56628540137479) (lf 9297969744653746339864) (lf 56628540137479) (lf 56628540137479)) (node (lf 8634058124478159274122) (lf 9150566957436944203852) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657395039200723052) (lf 129749620613212) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9887797121270329458692) (lf 3195253) (lf 7785381944) (lf 9887797121270329458692)) (node (lf 64324987412501) (lf 7527136358968959959068) (lf 64324987412501) (lf 64324987412501)) (node (lf 14497235092) (lf 7785406472) (lf 14497235092) (lf 14497235092)) (node (lf 140754200477912) (lf 891816085010481160) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 12147957909) (lf 927848737299611694) (lf 108859436630086) (lf 12147957909)) (node (lf 33539064504349) (lf 1117004865827602476) (lf 33539064504349) (lf 33539064504349)) (node (lf 12839492372788972978204) (lf 122606955855914) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 1958079) (lf 945837291111645204) (lf 1958079) (lf 1958079))) (node (node (lf 1286173) (lf 1134986279256424464) (lf 1286173) (lf 1286173)) (node (lf 13758963909) (lf 8855301946572114755638) (lf 13758963909) (lf 13758963909)) (node (lf 1925227) (lf 945863680263340100) (lf 1925227) (lf 1925227)) (node (lf 3473695) (lf 103361878130726) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630683653) (lf 3342675) (lf 972875382221635634) (lf 4630683653)) (node (lf 1053944579064422538) (lf 109961363914776) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 129756131049668) (lf 138552827412566) (lf 129756131049668) (lf 129756131049668)) (node (lf 16577880275) (lf 882786895388639240) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222791) (lf 3506557) (lf 891816088097570876) (lf 11745222791)) (node (lf 30239992635415) (lf 9298077833243826683932) (lf 30239992635415) (lf 30239992635415)) (node (lf 118211661586583) (lf 972882532805312532) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846315739) (lf 945864778902454280) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282175639) (lf 963877535123947578) (lf 118755041181784) (lf 12282175639)) (node (lf 106115557187741) (lf 100067235512366) (lf 106115557187741) (lf 106115557187741)) (node (lf 942147) (lf 122607492726834) (lf 942147) (lf 942147)) (node (lf 3162371) (lf 7453367392674450538516) (lf 3162371) (lf 3162371))) (node (node (lf 87971467575444) (lf 105562780467216) (lf 87971467575444) (lf 87971467575444)) (node (lf 127008023060679) (lf 9150449853951027707962) (lf 127008023060679) (lf 127008023060679)) (node (lf 15772246187) (lf 945864779774967878) (lf 15772246187) (lf 15772246187)) (node (lf 3408175) (lf 129749620588582) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13745036271623) (lf 3277149) (lf 1062952873400696888) (lf 13745036271623)) (node (lf 1974447) (lf 900805692213264412) (lf 1974447) (lf 1974447)) (node (lf 16174932169) (lf 129757338239039) (lf 16174932169) (lf 16174932169)) (node (lf 8121147507) (lf 801734195516096520) (lf 8121147507) (lf 8121147507))) (node (node (lf 5570256915) (lf 963877532305375248) (lf 1062952873401057340) (lf 5570256915)) (node (lf 66524816023605) (lf 900818886352863276) (lf 66524816023605) (lf 66524816023605)) (node (lf 14564384969) (lf 122607492284454) (lf 14564384969) (lf 14564384969)) (node (lf 68727329235005) (lf 118755041148936) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 48932092846089) (lf 14362894422) (lf 48932092846089) (lf 48932092846089)) (node (lf 516155) (lf 7527091336166825705524) (lf 516155) (lf 516155)) (node (lf 7852597349) (lf 12818546744) (lf 7852597349) (lf 7852597349)) (node (lf 3293449) (lf 81370840530964) (lf 3293449) (lf 3293449))) (node (node (lf 1826977) (lf 9150666003643397701648) (lf 1826977) (lf 1826977)) (node (lf 57730333745221) (lf 9150503900445091135552) (lf 57730333745221) (lf 57730333745221)) (node (lf 139104396091627) (lf 122609103241290) (lf 139104396091627) (lf 139104396091627)) (node (lf 3277113) (lf 93465468141610) (lf 3277113) (lf 3277113)))) (node (node (node (lf 5033517067) (lf 3178861) (lf 972888576092618808) (lf 5033517067)) (node (lf 102816619602099) (lf 98966515908636) (lf 102816619602099) (lf 102816619602099)) (node (lf 12470512453668972421186) (lf 122608700391432) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2039929) (lf 945853783786012680) (lf 2039929) (lf 2039929))) (node (node (lf 15944596496389) (lf 10469531676) (lf 972885277826285636) (lf 15944596496389)) (node (lf 138001394393267) (lf 12482723884) (lf 138001394393267) (lf 138001394393267)) (node (lf 50033349713947) (lf 14966226982) (lf 50033349713947) (lf 50033349713947)) (node (lf 1007735) (lf 81371645394964) (lf 1007735) (lf 1007735))) (node (node (lf 3959660571) (lf 8855121781696298680336) (lf 3959660571) (lf 3959660571)) (node (lf 1153027620231151776) (lf 9298059832039456702516) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040911047) (lf 945860937725395004) (lf 16040911047) (lf 16040911047)) (node (lf 3227925) (lf 107756703383590) (lf 3227925) (lf 3227925))) (node (node (lf 4362346521) (lf 864774695634173976) (lf 4362346521) (lf 4362346521)) (node (lf 99740291179273090748661770) (lf 117661166649416) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449960495) (lf 115456506323026) (lf 7449960495) (lf 7449960495)) (node (lf 3178821) (lf 1062942977796407338) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204359) (lf 3293515) (lf 882803390479368242) (lf 1204359)) (node (lf 32438747504683) (lf 100065759117336) (lf 32438747504683) (lf 32438747504683)) (node (lf 5167996997) (lf 9150666036628746534988) (lf 5167996997) (lf 5167996997)) (node (lf 16175194349) (lf 129755190755432) (lf 16175194349) (lf 16175194349))) (node (node (lf 1140973575) (lf 3252619) (lf 7305793462074738245692) (lf 1140973575)) (node (lf 64325524299797) (lf 8855301932278463594524) (lf 64325524299797) (lf 64325524299797)) (node (lf 1761367) (lf 1004396185324437524) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 103360267517960) (lf 2056315) (lf 2056315))) (node (node (lf 12147925125) (lf 900827139937992756) (lf 972888577971781706) (lf 12147925125)) (node (lf 68723570860061) (lf 14630469676) (lf 68723570860061) (lf 68723570860061)) (node (lf 778327) (lf 97860763189298) (lf 778327) (lf 778327)) (node (lf 8658067569) (lf 1062930883168108564) (lf 8658067569) (lf 8658067569))) (node (node (lf 6241361947) (lf 7084360451406527102992) (lf 6241361947) (lf 6241361947)) (node (lf 13758931077) (lf 9150485880549023481910) (lf 13758931077) (lf 13758931077)) (node (lf 7449960491) (lf 107758515617860) (lf 7449960491) (lf 7449960491)) (node (lf 3211559) (lf 107759119400998) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1105927) (lf 3490135) (lf 97863514947634) (lf 1105927)) (node (lf 7315365933) (lf 113259898847256) (lf 7315365933) (lf 7315365933)) (node (lf 12322920488879339945998) (lf 136355548954736) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16309182643) (lf 81370839941128) (lf 16309182643) (lf 16309182643))) (node (node (lf 1187857) (lf 3441023) (lf 909830486607085628) (lf 1187857)) (node (lf 135801968418967) (lf 119857237147676) (lf 135801968418967) (lf 135801968418967)) (node (lf 8191327264458147414166) (lf 81370840293396) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846119099) (lf 1062958370958917640) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282159239) (lf 927851487487967304) (lf 129749620686940) (lf 12282159239)) (node (lf 139100906021021) (lf 109962840309806) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925349) (lf 105015306780722) (lf 1925349) (lf 1925349)) (node (lf 3227907) (lf 891794097059708948) (lf 3227907) (lf 3227907))) (node (node (lf 103364831715476) (lf 7527172381168909221904) (lf 103364831715476) (lf 103364831715476)) (node (lf 8486466157489772093634) (lf 9298059835337991585850) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 62129722712109) (lf 122608834805830) (lf 62129722712109) (lf 62129722712109)) (node (lf 3522863) (lf 129750157590566) (lf 3522863) (lf 3522863)))) (node (node (node (lf 40133852209157) (lf 3162467) (lf 945863679390810168) (lf 40133852209157)) (node (lf 1974417) (lf 1134992876326191132) (lf 1974417) (lf 1974417)) (node (lf 13758963857) (lf 6375653384) (lf 13758963857) (lf 13758963857)) (node (lf 7986896951) (lf 891806189405683720) (lf 7986896951) (lf 7986896951))) (node (node (lf 10403094675) (lf 1080971122617221136) (lf 7969885260326791331908) (lf 10403094675)) (node (lf 11511308769138242404404) (lf 1135006070465789996) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 119311441666201) (lf 122608163455014) (lf 119311441666201) (lf 119311441666201)) (node (lf 114852675792889672121417788) (lf 129749620686856) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 84628054252200188107210760) (lf 16107044899) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564859) (lf 7084387492795500675124) (lf 1564859) (lf 1564859)) (node (lf 7852564549) (lf 14966128696) (lf 7852564549) (lf 7852564549)) (node (lf 3260685) (lf 81371645935636) (lf 3260685) (lf 3260685))) (node (node (lf 1826971) (lf 6641530511643681980440) (lf 1826971) (lf 1826971)) (node (lf 12101460469257547055112) (lf 119859653066816) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 139104127590605) (lf 1062960569982378058) (lf 139104127590605) (lf 139104127590605)) (node (lf 3391803) (lf 7969840210036866383914) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13624500363) (lf 3309933) (lf 111058459639864) (lf 13624500363)) (node (lf 133603213615283) (lf 100066027552796) (lf 133603213615283) (lf 133603213615283)) (node (lf 14698602707) (lf 118760074313736) (lf 14698602707) (lf 14698602707)) (node (lf 66528306077785) (lf 97864319909896) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10182836931263069331474) (lf 107214597963820) (lf 107759119597636) (lf 10182836931263069331474)) (node (lf 138001260109995) (lf 918839882200645676) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003407790235) (lf 882798991828877354) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105595) (lf 765693308298412052) (lf 2105595) (lf 2105595))) (node (node (lf 6107389979) (lf 7084252365015470014480) (lf 6107389979) (lf 6107389979)) (node (lf 614467) (lf 113261777895476) (lf 614467) (lf 614467)) (node (lf 62129454243913) (lf 103360469106748) (lf 62129454243913) (lf 62129454243913)) (node (lf 3375385) (lf 118753161838630) (lf 3375385) (lf 3375385))) (node (node (lf 12953329821) (lf 1116976278525018136) (lf 12953329821) (lf 12953329821)) (node (lf 129206509478091) (lf 136352864600136) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943823) (lf 122610042765400) (lf 16040943823) (lf 16040943823)) (node (lf 3293509) (lf 882803388063350834) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 97863514652722) (lf 155653)) (node (lf 319523) (lf 6715425574329711493144) (lf 319523) (lf 319523)) (node (lf 129207314800843) (lf 8043708269816829296716) (lf 129207314800843) (lf 129207314800843)) (node (lf 8855513644349823500462) (lf 1062972122102333528) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3020038149) (lf 3441009) (lf 115456506216504) (lf 3020038149)) (node (lf 1089973376486105234) (lf 7379535384781250838556) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 133605092909203) (lf 12818645000) (lf 133605092909203) (lf 133605092909203)) (node (lf 66527500640313) (lf 115454224302088) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10268876947) (lf 360483) (lf 909835983359918150) (lf 10268876947)) (node (lf 9224227823600260169882) (lf 963880277192015916) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956382669815962) (lf 1004418177033715754) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056439) (lf 801722104512135188) (lf 2056439) (lf 2056439))) (node (node (lf 14698127515) (lf 810727101253910544) (lf 14698127515) (lf 14698127515)) (node (lf 1728707) (lf 138550545711156) (lf 1728707) (lf 1728707)) (node (lf 66528037642313) (lf 105015977869372) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162395) (lf 882808885621522470) (lf 3162395) (lf 3162395)))) (node (node (node (lf 873778601320824964) (lf 3490127) (lf 891810590539431986) (lf 873778601320824964)) (node (lf 102816082649227) (lf 9297996766251510611992) (lf 102816082649227) (lf 102816082649227)) (node (lf 6241755205) (lf 131955220676686) (lf 6241755205) (lf 6241755205)) (node (lf 1990771) (lf 14966227048) (lf 1990771) (lf 1990771))) (node (node (lf 5301985295) (lf 3539321) (lf 8707746011679214305340) (lf 5301985295)) (node (lf 12148170901) (lf 109961632350236) (lf 12148170901) (lf 12148170901)) (node (lf 119311441748167) (lf 882810540257738772) (lf 119311441748167) (lf 119311441748167)) (node (lf 8255332443) (lf 909834881834975240) (lf 8255332443) (lf 8255332443))) (node (node (lf 3691192343) (lf 900827140072210486) (lf 972892975212986450) (lf 3691192343)) (node (lf 68723839311917) (lf 1135043453861691436) (lf 68723839311917) (lf 68723839311917)) (node (lf 843877) (lf 909824987639660594) (lf 843877) (lf 843877)) (node (lf 17249050873) (lf 7748479269057321205780) (lf 17249050873) (lf 17249050873))) (node (node (lf 6241361941) (lf 7084369458605781860368) (lf 6241361941) (lf 6241361941)) (node (lf 98531217821735768226848834) (lf 131953610063926) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16846266603) (lf 1062957271447494724) (lf 16846266603) (lf 16846266603)) (node (lf 3162411) (lf 111058459639846) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2617368583) (lf 3293529) (lf 882808885621522488) (lf 2617368583)) (node (lf 11142328850567594852366) (lf 138548666662936) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16040714439) (lf 14965792806) (lf 16040714439) (lf 16040714439)) (node (lf 13724936103172250681444) (lf 103358119854088) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1319057) (lf 878287698908119056) (lf 972880879779774524) (lf 1319057)) (node (lf 35737953558581) (lf 9298239962830412316700) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526426882121) (lf 1062972117538930708) (lf 66526426882121) (lf 66526426882121)) (node (lf 68727732019293) (lf 115454895603720) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 13745439023113) (lf 13691805772) (lf 13745439023113) (lf 13745439023113)) (node (lf 864795044787683484) (lf 113261375242286) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1892547) (lf 107764957872184) (lf 1892547) (lf 1892547)) (node (lf 3318163) (lf 909808496374530068) (lf 3318163) (lf 3318163))) (node (node (lf 221199) (lf 113259361976336) (lf 221199) (lf 221199)) (node (lf 1646665) (lf 138550948364346) (lf 1646665) (lf 1646665)) (node (lf 68726792429613) (lf 108859436556358) (lf 68726792429613) (lf 68726792429613)) (node (lf 3326259) (lf 801734199945347114) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9740205143286557491204) (lf 3342691) (lf 107759924707384) (lf 9740205143286557491204)) (node (lf 30240126951443) (lf 7895990175650529263644) (lf 30240126951443) (lf 30240126951443)) (node (lf 131955221430416) (lf 122607492284424) (lf 131955221430416) (lf 131955221430416)) (node (lf 16712130743) (lf 1062942977795899400) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013756563) (lf 878297595318222876) (lf 7969903274725300846660) (lf 12013756563)) (node (lf 32439015923739) (lf 963870381587218476) (lf 32439015923739) (lf 32439015923739)) (node (lf 1117012018962432152) (lf 122609640030246) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 140754468946108) (lf 846758097832951828) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 972865490711134356) (lf 1135039060579942512) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 11806492703664705601592) (lf 7527136372163099492404) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449944167) (lf 7785406520) (lf 7449944167) (lf 7449944167)) (node (lf 3440913) (lf 891806189405683750) (lf 3440913) (lf 3440913))) (node (node (lf 1826959) (lf 8855139800492854706200) (lf 1826959) (lf 1826959)) (node (lf 118760746303684) (lf 9298276011418640646208) (lf 118760746303684) (lf 118760746303684)) (node (lf 1135039063399366860) (lf 1004421478253002834) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3375425) (lf 882798992432857130) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 286739) (lf 3408201) (lf 846774593460338738) (lf 286739)) (node (lf 1876149) (lf 98966247473176) (lf 1876149) (lf 1876149)) (node (lf 8043708269824413548682) (lf 117661435084876) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13577380161132323242088) (lf 12818645084) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5167751197) (lf 3539313) (lf 118755041148984) (lf 5167751197)) (node (lf 64325255864371) (lf 9150422815860589019164) (lf 64325255864371) (lf 64325255864371)) (node (lf 14161584277) (lf 129749620613128) (lf 14161584277) (lf 14161584277)) (node (lf 113643749955258445145505848) (lf 129749620293640) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 99516339658901) (lf 878301994572759086) (lf 108858631225414) (lf 99516339658901)) (node (lf 35738222026781) (lf 1117002666804314156) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718491165) (lf 122606955757610) (lf 68725718491165) (lf 68725718491165)) (node (lf 2023663) (lf 882786895388934164) (lf 2023663) (lf 2023663))) (node (node (lf 14698111115) (lf 927820693310373904) (lf 14698111115) (lf 14698111115)) (node (lf 97926681079912863791333380) (lf 7379562420672666271798) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282196222757368004680) (lf 909834883244310596) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3359007) (lf 103360267517990) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630585349) (lf 3227987) (lf 945853784457363506) (lf 4630585349)) (node (lf 128655344124075) (lf 8855301930079440338968) (lf 128655344124075) (lf 128655344124075)) (node (lf 15906480331) (lf 9150566962934502342742) (lf 15906480331) (lf 15906480331)) (node (lf 8255332403) (lf 801722100888010760) (lf 8255332403) (lf 8255332403))) (node (node (lf 13892722831) (lf 3416479) (lf 891816086486958140) (lf 13892722831)) (node (lf 31339772796967) (lf 7896125283639350624284) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441649815) (lf 909808494965243924) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980599019) (lf 1062957271447273480) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838921751) (lf 1135014320695902262) (lf 1062964968565866578) (lf 5838921751)) (node (lf 68723570810909) (lf 9297969756748374245422) (lf 68723570810909) (lf 68723570810909)) (node (lf 942183) (lf 1004421476105519154) (lf 942183) (lf 942183)) (node (lf 17249018049) (lf 8707709960891962720276) (lf 17249018049) (lf 17249018049))) (node (node (lf 103914386186389) (lf 7896044212248988041232) (lf 103914386186389) (lf 103914386186389)) (node (lf 98531217821735768159698950) (lf 9298276005921082507318) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943787) (lf 122608700784708) (lf 16040943787) (lf 16040943787)) (node (lf 3440941) (lf 1062968266563715110) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13355835527) (lf 3539291) (lf 972880879511109688) (lf 13355835527)) (node (lf 1071961176664260750) (lf 819740897712635932) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 13893214409) (lf 122610042732607) (lf 13893214409) (lf 13893214409)) (node (lf 13724936101522781798452) (lf 6979633160) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 3422724115) (lf 878304191582781456) (lf 103361073086524) (lf 3422724115)) (node (lf 66524816023607) (lf 819754091852234796) (lf 66524816023607) (lf 66524816023607)) (node (lf 1549304248486510664) (lf 105014769303590) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 70926889492573) (lf 118753430536200) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 48929945329673) (lf 13826023502) (lf 48929945329673) (lf 48929945329673)) (node (lf 1135012671898681500) (lf 138550143057966) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 1089999768121016514) (lf 118760074313784) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3211529) (lf 972858890352525332) (lf 3211529) (lf 3211529))) (node (node (lf 1319063) (lf 131951059927056) (lf 1319063) (lf 1319063)) (node (lf 57730333745223) (lf 9298059838636526469184) (lf 57730333745223) (lf 57730333745223)) (node (lf 110016824881924623630434348) (lf 972888576562495562) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3424567) (lf 945849385739550762) (lf 3424567) (lf 3424567)))) (node (node (node (lf 614411) (lf 3260777) (lf 1062958370958917688) (lf 614411)) (node (lf 92487031319406406334308386) (lf 7084360458003596869660) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 50033618214931) (lf 105015977410568) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577781943) (lf 882803388063301640) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 927848736091652124) (lf 909834884653596740) (lf 1220629)) (node (lf 94905178124558541550600218) (lf 864793387331960876) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 67626206978123) (lf 129755190755366) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056891) (lf 81370034782228) (lf 1056891) (lf 1056891))) (node (node (lf 118757994471572) (lf 7084234350616960499728) (lf 118757994471572) (lf 118757994471572)) (node (lf 12953559201) (lf 9298023803242437673012) (lf 12953559201) (lf 12953559201)) (node (lf 7449927719) (lf 1004410481660166204) (lf 7449927719) (lf 7449927719)) (node (lf 3391763) (lf 1062947375842476070) (lf 3391763) (lf 3391763))) (node (node (lf 2214830097) (lf 810731499300421656) (lf 2214830097) (lf 2214830097)) (node (lf 58829979639883) (lf 9298077857433082495048) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211023) (lf 122609640210514) (lf 7584211023) (lf 7584211023)) (node (lf 3506497) (lf 8707836073776157229098) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 7453367409167124955186) (lf 1204357)) (node (lf 10847144907794593103878) (lf 7084369463003828371480) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1679437) (lf 131955086458956) (lf 1679437) (lf 1679437)) (node (lf 1657395039200723048) (lf 129757338239068) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9887797121271134814218) (lf 3228021) (lf 129749620686904) (lf 9887797121271134814218)) (node (lf 33538930286613) (lf 7600923335263932383260) (lf 33538930286613) (lf 33538930286613)) (node (lf 118761350267028) (lf 14966226952) (lf 118761350267028) (lf 118761350267028)) (node (lf 16712122584) (lf 909830483788398600) (lf 16712122584) (lf 16712122584))) (node (node (lf 99516339626117) (lf 13087653934) (lf 972888576361168970) (lf 99516339626117)) (node (lf 68723570860085) (lf 1135019264605519916) (lf 68723570860085) (lf 68723570860085)) (node (lf 1567320846287601692) (lf 1062954526829281322) (lf 1567320846287601692) (lf 1567320846287601692)) (node (lf 9445859000902036996286) (lf 972858889278521364) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1946378261) (lf 7895990169053459496976) (lf 1946378261) (lf 1946378261)) (node (lf 15369576645) (lf 9150449851752004452406) (lf 15369576645) (lf 15369576645)) (node (lf 7315742795) (lf 1004418178778546244) (lf 7315742795) (lf 7315742795)) (node (lf 3490079) (lf 909834881834975270) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1220741) (lf 3359063) (lf 972875383026942002) (lf 1220741)) (node (lf 4094009387) (lf 9150485864056349065240) (lf 4094009387) (lf 4094009387)) (node (lf 1695823) (lf 131956025983066) (lf 1695823) (lf 1695823)) (node (lf 16577880243) (lf 891794094777597960) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892706439) (lf 3539325) (lf 909830484996472892) (lf 13892706439)) (node (lf 65424633258023) (lf 113260167282716) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116164759) (lf 1004421474092253204) (lf 135804116164759) (lf 135804116164759)) (node (lf 16846315707) (lf 972886377069330440) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429659287) (lf 13087752250) (lf 1062968266563846232) (lf 14429659287)) (node (lf 139101174472891) (lf 7084387489496965791790) (lf 139101174472891) (lf 139101174472891)) (node (lf 942115) (lf 1062954527366152242) (lf 942115) (lf 942115)) (node (lf 3187075) (lf 882786897804951572) (lf 3187075) (lf 3187075))) (node (node (lf 846764701413228692) (lf 8855301925681393827856) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 118210990497927) (lf 9298023806540972556346) (lf 118210990497927) (lf 118210990497927)) (node (lf 9224444023324234301610) (lf 1004418178912763974) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440943) (lf 7785381926) (lf 3440943) (lf 3440943)))) (node (node (node (lf 40133315338247) (lf 3293533) (lf 103361878130744) (lf 40133315338247)) (node (lf 16174669969) (lf 918820090991181852) (lf 16174669969) (lf 16174669969)) (node (lf 13893181585) (lf 105013292728328) (lf 13893181585) (lf 13893181585)) (node (lf 8121147479) (lf 93462246801416) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570453523) (lf 981891930814890000) (lf 103361878491196) (lf 5570453523)) (node (lf 66524279119897) (lf 918833285130780716) (lf 66524279119897) (lf 66524279119897)) (node (lf 16711885015) (lf 12818251814) (lf 16711885015) (lf 16711885015)) (node (lf 68726792364093) (lf 6980075528) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 84628054144109948558278664) (lf 1080981571400237142) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 516151) (lf 100067638165556) (lf 516151) (lf 516151)) (node (lf 7047258181) (lf 6376095800) (lf 7047258181) (lf 7047258181)) (node (lf 3326217) (lf 1062930883168403476) (lf 3326217) (lf 3326217))) (node (node (lf 1269911) (lf 9298239956233342550032) (lf 1269911) (lf 1269911)) (node (lf 48933166948361) (lf 9298077853035035983936) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104127639757) (lf 111057654505546) (lf 139104127639757) (lf 139104127639757)) (node (lf 3309881) (lf 1062942977796014122) (lf 3309881) (lf 3309881)))) (node (node (node (lf 11476787339) (lf 3195245) (lf 111056849027128) (lf 11476787339)) (node (lf 100617462112403) (lf 8855247889082935050268) (lf 100617462112403) (lf 100617462112403)) (node (lf 12470404365078690807826) (lf 122608834625544) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 66528440393833) (lf 97862709297160) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 29139004497941) (lf 13087506460) (lf 972885278631592004) (lf 29139004497941)) (node (lf 103916399583387) (lf 1116994970222805036) (lf 103916399583387) (lf 103916399583387)) (node (lf 67626072629275) (lf 105014769418282) (lf 67626072629275) (lf 67626072629275)) (node (lf 1007727) (lf 6567806583544469602324) (lf 1007727) (lf 1007727))) (node (node (lf 6107144219) (lf 9150269686876188377104) (lf 6107144219) (lf 6107144219)) (node (lf 1597507) (lf 112162266251316) (lf 1597507) (lf 1597507)) (node (lf 16577781959) (lf 1004418178241675324) (lf 16577781959) (lf 16577781959)) (node (lf 3277077) (lf 108856349229094) (lf 3277077) (lf 3277077))) (node (node (lf 4362346513) (lf 900803493190008856) (lf 4362346513) (lf 4362346513)) (node (lf 99740291233316286277107722) (lf 9150548940839411433544) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7449731119) (lf 122609640308818) (lf 7449731119) (lf 7449731119)) (node (lf 3195205) (lf 93466273841194) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597575) (lf 3342667) (lf 8707746006181656166450) (lf 1597575)) (node (lf 58827026571307) (lf 8855256894083166552088) (lf 58827026571307) (lf 58827026571307)) (node (lf 59929625469003) (lf 9298276018015710412876) (lf 59929625469003) (lf 59929625469003)) (node (lf 1974511) (lf 129749620686943) (lf 1974511) (lf 1974511))) (node (node (lf 3154255887) (lf 3375481) (lf 7453367414664683094076) (lf 3154255887)) (node (lf 11363716799950966136882) (lf 9150449837458353291292) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 48934106587207) (lf 1004400583371014164) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615731) (lf 103361072824328) (lf 8389615731) (lf 8389615731))) (node (node (lf 6641530511650192507012) (lf 12080021539) (lf 111057654480970) (lf 6641530511650192507012)) (node (lf 35738221977645) (lf 16107044908) (lf 35738221977645) (lf 35738221977645)) (node (lf 778319) (lf 122607492333618) (lf 778319) (lf 778319)) (node (lf 8658067521) (lf 81371645542420) (lf 8658067521) (lf 8658067521))) (node (node (lf 2214830101) (lf 7379508356586416799760) (lf 2214830101) (lf 2214830101)) (node (lf 8412634141899923931268) (lf 112162400469046) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8255266891) (lf 122608700588100) (lf 8255266891) (lf 8255266891)) (node (lf 3227943) (lf 1062957271447273510) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1006706695) (lf 3539287) (lf 97864320254002) (lf 1006706695)) (node (lf 1351139265865949226) (lf 117657945423896) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 12322920488879339913230) (lf 138554572243056) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1126035163082014898) (lf 1062930883167813640) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 1140973577) (lf 3473791) (lf 945859282015502396) (lf 1140973577)) (node (lf 104465887019158) (lf 131951865233436) (lf 104465887019158) (lf 104465887019158)) (node (lf 9076798002144061571222) (lf 105013293416468) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9298289549712696230074) (lf 108859436351496) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429642887) (lf 963880284506996808) (lf 7785480284) (lf 14429642887)) (node (lf 106115557138589) (lf 7600977388355065577518) (lf 106115557138589) (lf 106115557138589)) (node (lf 1990885) (lf 97864320278578) (lf 1990885) (lf 1990885)) (node (lf 3252619) (lf 8707754996888236507156) (lf 3252619) (lf 3252619))) (node (node (lf 270363) (lf 109960827043856) (lf 270363) (lf 270363)) (node (lf 7896134315035445444742) (lf 112162668904506) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 68727060930661) (lf 108858631249990) (lf 68727060930661) (lf 68727060930661)) (node (lf 3162419) (lf 801734195918815274) (lf 3162419) (lf 3162419)))) (node (node (node (lf 40133852274697) (lf 3195235) (lf 972885277557686328) (lf 40133852274697)) (node (lf 16174817425) (lf 6641611578635998052380) (lf 16174817425) (lf 16174817425)) (node (lf 16174915729) (lf 14965587976) (lf 16174915729) (lf 16174915729)) (node (lf 7986667575) (lf 945849385739436040) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013707411) (lf 83567380365336) (lf 891820484533469252) (lf 12013707411)) (node (lf 11511308765289750364184) (lf 837769590141796396) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 16711885001) (lf 107758515421222) (lf 16711885001) (lf 16711885001)) (node (lf 139105067180221) (lf 7785480200) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 84628054252200188107194376) (lf 16107044931) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1564855) (lf 7379535397975390371892) (lf 1564855) (lf 1564855)) (node (lf 15906676933) (lf 129755190755384) (lf 15906676933) (lf 15906676933)) (node (lf 3293453) (lf 1062930883705405460) (lf 3293453) (lf 3293453))) (node (node (lf 1237135) (lf 6715317487938654404632) (lf 1237135) (lf 1237135)) (node (lf 13490512069) (lf 131954281152576) (lf 13490512069) (lf 13490512069)) (node (lf 1135039063399416036) (lf 1062972121162809418) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3440955) (lf 846770195413827626) (lf 3440955) (lf 3440955)))) (node (node (node (lf 909820593553129611) (lf 3342701) (lf 972892974139195448) (lf 909820593553129611)) (node (lf 133603213631667) (lf 8855256896282189807644) (lf 133603213631667) (lf 133603213631667)) (node (lf 16309215443) (lf 118753631862792) (lf 16309215443) (lf 16309215443)) (node (lf 66528306077753) (lf 103358120001544) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10182836929063844724740) (lf 107214866432044) (lf 1062957271447470148) (lf 10182836929063844724740)) (node (lf 7010609527555859234970) (lf 12885426220) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1126021967331868874) (lf 1004410480452206634) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2105591) (lf 801722101290909716) (lf 2105591) (lf 2105591))) (node (node (lf 85232590957988797898440714) (lf 7379400270195359711248) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 680003) (lf 117659824472116) (lf 680003) (lf 680003)) (node (lf 66527500755017) (lf 103361072848956) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424537) (lf 6174474278) (lf 3424537) (lf 3424537))) (node (node (lf 10805780625) (lf 1134990677302935576) (lf 10805780625) (lf 10805780625)) (node (lf 113813212455051) (lf 138551887888456) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040943791) (lf 118760074444888) (lf 16040943791) (lf 16040943791)) (node (lf 3342661) (lf 909824986230226994) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 286725) (lf 3293511) (lf 1062947375842525234) (lf 286725)) (node (lf 352291) (lf 7084360455804573614104) (lf 352291) (lf 352291)) (node (lf 120410416439435) (lf 113263388508236) (lf 120410416439435) (lf 120410416439435)) (node (lf 1974385) (lf 118760074543192) (lf 1974385) (lf 1974385))) (node (node (lf 3020136465) (lf 3457393) (lf 118753430536248) (lf 3020136465)) (node (lf 1089973376620322962) (lf 7527109337371195686940) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 8929206034056095482002) (lf 6980100104) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955258445950943320) (lf 118753161838600) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 99516339626131) (lf 548908) (lf 972886377337913414) (lf 99516339626131)) (node (lf 1548349) (lf 981894675969933356) (lf 1548349) (lf 1548349)) (node (lf 68725718605901) (lf 972882534281707562) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056431) (lf 8707664924895688933396) (lf 2056431) (lf 2056431))) (node (node (lf 12550627475) (lf 819734300642869264) (lf 12550627475) (lf 12550627475)) (node (lf 1613893) (lf 9298239976024551850036) (lf 1613893) (lf 1613893)) (node (lf 108807751488355205487820872) (lf 103361878417468) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3473693) (lf 891816085010481190) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1089541) (lf 3539279) (lf 909824987438334002) (lf 1089541)) (node (lf 129205167055019) (lf 7379562404179991855128) (lf 129205167055019) (lf 129205167055019)) (node (lf 7315497029) (lf 136353267253326) (lf 7315497029) (lf 7315497029)) (node (lf 7852679251) (lf 129755190820972) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956875) (lf 3187075) (lf 882808888842813500) (lf 9731956875)) (node (lf 12685058197) (lf 9150485866255372320796) (lf 12685058197) (lf 12685058197)) (node (lf 135804250415315) (lf 882786897200971796) (lf 135804250415315) (lf 135804250415315)) (node (lf 8255266907) (lf 972885277557686280) (lf 8255266907) (lf 8255266907))) (node (node (lf 5838675991) (lf 963877534855512118) (lf 972892976018292818) (lf 5838675991)) (node (lf 68723839311901) (lf 7379508373079091216430) (lf 68723839311901) (lf 68723839311901)) (node (lf 876645) (lf 1004413779524010034) (lf 876645) (lf 876645)) (node (lf 17249050865) (lf 7969840197942238478356) (lf 17249050865) (lf 17249050865))) (node (node (lf 51131384569877) (lf 100065222246416) (lf 51131384569877) (lf 51131384569877)) (node (lf 98530627489893313900199942) (lf 136351656640566) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906726091) (lf 1062972120760156228) (lf 15906726091) (lf 15906726091)) (node (lf 3244331) (lf 115454895603750) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4764852231) (lf 3391835) (lf 891816085010481208) (lf 4764852231)) (node (lf 11142328850567594819598) (lf 9150666008041444212760) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 13893165199) (lf 122608700391487) (lf 13893165199) (lf 13893165199)) (node (lf 112434676557187077582389300) (lf 107756703236104) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1204243) (lf 107212047745040) (lf 972880880585080892) (lf 1204243)) (node (lf 31339772813337) (lf 9298275991627431346204) (lf 31339772813337) (lf 31339772813337)) (node (lf 48934106505241) (lf 81371645599764) (lf 48934106505241) (lf 48934106505241)) (node (lf 68727732019261) (lf 115455700910088) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 31337759301641) (lf 1135019264605519907) (lf 31337759301641) (lf 31337759301641)) (node (lf 1135012671898730676) (lf 117659421818926) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1990891) (lf 107758515421240) (lf 1990891) (lf 1990891)) (node (lf 3326211) (lf 945837292588253204) (lf 3326211) (lf 3326211))) (node (node (lf 188431) (lf 9150512881256066826256) (lf 188431) (lf 188431)) (node (lf 48933166964805) (lf 9298276008120105762874) (lf 48933166964805) (lf 48933166964805)) (node (lf 68726792233005) (lf 945866978798223434) (lf 68726792233005) (lf 68726792233005)) (node (lf 3375413) (lf 846770192461004842) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1138699) (lf 3178857) (lf 972886377069330488) (lf 1138699)) (node (lf 32439150206995) (lf 95667980976156) (lf 32439150206995) (lf 32439150206995)) (node (lf 131955221397648) (lf 4228317192) (lf 131955221397648) (lf 131955221397648)) (node (lf 16577880279) (lf 93466273333256) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161240211) (lf 878301993364799516) (lf 909834883042984004) (lf 14161240211)) (node (lf 67623924949035) (lf 12214255660) (lf 67623924949035) (lf 67623924949035)) (node (lf 1794139) (lf 122610042732582) (lf 1794139) (lf 1794139)) (node (lf 1153060609606910140) (lf 882786895388786708) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 972865490711134356) (lf 1135043453861691459) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 96718788228421268288241696) (lf 105565196386356) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7986815079) (lf 14966227000) (lf 7986815079) (lf 7986815079)) (node (lf 3457297) (lf 93466273333286) (lf 3457297) (lf 3457297))) (node (node (lf 8191210140627507527822) (lf 9150287705672744402968) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663051) (lf 8043699260418551283784) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 115455097012306) (lf 1957999) (lf 1957999)) (node (lf 3408193) (lf 882798993238163498) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424585) (lf 8707709977384637136946) (lf 77978150488493595035746308)) (node (lf 15302295684) (lf 8855247886883911794712) (lf 15302295684) (lf 15302295684)) (node (lf 8634004080183119200394) (lf 9150548943038434689100) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13577380161132323242088) (lf 6980100188) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9887652997286160580612) (lf 3424627) (lf 6980075576) (lf 9887652997286160580612)) (node (lf 33538661834773) (lf 9297996768450533867548) (lf 33538661834773) (lf 33538661834773)) (node (lf 14564237461) (lf 129757338238984) (lf 14564237461) (lf 14564237461)) (node (lf 140754200477912) (lf 7785086984) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 10537345173) (lf 878304193596047406) (lf 1062958370959097926) (lf 10537345173)) (node (lf 68723839311931) (lf 1135017065582231596) (lf 68723839311931) (lf 68723839311931)) (node (lf 1567320846287716428) (lf 105014769811498) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 2023647) (lf 891794094777892884) (lf 2023647) (lf 2023647))) (node (node (lf 14698373275) (lf 9664036880) (lf 14698373275) (lf 14698373275)) (node (lf 11953940559313576148996) (lf 7527136373262611120182) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282196226605860044872) (lf 1004413780731969604) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3408159) (lf 103361072824358) (lf 3408159) (lf 3408159)))) (node (node (node (lf 172037) (lf 3277139) (lf 945853785262669874) (lf 172037)) (node (lf 128654538793098) (lf 9150449835259330035736) (lf 128654538793098) (lf 128654538793098)) (node (lf 130305886871749) (lf 131955757547606) (lf 130305886871749) (lf 130305886871749)) (node (lf 7718199347) (lf 81367618715656) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222795) (lf 3441021) (lf 891816087292264508) (lf 11745222795)) (node (lf 31339772698647) (lf 112160655638556) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415255) (lf 1004413777510744084) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980599003) (lf 107759924707336) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268893331) (lf 900827140340645946) (lf 118754235875416) (lf 10268893331)) (node (lf 68723570745373) (lf 6863008546213539004462) (lf 68723570745373) (lf 68723570745373)) (node (lf 942187) (lf 97862910967858) (lf 942187) (lf 942187)) (node (lf 17248952513) (lf 846758101591228436) (lf 17248952513) (lf 17248952513))) (node (node (lf 103914654638229) (lf 102264245534736) (lf 103914654638229) (lf 103914654638229)) (node (lf 118211393167559) (lf 7527136375461634375738) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846250187) (lf 909835982755938374) (lf 16846250187) (lf 16846250187)) (node (lf 3457325) (lf 118755041148966) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13355901063) (lf 3178845) (lf 103360267518008) (lf 13355901063)) (node (lf 1581231) (lf 837755296490553372) (lf 1581231) (lf 1581231)) (node (lf 16174932173) (lf 118760074371160) (lf 16174932173) (lf 16174932173)) (node (lf 13724936103172250566708) (lf 129749620146184) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 5570207763) (lf 900827137522073616) (lf 1062952873400959036) (lf 5570207763)) (node (lf 66524279136281) (lf 837768490630152236) (lf 66524279136281) (lf 66524279136281)) (node (lf 1549287205854838808) (lf 122606955348006) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 68727329366109) (lf 118754235842568) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 48932092846101) (lf 1080977173353726030) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564735) (lf 7084369478396991160372) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 118753631862840) (lf 1876069) (lf 1876069)) (node (lf 3227913) (lf 8707836061681529323540) (lf 3227913) (lf 3227913))) (node (node (lf 1319055) (lf 136349106503696) (lf 1319055) (lf 1319055)) (node (lf 48933166964745) (lf 112163071557696) (lf 48933166964745) (lf 48933166964745)) (node (lf 110016824868412175078228012) (lf 1004421477716131914) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3522871) (lf 972870983906426922) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2885804043) (lf 3309929) (lf 108859436351544) (lf 2885804043)) (node (lf 92487031301390908245950482) (lf 7379508363183486566428) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 63227757748243) (lf 107764957872136) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577650871) (lf 891810587452260360) (lf 16577650871) (lf 16577650871))) (node (node (lf 15944596496403) (lf 981870486713819164) (lf 945863680062013508) (lf 15944596496403)) (node (lf 103916399648939) (lf 900822184887795756) (lf 103916399648939) (lf 103916399648939)) (node (lf 51133398212635) (lf 129757338239014) (lf 51133398212635) (lf 51133398212635)) (node (lf 1056887) (lf 81370840088596) (lf 1056887) (lf 1056887))) (node (node (lf 1269787) (lf 7379382255796850196496) (lf 1269787) (lf 1269787)) (node (lf 17248559293) (lf 109963242962996) (lf 17248559293) (lf 17248559293)) (node (lf 7986798631) (lf 909832140706365500) (lf 7986798631) (lf 7986798631)) (node (lf 3178773) (lf 97864319909926) (lf 3178773) (lf 3178773))) (node (node (lf 4362346525) (lf 819738698689380376) (lf 4362346525) (lf 4362346525)) (node (lf 99740291233317385855918146) (lf 8043708267617806041160) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7584210991) (lf 1062964968028889170) (lf 7584210991) (lf 7584210991)) (node (lf 3522881) (lf 972870985785737258) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597573) (lf 3244363) (lf 7969876243231931924530) (lf 1597573)) (node (lf 10847144912192639614982) (lf 7379517368183718068248) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 51132458688581) (lf 136353133035596) (lf 51132458688581) (lf 51132458688581)) (node (lf 1657395039200706664) (lf 7785406556) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9887797121271134765060) (lf 3277173) (lf 7785480248) (lf 9887797121271134765060)) (node (lf 64325524332597) (lf 7896071240443822080028) (lf 64325524332597) (lf 64325524332597)) (node (lf 14094467220) (lf 105013292875796) (lf 14094467220) (lf 14094467220)) (node (lf 140754200477912) (lf 945859281344233480) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 10537312389) (lf 1080971124630487086) (lf 972888577166475338) (lf 10537312389)) (node (lf 33539064438813) (lf 13825065004) (lf 33539064438813) (lf 33539064438813)) (node (lf 1826911) (lf 1062972119015325738) (lf 1826911) (lf 1826911)) (node (lf 2105473) (lf 81370034929684) (lf 2105473) (lf 2105473))) (node (node (lf 51129237069845) (lf 95667175669776) (lf 51129237069845) (lf 51129237069845)) (node (lf 13490495621) (lf 9298023804341949300790) (lf 13490495621) (lf 13490495621)) (node (lf 7315742763) (lf 972885278027612228) (lf 7315742763) (lf 7315742763)) (node (lf 3522847) (lf 972885277557686310) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221666949) (lf 3408215) (lf 8707836078174203740210) (lf 13221666949)) (node (lf 59927477723179) (lf 112160387203096) (lf 59927477723179) (lf 59927477723179)) (node (lf 61028197556295) (lf 136354072559706) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846315731) (lf 945837291111350280) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892968591) (lf 3359103) (lf 909830485801779260) (lf 13892968591)) (node (lf 93696104730989123407855638) (lf 9298086840443081441308) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 81370236551188) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846250203) (lf 108857825738760) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282159251) (lf 1080971125435793466) (lf 118755041280088) (lf 12282159251)) (node (lf 103916399665309) (lf 102266258800686) (lf 103916399665309) (lf 103916399665309)) (node (lf 106994141370981130044981282) (lf 1062972119552196658) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195139) (lf 8707745989688981749780) (lf 3195139) (lf 3195139))) (node (node (lf 103364831715482) (lf 9150449830861283524624) (lf 103364831715482) (lf 103364831715482)) (node (lf 127008023109831) (lf 7896107285733515526202) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941613) (lf 972886377539240006) (lf 1941613) (lf 1941613)) (node (lf 3457327) (lf 129749620686886) (lf 3457327) (lf 3457327)))) (node (node (node (lf 40133852209159) (lf 3318163) (lf 891820483057057848) (lf 40133852209159)) (node (lf 1581201) (lf 10469343260) (lf 1581201) (lf 1581201)) (node (lf 16174932113) (lf 122605478772744) (lf 16174932113) (lf 16174932113)) (node (lf 8121147447) (lf 846770192460890120) (lf 8121147447) (lf 8121147447))) (node (node (lf 82814444134824463330082835) (lf 9663963152) (lf 1062952873937961020) (lf 82814444134824463330082835)) (node (lf 66524816023577) (lf 12080021548) (lf 66524816023577) (lf 66524816023577)) (node (lf 14564384921) (lf 14965735462) (lf 14564384921) (lf 14564384921)) (node (lf 114852675792889672658419772) (lf 129749620588552) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 84628054252200188107210772) (lf 14631329882) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 516143) (lf 9150404814656219037748) (lf 516143) (lf 516143)) (node (lf 7852630117) (lf 14966030392) (lf 7852630117) (lf 7852630117)) (node (lf 3178765) (lf 81371645837332) (lf 3178765) (lf 3178765))) (node (node (lf 1269903) (lf 9298275985030361579536) (lf 1269903) (lf 1269903)) (node (lf 57729259970569) (lf 113262583201856) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104396091621) (lf 122609103339594) (lf 139104396091621) (lf 139104396091621)) (node (lf 3326265) (lf 93466273447978) (lf 3326265) (lf 3326265)))) (node (node (node (lf 11476885643) (lf 3244397) (lf 111057654333496) (lf 11476885643)) (node (lf 133602945179827) (lf 9297969746852769595420) (lf 133602945179827) (lf 133602945179827)) (node (lf 12470512451469747699730) (lf 122609103093768) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 70926621122665) (lf 97863514603528) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 83417800140907063963435012) (lf 107214061027372) (lf 8707836088069808390212) (lf 83417800140907063963435012)) (node (lf 138001394393259) (lf 1135009369000722476) (lf 138001394393259) (lf 138001394393259)) (node (lf 104576584825608357357961242) (lf 122606955462698) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 974959) (lf 765693304271880212) (lf 974959) (lf 974959))) (node (node (lf 3959644179) (lf 9297843639466133225488) (lf 3959644179) (lf 3959644179)) (node (lf 565315) (lf 8855355988668131672116) (lf 565315) (lf 565315)) (node (lf 135255904018630) (lf 972882535489667132) (lf 135255904018630) (lf 135255904018630)) (node (lf 3293461) (lf 111055640920102) (lf 3293461) (lf 3293461))) (node (node (lf 10805813401) (lf 10200907800) (lf 10805813401) (lf 10805813401)) (node (lf 99740291233317385788735498) (lf 119860189937736) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194347) (lf 118760074346584) (lf 16175194347) (lf 16175194347)) (node (lf 3227973) (lf 1062942978333311018) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204363) (lf 3359055) (lf 882803391284674610) (lf 1204363)) (node (lf 58827831894059) (lf 9150404799263056248856) (lf 58827831894059) (lf 58827831894059)) (node (lf 6241755211) (lf 117661569302606) (lf 6241755211) (lf 6241755211)) (node (lf 17248952557) (lf 129757338239080) (lf 17248952557) (lf 17248952557))) (node (node (lf 5301739535) (lf 3424633) (lf 7969876248729490063420) (lf 5301739535)) (node (lf 11363716799950966136852) (lf 9298023790048298139676) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 103367511432038939215151174) (lf 81368088772628) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389615723) (lf 1062952873400696840) (lf 8389615723) (lf 8389615723))) (node (node (lf 1237015) (lf 12080144436) (lf 1062960569982353482) (lf 1237015)) (node (lf 35738221977629) (lf 16643981356) (lf 35738221977629) (lf 35738221977629)) (node (lf 1827035) (lf 860290894866645042) (lf 1827035) (lf 1827035)) (node (lf 8658034801) (lf 7231970434992514236436) (lf 8658034801) (lf 8658034801))) (node (node (lf 51129505521685) (lf 7527082309176361648144) (lf 51129505521685) (lf 51129505521685)) (node (lf 1630279) (lf 9150503894947532996662) (lf 1630279) (lf 1630279)) (node (lf 8255266859) (lf 107764958167108) (lf 8255266859) (lf 8255266859)) (node (lf 3260711) (lf 107759924707366) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1543577607) (lf 3178841) (lf 1062947375842918450) (lf 1543577607)) (node (lf 1433647) (lf 119856968712216) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 138555109113976) (lf 13893198023) (lf 13893198023)) (node (lf 68727597867123) (lf 81371645247496) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 2214731785) (lf 3506559) (lf 945859282820808764) (lf 2214731785)) (node (lf 135252682399922) (lf 136349911810076) (lf 135252682399922) (lf 135252682399922)) (node (lf 9076798002144061472918) (lf 122605479460884) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072701) (lf 945866977925742600) (lf 2072701) (lf 2072701))) (node (node (lf 14429905047) (lf 981894683016511560) (lf 129750157590620) (lf 14429905047)) (node (lf 139101174472885) (lf 112161863598126) (lf 139101174472885) (lf 139101174472885)) (node (lf 1876163) (lf 122607492825138) (lf 1876163) (lf 1876163)) (node (lf 3260675) (lf 891794097865015316) (lf 3260675) (lf 3260675))) (node (node (lf 270359) (lf 9150485859658302554128) (lf 270359) (lf 270359)) (node (lf 8486430125394151096454) (lf 9298077849736501100602) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68727060930637) (lf 122608834904134) (lf 68727060930637) (lf 68727060930637)) (node (lf 3227955) (lf 7231925411090868355114) (lf 3227955) (lf 3227955)))) (node (node (node (lf 9739988966106397196292) (lf 3228003) (lf 107758314094648) (lf 9739988966106397196292)) (node (lf 131954281660560) (lf 6715398554930970476572) (lf 131954281660560) (lf 131954281660560)) (node (lf 131955221430472) (lf 105014769303560) (lf 131955221430472) (lf 131955221430472)) (node (lf 16712130803) (lf 972870983906312200) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161191059) (lf 900827138058944536) (lf 891820485338775620) (lf 14161191059)) (node (lf 11511308769138242387992) (lf 864791188308672556) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 14564270233) (lf 122608700391462) (lf 14564270233) (lf 14564270233)) (node (lf 141304224653501) (lf 129750157590536) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 119307280507029) (lf 16107724912) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564847) (lf 102266661453876) (lf 1564847) (lf 1564847)) (node (lf 1941733) (lf 129757338239032) (lf 1941733) (lf 1941733)) (node (lf 3326221) (lf 93462246801446) (lf 3326221) (lf 3326221))) (node (node (lf 1564823) (lf 7084252369413516525592) (lf 1564823) (lf 1564823)) (node (lf 119310502125765) (lf 136352327729216) (lf 119310502125765) (lf 119310502125765)) (node (lf 1080994218402152652) (lf 111058459811914) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3506491) (lf 846770196219133994) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1946296331) (lf 3285391) (lf 115454895603768) (lf 1946296331)) (node (lf 837769598330101906) (lf 9150404801462079504412) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 14430134419) (lf 122610042732552) (lf 14430134419) (lf 14430134419)) (node (lf 66528305946681) (lf 107756703383560) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10182836931262867980292) (lf 109964249595948) (lf 1062957271447568452) (lf 10182836931262867980292)) (node (lf 9224227824150620029098) (lf 1116998268757737516) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 999919527894007962) (lf 891806191083634730) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2105583) (lf 6936777493816350752788) (lf 2105583) (lf 2105583))) (node (node (lf 10537361555) (lf 85771570872336) (lf 10537361555) (lf 10537361555)) (node (lf 1614019) (lf 119858847760436) (lf 1614019) (lf 1614019)) (node (lf 66528037642341) (lf 105015977771068) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473689) (lf 6979780646) (lf 3473689) (lf 3473689))) (node (node (lf 12953329817) (lf 6715398552731947221016) (lf 12953329817) (lf 12953329817)) (node (lf 129207314784459) (lf 9150666034429723279432) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040911055) (lf 122610042863704) (lf 16040911055) (lf 16040911055)) (node (lf 3162439) (lf 945853783786061874) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155655) (lf 3342663) (lf 97864319959090) (lf 155655)) (node (lf 417827) (lf 7379508360984463310872) (lf 417827) (lf 417827)) (node (lf 129207314768011) (lf 8855365009061525962828) (lf 129207314768011) (lf 129207314768011)) (node (lf 62129856946281) (lf 118755041206360) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5167620113) (lf 3482023) (lf 118754235842616) (lf 5167620113)) (node (lf 1482805) (lf 7896044218846057807900) (lf 1482805) (lf 1482805)) (node (lf 14564352197) (lf 14966128648) (lf 14564352197) (lf 14564352197)) (node (lf 113643749955258445950943288) (lf 6174474248) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10537312403) (lf 1597484) (lf 972886378143219782) (lf 10537312403)) (node (lf 35738222026805) (lf 13422362668) (lf 35738222026805) (lf 35738222026805)) (node (lf 51133398229021) (lf 972870984376451114) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056415) (lf 801722105317441556) (lf 2056415) (lf 2056415))) (node (node (lf 14698111123) (lf 864770297587662864) (lf 14698111123) (lf 14698111123)) (node (lf 11953940561512800755778) (lf 7084387493895012302902) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 13282196226605860044900) (lf 891820484734795844) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3490077) (lf 945859281344233510) (lf 3490077) (lf 3490077)))) (node (node (node (lf 73733) (lf 3162451) (lf 909824988243640370) (lf 73733)) (node (lf 129204361715851) (lf 7527136356769936703512) (lf 129204361715851) (lf 129204361715851)) (node (lf 7315628109) (lf 138552290541646) (lf 7315628109) (lf 7315628109)) (node (lf 7852679219) (lf 129750157590623) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731956871) (lf 3219847) (lf 7453376421863937851452) (lf 9731956871)) (node (lf 103366241173652) (lf 9298059818845317169180) (lf 103366241173652) (lf 103366241173652)) (node (lf 119311441748119) (lf 1004410478975811604) (lf 119311441748119) (lf 119311441748119)) (node (lf 8255135803) (lf 107758314094600) (lf 8255135803) (lf 8255135803))) (node (node (lf 3691175955) (lf 13087719478) (lf 115455700992082) (lf 3691175955)) (node (lf 33538661785629) (lf 7527082325669036064814) (lf 33538661785629) (lf 33538661785629)) (node (lf 942181) (lf 1004418177570586674) (lf 942181) (lf 942181)) (node (lf 17249050817) (lf 846758099980615700) (lf 17249050817) (lf 17249050817))) (node (node (lf 6241624093) (lf 9150404794865009737744) (lf 6241624093) (lf 6241624093)) (node (lf 98531217785703672605851654) (lf 138550679928886) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726059) (lf 107764958265412) (lf 15906726059) (lf 15906726059)) (node (lf 3309867) (lf 115456506216486) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4764917767) (lf 3440987) (lf 909830483788398648) (lf 4764917767)) (node (lf 11745452175) (lf 9298275989428408090648) (lf 11745452175) (lf 11745452175)) (node (lf 16040714383) (lf 122609103093823) (lf 16040714383) (lf 16040714383)) (node (lf 13724936103172250681396) (lf 111055640772616) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1543675923) (lf 878297594512916496) (lf 8707836083671761879100) (lf 1543675923)) (node (lf 66524279136309) (lf 819750793317302316) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426882073) (lf 81371645861908) (lf 66526426882073) (lf 66526426882073)) (node (lf 70926889558125) (lf 1062964968028782600) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 18143619751945) (lf 963883583041880142) (lf 18143619751945) (lf 18143619751945)) (node (lf 1135012671898730652) (lf 131953073193006) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1925315) (lf 122608700391480) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 945837293393559572) (lf 3350935) (lf 3350935))) (node (node (lf 86441664369572614215221262) (lf 117657408552976) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 57729259987013) (lf 109964048269376) (lf 57729259987013) (lf 57729259987013)) (node (lf 110016824881924623630630988) (lf 1004418179181199434) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3424565) (lf 882798990016839722) (lf 3424565) (lf 3424565)))) (node (node (node (lf 221195) (lf 3211625) (lf 108857825738808) (lf 221195)) (node (lf 63225610002451) (lf 6715425576528734748700) (lf 63225610002451) (lf 63225610002451)) (node (lf 131955087179920) (lf 12818251784) (lf 131955087179920) (lf 131955087179920)) (node (lf 16577880247) (lf 97860293378056) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161436819) (lf 878304192388087836) (lf 909834883848290372) (lf 14161436819)) (node (lf 94902964506261946789871642) (lf 1116992771199516716) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 51133398278219) (lf 14966030374) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105000063164) (lf 891794094777745428) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 118757524684948) (lf 6641512492847125954576) (lf 118757524684948) (lf 118757524684948)) (node (lf 11806492703664705601568) (lf 8855301945472603127860) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047274567) (lf 882810542942093372) (lf 7047274567) (lf 7047274567)) (node (lf 3490065) (lf 97860293378086) (lf 3490065) (lf 3490065))) (node (node (lf 1318945) (lf 9297861658262689251352) (lf 1318945) (lf 1318945)) (node (lf 50033081294923) (lf 112163608428616) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584211051) (lf 122609640112210) (lf 7584211051) (lf 7584211051)) (node (lf 3440961) (lf 891806191687614506) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1106053) (lf 3539273) (lf 846774594265645106) (lf 1106053)) (node (lf 56628003266567) (lf 9150395792063801491480) (lf 56628003266567) (lf 56628003266567)) (node (lf 8634058123378647646346) (lf 119860458373196) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1657386792662171752) (lf 14966128732) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9887797112474236436484) (lf 3178869) (lf 129749620588600) (lf 9887797112474236436484)) (node (lf 64325524299827) (lf 7379562406379015110684) (lf 64325524299827) (lf 64325524299827)) (node (lf 14497235140) (lf 12818743304) (lf 14497235140) (lf 14497235140)) (node (lf 17181909238) (lf 882808885621522440) (lf 17181909238) (lf 17181909238))) (node (node (lf 10268876933) (lf 900827139535339566) (lf 1062958370959196230) (lf 10268876933)) (node (lf 33539064504365) (lf 13690830892) (lf 33539064504365) (lf 33539064504365)) (node (lf 1567303803656044572) (lf 93465468461098) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 2023615) (lf 909808493555810324) (lf 2023615) (lf 2023615))) (node (node (lf 8043618171440365453450) (lf 1116971880478507024) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11953940561512599404548) (lf 105565330604086) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13282196226605860028488) (lf 945863686705791044) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3440927) (lf 1062952873400696870) (lf 3440927) (lf 3440927)))) (node (node (node (lf 565253) (lf 3293523) (lf 945853786067976242) (lf 565253)) (node (lf 128655344099466) (lf 9298023787849274884120) (lf 128655344099466) (lf 128655344099466)) (node (lf 15906480325) (lf 136353804124246) (lf 15906480325) (lf 15906480325)) (node (lf 111830139851395719213236274) (lf 846758097832804360) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 13892706443) (lf 3473789) (lf 8707755018878469062716) (lf 13892706443)) (node (lf 65424767508519) (lf 8855355975473992138780) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116164807) (lf 1004418175557320724) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980598971) (lf 909835981346619400) (lf 16980598971) (lf 16980598971))) (node (node (lf 10268893319) (lf 927848738104918074) (lf 1062968266563747928) (lf 10268893319)) (node (lf 106115557187765) (lf 7084369475098456277038) (lf 106115557187765) (lf 106115557187765)) (node (lf 876579) (lf 122607492628530) (lf 876579) (lf 876579)) (node (lf 1157563659344281792) (lf 7305793440084505690132) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 846764701413228692) (lf 7379562399781945344016) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 113812943986823) (lf 105565599039546) (lf 113812943986823) (lf 113812943986823)) (node (lf 16846250155) (lf 1004413780866187334) (lf 16846250155) (lf 16846250155)) (node (lf 3359023) (lf 6980075558) (lf 3359023) (lf 3359023)))) (node (node (node (lf 108861718642823) (lf 3244381) (lf 103361072824376) (lf 108861718642823)) (node (lf 1433745) (lf 864776894657429532) (lf 1433745) (lf 1433745)) (node (lf 13893214353) (lf 14966128703) (lf 13893214353) (lf 13893214353)) (node (lf 2023543) (lf 7784939528) (lf 2023543) (lf 2023543))) (node (node (lf 5570224147) (lf 927848735286345744) (lf 103361878392892) (lf 5570224147)) (node (lf 35737953542169) (lf 864790088797028396) (lf 35737953542169) (lf 35737953542169)) (node (lf 1549304248486395928) (lf 105015306240038) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 68727329366077) (lf 1062968266563715080) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 31338296188937) (lf 1135020368882270286) (lf 31338296188937) (lf 31338296188937)) (node (lf 532543) (lf 7379517383576880857140) (lf 532543) (lf 532543)) (node (lf 7315726437) (lf 122610042732600) (lf 7315726437) (lf 7315726437)) (node (lf 3260681) (lf 972858891157831700) (lf 3260681) (lf 3260681))) (node (node (lf 1564833) (lf 138548129792016) (lf 1564833) (lf 1564833)) (node (lf 57729259986953) (lf 8855355995265201438784) (lf 57729259986953) (lf 57729259986953)) (node (lf 110016824881924623227781164) (lf 111057050501194) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3178809) (lf 93464662835242) (lf 3178809) (lf 3178809)))) (node (node (node (lf 2885902347) (lf 3342697) (lf 945866977925742648) (lf 2885902347)) (node (lf 92487031319405306755432466) (lf 7527082315773431414812) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 63228026183699) (lf 107758515421192) (lf 63228026183699) (lf 63228026183699)) (node (lf 9150697582724241866934) (lf 909824986230177800) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 29138736029715) (lf 10469269532) (lf 8707809066472044118084) (lf 29138736029715)) (node (lf 103916399648923) (lf 918836583665713196) (lf 103916399648923) (lf 103916399648923)) (node (lf 67626072694859) (lf 12818743334) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056879) (lf 1062930883167961108) (lf 1056879) (lf 1056879))) (node (node (lf 1946378259) (lf 83572547584016) (lf 1946378259) (lf 1946378259)) (node (lf 17248559265) (lf 8855337974269622157364) (lf 17248559265) (lf 17248559265)) (node (lf 6912794663) (lf 909830485197799484) (lf 6912794663) (lf 6912794663)) (node (lf 3195157) (lf 103358120001574) (lf 3195157) (lf 3195157))) (node (node (lf 2214797329) (lf 837753097467297816) (lf 2214797329) (lf 2214797329)) (node (lf 99739700883462732043010058) (lf 113263120072776) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449960527) (lf 1062972121699680338) (lf 7449960527) (lf 7449960527)) (node (lf 3547567) (lf 93465468436522) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3260747) (lf 882803389674061874) (lf 1138823)) (node (lf 1400875) (lf 7527091320773662916632) (lf 1400875) (lf 1400875)) (node (lf 59928551710789) (lf 138552156323916) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194349) (lf 14966227036) (lf 16175194349) (lf 16175194349))) (node (node (lf 9887797121271134814212) (lf 3309941) (lf 129750157590584) (lf 9887797121271134814212)) (node (lf 64325255864341) (lf 105563585773596) (lf 64325255864341) (lf 64325255864341)) (node (lf 14497120404) (lf 122605478920212) (lf 14497120404) (lf 14497120404)) (node (lf 17181909208) (lf 972880879511109640) (lf 17181909208) (lf 17181909208))) (node (node (lf 12147990677) (lf 878304193998700596) (lf 8707836091368343273546) (lf 12147990677)) (node (lf 68723570860077) (lf 14362001452) (lf 68723570860077) (lf 68723570860077)) (node (lf 778331) (lf 122606955954218) (lf 778331) (lf 778331)) (node (lf 8658067577) (lf 81370840236052) (lf 8658067577) (lf 8658067577))) (node (node (lf 4093878299) (lf 6715425569931664982032) (lf 4093878299) (lf 4093878299)) (node (lf 15369609413) (lf 109963377180726) (lf 15369609413) (lf 15369609413)) (node (lf 7449960523) (lf 1004421477313478724) (lf 7449960523) (lf 7449960523)) (node (lf 3162407) (lf 107758314094630) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1613957) (lf 3424599) (lf 972875383832248370) (lf 1613957)) (node (lf 7315234859) (lf 9150503878454858579992) (lf 7315234859) (lf 7315234859)) (node (lf 43435743043599) (lf 138553095848026) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846315699) (lf 81370034634760) (lf 16846315699) (lf 16846315699))) (node (node (lf 7600842263877932630150) (lf 3383707) (lf 8707773033276978577468) (lf 7600842263877932630150)) (node (lf 93696104730989123407757334) (lf 117658213859356) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061571270) (lf 122605479362580) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846250171) (lf 108858631045128) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429642899) (lf 13087801408) (lf 1062968267100749912) (lf 14429642899)) (node (lf 139100906021045) (lf 105564793733166) (lf 139100906021045) (lf 139100906021045)) (node (lf 1892581) (lf 97864320016434) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 882786898610257940) (lf 3219847) (lf 3219847))) (node (node (lf 103364630364308) (lf 9298023783451228373008) (lf 103364630364308) (lf 103364630364308)) (node (lf 118211393151111) (lf 109963645616186) (lf 118211393151111) (lf 118211393151111)) (node (lf 68727060930667) (lf 108858027245638) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506479) (lf 7785480230) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13745036271621) (lf 3514795) (lf 909834881834975288) (lf 13745036271621)) (node (lf 1974465) (lf 1116978477548273692) (lf 1974465) (lf 1974465)) (node (lf 16174915785) (lf 12818104328) (lf 16174915785) (lf 16174915785)) (node (lf 7986896983) (lf 882798990016725000) (lf 7986896983) (lf 7986896983))) (node (node (lf 10134659219) (lf 13087408144) (lf 7453376426261984362564) (lf 10134659219)) (node (lf 11511056563710617616408) (lf 1080962874132037676) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 136903762043081) (lf 105015977410598) (lf 136903762043081) (lf 136903762043081)) (node (lf 114852675792889672658288700) (lf 7785381896) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 84628054252196339615170568) (lf 1117012562409111587) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1581247) (lf 9297978767246163886132) (lf 1581247) (lf 1581247)) (node (lf 7315693637) (lf 12818645048) (lf 7315693637) (lf 7315693637)) (node (lf 3244301) (lf 1062930883168501780) (lf 3244301) (lf 3244301))) (node (node (lf 1564827) (lf 702645107706527768) (lf 1564827) (lf 1564827)) (node (lf 57730333745161) (lf 117660629778496) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104396091597) (lf 1062960575552520266) (lf 139104396091597) (lf 139104396091597)) (node (lf 3359035) (lf 7231970447087142141994) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13624369291) (lf 3260781) (lf 1062960569982206008) (lf 13624369291)) (node (lf 102816485367955) (lf 7084369465202851627036) (lf 102816485367955) (lf 102816485367955)) (node (lf 12470512453668770955282) (lf 122609640030216) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 70926621122649) (lf 1062947375842476040) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 10182728842672787832836) (lf 107214463729708) (lf 972885279436898372) (lf 10182728842672787832836)) (node (lf 102816351084699) (lf 900825483422728236) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825608357357895706) (lf 882810541734133802) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 115457138689183988937637950) (lf 765693307493105684) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3959644171) (lf 6641530507245635469328) (lf 3959644171) (lf 3959644171)) (node (lf 581699) (lf 9298077846437966217268) (lf 581699) (lf 581699)) (node (lf 66528037642343) (lf 105015977672764) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326229) (lf 115454224302118) (lf 3326229) (lf 3326229))) (node (node (lf 10805813393) (lf 1080947480969183256) (lf 10805813393) (lf 10805813393)) (node (lf 120410416455883) (lf 131954818023496) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194319) (lf 118753631895640) (lf 16175194319) (lf 16175194319)) (node (lf 3260741) (lf 846774590507515954) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597579) (lf 3408207) (lf 891810588928819250) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 9297978751853001097240) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7315497035) (lf 9150548944137946316878) (lf 7315497035) (lf 7315497035)) (node (lf 1974509) (lf 12818743400) (lf 1974509) (lf 1974509))) (node (node (lf 5301723147) (lf 3449251) (lf 882808887232200764) (lf 5301723147)) (node (lf 12685058227) (lf 7527172387765978988572) (lf 12685058227) (lf 12685058227)) (node (lf 103367511432038939215151126) (lf 105013293023252) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389615707) (lf 103361878130696) (lf 8389615707) (lf 8389615707))) (node (node (lf 1677910035) (lf 13087703092) (lf 1062960569982451786) (lf 1677910035)) (node (lf 68723839311925) (lf 16912449580) (lf 68723839311925) (lf 68723839311925)) (node (lf 1827031) (lf 882810542271004722) (lf 1827031) (lf 1827031)) (node (lf 8658034753) (lf 7305757411287486660628) (lf 8658034753) (lf 8658034753))) (node (node (lf 6241394717) (lf 98965710602256) (lf 6241394717) (lf 6241394717)) (node (lf 47834058006599) (lf 113261912113206) (lf 47834058006599) (lf 47834058006599)) (node (lf 7181262891) (lf 107759119622212) (lf 7181262891) (lf 7181262891)) (node (lf 3309863) (lf 945864778902454310) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617319431) (lf 3211609) (lf 97864320352306) (lf 2617319431)) (node (lf 25841409253391) (lf 131951596797976) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040714443) (lf 9298276037806919712880) (lf 16040714443) (lf 16040714443)) (node (lf 68727597867109) (lf 93461307244552) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1224996691971784712) (lf 3539327) (lf 8707809062073997606972) (lf 1224996691971784712)) (node (lf 1107989974220161174) (lf 138548935098396) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9076798001593970114710) (lf 1062954525352886292) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727732084845) (lf 1062960569982205960) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 7896026202252887867526) (lf 13423370312) (lf 129750157590632) (lf 7896026202252887867526)) (node (lf 139101174472861) (lf 8855355985369596788782) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925351) (lf 105015977410616) (lf 1925351) (lf 1925351)) (node (lf 3285391) (lf 909808495569223700) (lf 3285391) (lf 3285391))) (node (node (lf 270351) (lf 112159850332176) (lf 270351) (lf 270351)) (node (lf 8486466154191170060422) (lf 131953878499386) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68727060930605) (lf 1062958370959122502) (lf 68727060930605) (lf 68727060930605)) (node (lf 3277107) (lf 7305712387385840779306) (lf 3277107) (lf 3277107)))) (node (node (node (lf 79791760533807327459983364) (lf 3260771) (lf 107759119401016) (lf 79791760533807327459983364)) (node (lf 1466419) (lf 7084333436405832597532) (lf 1466419) (lf 1466419)) (node (lf 113263389507728) (lf 105015306240008) (lf 113263389507728) (lf 113263389507728)) (node (lf 16712130791) (lf 93464662720520) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013723795) (lf 13087473688) (lf 8707755023276515573828) (lf 12013723795)) (node (lf 1531963) (lf 900819985864507436) (lf 1531963) (lf 1531963)) (node (lf 16711884953) (lf 122608834625574) (lf 16711884953) (lf 16711884953)) (node (lf 140754468946156) (lf 801722100888158228) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 119307817394325) (lf 16644595832) (lf 119307817394325) (lf 119307817394325)) (node (lf 1581121) (lf 9297996781644673400884) (lf 1581121) (lf 1581121)) (node (lf 1876165) (lf 7785144376) (lf 1876165) (lf 1876165)) (node (lf 3375377) (lf 846770192460890150) (lf 3375377) (lf 3375377))) (node (node (lf 1826967) (lf 7379400274593406222360) (lf 1826967) (lf 1826967)) (node (lf 14564270279) (lf 138551351017536) (lf 14564270279) (lf 14564270279)) (node (lf 1135039063399416012) (lf 122609103437898) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3522875) (lf 7305793452179133595690) (lf 3522875) (lf 3522875)))) (node (node (node (lf 3020038155) (lf 3375473) (lf 115455700910136) (lf 3020038155)) (node (lf 1089973376620331187) (lf 9297978754052024352796) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 16309248211) (lf 6376095752) (lf 16309248211) (lf 16309248211)) (node (lf 70926621024313) (lf 108856349229064) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 10182836931263069331460) (lf 117660831105068) (lf 107759925002308) (lf 10182836931263069331460)) (node (lf 9224227824150620029082) (lf 1135012667535654956) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1126021967331868826) (lf 1004411579963850794) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2105567) (lf 7231925398996240449556) (lf 2105567) (lf 2105567))) (node (node (lf 10537361547) (lf 9150287701274697891856) (lf 10537361547) (lf 10537361547)) (node (lf 1630403) (lf 131953475846196) (lf 1630403) (lf 1630403)) (node (lf 62129454227529) (lf 122608163815484) (lf 62129454227529) (lf 62129454227529)) (node (lf 3490073) (lf 129749620293670) (lf 3490073) (lf 3490073))) (node (node (lf 12953329809) (lf 6862972505321892069400) (lf 12953329809) (lf 12953329809)) (node (lf 120410282221707) (lf 9298239987019668127816) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040911023) (lf 1062968272133914712) (lf 16040911023) (lf 16040911023)) (node (lf 3211591) (lf 972875381952938034) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p34790 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bcc54d8a8b0612295a90dc3e3087a0f02579d21b15fa0c2c57942ff86b20bfa912c1c903a60582911c1d103be0582910d21d03ea074c0d9521f850a008c1118189060109b6103826ca43b07d40b0521b862a0c845d852198d5e0bfa90bc72706e148562b380410b16484e031921190da1d4642a8750a2ef0d5c0fe833d06e11ebe8bb87ae8c53026c122456d8ada18a41598535042a1d1c431520f83ee483619c920886030d64180520b86b21abc1805209830206d2903c5b100f208ba902c7170c821b5a502ca05220d480e2a9858aa40317fc2fd854aa20f08140348220937326e454f80851601436688390f3079e43628cdc2372335441e1ea83c9220d47fe4e691fd810a2af28fdc4c917e12da626384c517f12d564f28973010a27e25a6c3d50aa60e32502d16d0ea9280e5098a03140a2d3416a8b54940b0b241668b689407284c5078a03059628128fcc033023547de38186f90d2947d609984baa3e7107420c90faa3e300bc1c751ef840a01c4110438f8aae0e3a8cdc4250aae16541ba820500d200bc8cd47f990aa1fe28f6c1c903a605a23bac8550ee947ae1ba84230346464439f91e98ff61dde3f087768d7714fc2a086baa3cf1c9c37251e58bda0d5404d8242a3c71c6434f85bd0a0a1b6430888a9115622028f0c5ed0b7e18428efc71b06c947762aa86cf0b99476e31380cb01f609b48ecd1d10ed9475e1bf85210a3e0f028eac15102963c2a8e9c14b01f5474645287ba82d705ac2df85c1182d05ae58785bd163d059e0b381cb02d5473e0738484856b0d4c15a51cd8e6e1fca8e5c02b071547260c1817f0815471e3f191c5916e1eba8e1c1fd238304cc0b451bb8c2646e68bb881ca36f1aac354854aa36b16b420486b10a95467e35686e4a32b05cc27b48758bda184a433c5a50bb91ff609887a383fa05a23cbc6a702f20ba22fac3590d6e17d438941b98c72039c14041b7836e07240dc474b8a6a46e42e6473f8522032c07e473b8ade01241d44737914e1d2a288c511210d1cce3f8838c8a233a142af905b07aa1e8c288907106f215342ae9089082e0e2c3fa873b10ea164c399873f0b8d1cce2a6908b1d0a1e8c28890710aba42242af905b07aa0de420b838b0fe21ccc42c87f30e6e219c7bc82030ad246dc31e858a8d2f1abc38946938d2e1bec349473f8ffa15748448e850abe416c1ea87a30a2241c41bc854d082e0e2c3f8873310b21e5c845853b04161cfc7bc8577007e08548db82a90c4e46d41408ffe8ffb080c7bc473f8a9a3a143d1851120e20de42af905b07aa1574844841707161fdc39f88950fe61cdc433915d21151e8e01587fc8a231e8c29e85390a220dd41bb905b20ca10a421e840ca3271c9436f45118a221ff62af905a8a231e8c742853d0a720f548c987f10e661ff4288919f082114461c28497232a104c272908521161e8c74283d523261fdc39f88950fea1cec42787f30e6e1d2c3f88733104e144406291b501ba11dc83d45119d0a422c2a6853d0aba00cc84480230d9a00e428891bb00c606440a0811aa3770a1c151864b2333189c7ff51958f463a141ea91930fe21ccc3fe853d0a72467c20651938a9a0e323d1ce850a9a009c2af905b06ea0f541c691930fea1cec43a87f10e6621643d1855f20b60dd403c8fcd232a0814032801d211610942ca91bb23323ffa8dfc6cd084e17328ded1730fe146ee2a6853b0b9a088436782df20960a7c141438786ea0e1a8dcc871114a21628dbc3790b2614d28dac6250c4e41ec0738ffea3671b3432551b186ea0e3a8d7c595046e17228d6c6cf0b9546ae1c591a98b9a469e3fa91a5913221d28d1c53904594686367864aa33f10cc21e90650ace01041d3519d8e7e2254325519b84421e8c39987f1071d4666103854d0c4e14d42b48f78a32f19b409e82bea32b08dc8c9c55d2111204640888a50fe146462ac8031071d463e31b86b90505463606680fca31719b409e84ba8ee721f43b95189902222943aa51878d1646163bf88571141460e35684fe8b9f0e048c145cb8b9e14942e551838b6201e42064f07853e3c1a8bec6b705f90016002800322f9035e06c80d703c946063dd88a5111d45be8b78796a2ff0df41ed843d073614e420646e98a42180422446e78dce1be4374517d8c4e09b23d0c13102c11d1e3a387a0a2f71e7c402c855100945e637b8613116a45de45b887ea2eb229440851738e661ff28b8c7fd22df2294432516d914a1e8a8b5c7ff102545a609981e48fab1d1c3ea51678f9e0b6a8b2c865111e4572416c73f1059458e2b383a6a2c3162c8afc73710cd45762c5852b0c851efe39f87be8fff1cdc3ff515b902a22644155159902222944384799914e1e6240cc55f0aba43f23a1c7431031455e4528796a2ab171c43a873b1126192a3dec7bd0f4b22643d251538ad2162a3b2c8870ec9178e09b813b0045177e2f185390bbd454609c813500452e4e097812d0045287604d80be86cf0d3c1b34a13943a2e4c16982c714252e4e50e8b93058a28b250ec2d105860b3c50e514f877e112c1e0514d8396074c0da514ba296417420c9072a29710742119056a293452483b842520ad452620f841920c1451e212909aa28b07340ea81b4a287109421190cc9d670f1c1ea83d11d65450638086f903020bfa1c4c375071144be2128423225d) (ReplayFast.packedGroup 6 0xc6495652db8246056296cc769101d4b5e3b2878a903f211440f52d590fe18423b1c763017d4b4e0c0920aa5a31bec16052bd8bda209440e87b910fe4af48f252cf8df61c0c37252cd8b9a4b2e3ae887aa593207421c52c78cca1c4a962c3e7258717cc21c46338c661c4a960c5f304854afe0fc9208a57b08dc30852bb8066083295cc7430f1d4ade35b8300a56b11e427f8703097549be192926ea5671c2c12552b1842e47928f3c6af23cd4abe0b892ad8d420baa955c5a7045545a628f9168a5531c6c953c3670db24a9643e87e4a5471ab493652a19046217a94fc85d253b20dc250529b80b602fa94cd207252f02d41255295821a059a949c11503614a462f6927b8e4249ea3b1c77b0ec54a3e0ed816089ef1a9c1f384f6a51b0d94945d1f302b14a268a882c0a50f028c21d52858d72140a941c65b02561282940c09d08760f3c309527f8a760a0293ec1b9060549ee9319279a42a1842459c18d0a011e263c488b2a4ef05e435382eaa4eb04c4160527387ee13f2938c12502b149be38d8366a4db060c280526b8bd610e2934c1730a121a7c27b526783ea04340d8526587f601ea8f8c6a1117a17b410c887f238a1f5c8f882428ddf0fdc30ac18d0d721402307c6150dde183a931c1ed24c31c841b3525f8ece1faa92ec7ad0fd1496e2ec86dea4b31cc43b680faa4af221430952338d5a140290dc5eb073e10ea90ac7ed111547ce3bf87eaa3e3070c17551b5a36a02fa8f5c81d0ebd47863bb87908f0b1d943c251df905a1fda8edc1db02d1474e3fc878ea3971d043c751bf838e217a8dac769111546ce2ac924aa3570eb425e48998d3e22628cac09d017d45fe073863905051b5e36b85550db11cce2ac8732a2cb0e0490d516386ea46aa8aec55122b915b6101856ca29f0f3c90a4f07840e476a5a6c55122c922fe01491d2917b1c648f048bb8aaa46ca45cc555237d22de28e9232916b107c8f948ab884a47c2454c02b169918a61aa8628914f0d3c8ef438f86ea0e3a452c3752395227e01891ea9133145c8ca489586ee458a446c38123691cfe018873e910f1c8c3714857854a3c1a42ac42922fd0da61a7836884870d541214221840a088210fc205043d0fd61bc83f487470ddc1d143a986ee0ea215bc353056d085610182148427080c109424586aa09121f8c37907e109be103826e84d7081c1354365869e0d921b1c34f06c50d861a7836090930dfc8a7438b86ea0e2a3f7c031071111d61bd8474874b0ddc1d243a786ee0e9a1d5c377075511c61bd847088e70dec23944f78a2e13da21cc51b08711e0e3f787828fdb1fbc3f647df8fde1f7a3e6c7ef0f991ee63f787b88f031fbc3c047698fde1da20e3c857038d1e1e42b87869047215c41147e190ae21223b3c8570ecd1dfe42b877e801b1f84006475d8fc21d723a9c7e10ea51f0e3f087c28e8321543a0485390aa214a421c85510851d6e42a875a905f21544174885910e22123dac8870f691eb644387ac8c5f227c31747c7913e1f1a41bc89f106d203644f880c81ab22ac06a487d915622a2422c8ab10891f6645587d88f5322ac3d4485b916e216a3a2c8b70e8920ce45b8832903b22dc40e47d7916e1f5a3e4c8b70f91218e43e889490a321f4428484190fa21023e8c87d0fa1213e44c884e902b226440a475791321d5a41fc8a7107d1e4e452879282f722940bd4731914a1cc2413c8a5104d1bde45d86f690c322fc37b485f917a1bda42ec8b90ded216e45a86f68c5f2234317453590be14d242cc85d0a691e5642d85348f27216429a479190c614d23c7c8610a69071e3c981c68f171e440e347838f2a071a3b5c78f038d1d163c581c682f71e0c0bd40d58ed60352006c74500191d063a0800c8e7b1cf400647398e72003239ac73500191cc6398800ca4ab10f420842e786a20b9a174c35105d10bae1a882ea89eb145c27a449d8a32127224fc519093d128628c84a08877146c21d43ef86f20fba1f9c37907e50fb61bc83ec88ef0dec23b523b8a3a48ea917c359245d460e28e9182a42f0d5c90b51f58a3e47d290cc359243147be2cf91eea3930e048e451cf8c72473a8c8c37523211e5e1a887968e770ddc39d517d86b245f2125c35d04951126290844887370df41cd44fb8a3a13ea208c3810821102e1c0840a88130e0420442bd86b60af2160c35b05810c0e1ac830285fb0d6417e42fb86b20bea242c38309090efe1bf83be897f147c25f44bd8a3e12f225dc51f09750aee1ad82ba857f0d6c15f43c186fe0f021dec37f07790ee61bf83b887770dfc1dd440d87021032207c381081d12de28f84b68973147c25c437186ae0dc2281c51d0a0513fe28e84fe89fb147427e45018a3a14028c5c51f2315465e1ad9196a4a7032c13691d901f91dee44f877aa4a33dfc11b8f5c8f1b1e340e3524f80620e323ddc7bb114a223c324483990ae20e23e5c89f0f95493626e8166a49719241c692498ff2225a923c0cb244d49167c782371ebd490e123924180e608b291fc775112d48f62e885d50a9548ee0c59182a47302c40568022871b0dd41c652378d5a1b8a91ac171035148ce0c580a503c91e263f78788a46307ec0b0522f8d5e0bf2916c35b02620aea44ec89f113948ae91581a7034238da915ce2f03463a62914c6fb0e061b7a913c375006203ec8f4838c95e7)) (q (ReplayFast.packedGroup 6 0x441e2ca8237220d50c61e79108a85f15a4991542d8ace0f3c2c5542b8f321cd2a14c41f07e1509e3bb80faa84b10941c5542380ee01e418053538cda4d4aa10c5390a6e10f41de80170819507e2648abca83b1c7c1b2940f0d11506e93794198e8a1f8aa0bc0d30c5a11daa0ac14b00c5504e004826ea8230c34567540f8fda228aa06c86310ed502e13787c30f2150260f88368a80f1c7c34488a30fda0da2a02c71f06d1500e210838e8087080c0368043001950062738476a7ff1d1c3fd53fd8a5609b29fdc7310ed94fe638487010dc54fde13e827f002614ec10653f5911e191298ac35906b60a8c98a53f3a362469c2e453f18ff246c202ec03f029201728d0c62523414fbe33d8648a7db165445c53eb89ce0fca9f4c3cf278d4f9e1ae835704b94f9603092110b114f8e341858aa7c301ac1f847bd85c21ef29efc027005e31b29eec5670b1145ae8b583f0930b0b244c253bf97160b345e44d89a39a0e3267bc06900d633dc9df8d88a7b700ac1c691cd00c14f66402878ea7af1fc41c653d580561fec3f9875322be018c1669202a7a70b3416a8adca7a31f2c3b553cf8a6e14fc2ee5185a30a05529e6d37b0f5e18a29e5c62726fd4f26380870f0d1d4f1e0208062a78b19ec5c053c38082052403153c180d202429dfc35906ba4ef62d8807904614eee41c885ea5e34bc42c553b98b2a1e4a9dbd3b318154ed651b93ada75a2e729d9cc15098e28d29d8c53f08194ebe41c84a0a75b0b241668bd0a757032c14888bfa73a48fc45f539d8aa20a449ce53a9905a200a9d3c5510b1621ac43186430a0a30d29d2c4c7138d4e8e2a88679229d4e8628d80a3038d4e7e4b482cb12d54e763138ccaa72345cc44a4cef99de4e44702867b1bf54e46341867d1c3d33be6a58d570cf23582674c15100c5335e21e85ce8747159c1d14cd380e2167c1f94ccf80d60252665c6790c9132561ac835b18af039c31c82848f7b000400182210f7a09ba5c8cbe1059a2e42525ccd32722077438081cf0e1e0d5c52582a5192a33bc6658ce90d1e19ec62b8161029228b2665cce92722292c1528c95005a33bc14f8ccf19a60a1c2a893989497335c6658cd306b21c040e781d706b61c3c1ab939d192a06bc0d08a4b149e0b2c3478af2a73b33bc6658cd327221c043878ce90d1e19ec1ac835715e64e7408589f8999708e41198ccaa73b0d6c1ab8ceb95fa0b245734ccb99d6332c9cdc35906ba4aaa9ccc62701964e6413687c123a21dd444780fb05aa19229ccc2cb05924e529cbd23f01f54e5607d923f0c914e469c88c952716335c9ca829919dd4e5664a938b19ae06840e781d7035e0d5c9ca8a6aa7170d640e781d706ae4e2a9cac359039e075c66b9395035e29a41848a48a72b0d64185832115994e461ad8359262a333c01987090e020d741ab820d0a7215741158ceb19964e449c9c6df06894e462da8cef0e120d643808cd70dc20a3c36782e116bd4e3e0348094a71b0f4c1c6538b83620d0a9c4ca6b14d20c3453a5387879e159c02083a8a70b0f1c2b39202a70718b40698474a7032d3c50382c916c14dfe4318648a6fb189c324537b8bda18429afc4c726bd2dc61a886a110b52d6e5368b7106322d6a241c483097d18ce31b8632a6f3194c2618684a6ef028c96153758266058a9b9c1f703694dc61e89202a6df00fc0158063239a0e229b6c18d0d7213fa9b5c7230d214da605280a70045497e92f8368a6cf05c435082e8a6cb0e4424a53638cb604ac15b5361865a0864957535f824a194c24f47db8f961f6a9aed151004609cc15f535b8bd618429abce8b02963c620b5d35702d62c6a9acc2cd0246195415b535782d630ec2e28c12a3f747ec849867d227d47ee33c8683212d2da65b48a411462130c51d4b6996d247ec6175355963a2c1c26489f4a6a704f425f511d8ca61a22571c123024a2b8a872c8b521ca109488e40e181ca03840f25117a22e106487a53518b8216f4591534f836a48240bf822ea25f44bc878534d86b206040f2534b83020c029a4c18307fa140296dc05b25b54d1e0fc9216a4cb02bc932530782564c1a9a2c21924ed4d0e15192baa68306b406b533f85d64cf699c8366a6770bac99cc7d90fc94ba6974838aa66f169c1165335a38e090a969c33925a54cce0c09218a6630b0c4d3532f83e64794390932da38a1f8c1b4532ba60606344598300a6531a9c98652d590b64b52993c103021e008a992c47909754c8e01f8214a643016c0ac531f8b5e08ba36cc69f0db14be697c81a8a63b2af42858c14a31f0a0c8c7863909fd4c6e09a82baa633026c8da88bca62f09843cb531581b609f2989c13d09794c462428494a60b4c1423c870309fd4c3e1c1838109f94c3610c91e525ee0baa985c21923c94c260e99266a60f196c15a530588f213f425d83ff0bc54c0e1ff818b0a014c060b48167021e2e4a97fc01902354a7694e8820a5fb1e0c41252fb8256196c8df51eba3d602fa3c2c0bf0f0a06a297cc7870fb94bde3ec87b0a5eb1dec3b552f3807e15a48e552f1a2be1e5295cc43b0872159c95c83f2a5df0244976c75d0ff54bae40a8738a5d3162c973d15f0fe54a2e9458368a5cb1dec3f38368a5c715cc1df52e182620592459c22d045216c445952df8aba083296ec21706014ab60b892ac82fb05f40bf8022a55b) (q (ReplayFast.packedGroup 6 0x148414382d30c82383c27384e91baa529c8d48d110a2606440f4848f0982011423a8c31018a1b7c2e9948b0235011610281250ca611ac0aa877910661d14250806d008a1cc2698d3b31815212e65e8e230c5618946ac855923621fdc43187fb0eba190c423ce0f0a3a148427385090d9a375470e94a70b4a1044688806529460252315cd591c4615648d887f710c61fc48e887fb113e313c37f851f0a2a1c3428e8deb0706473c6988627008632f406e8489090a37f43468e0f0a7618ac32186490a121b341438abd29323872315ce0f1c46189c44f84c70c561f7e14392ba8c57147c3258b7b0a12045c55b40438c4e1ddc2ac837505221cfc065864b0c9207a40b9862b04de09b428484f50632048c423884b0f961f7c3c1935900864aba6acce230ab246c43fb88630ff61ddc3f891d106ea227c627851f0a3a35646f58383239e34c410386271c1e51dc2448cbd05221cfc065864903d2065413694a18a3e145428e852118523084095935f013e20dc3b55477913e1bfc386851d1bfa1a3461a851f0a3a131c6144d599c1e388c2348d591c3a0e14247855923621fc4413862508ee033465e87f710c651dc32586d1294151de643855923621fc4413862508ee033406287f710a21474a3b8641295e136c61a54af850e32f444f81410a3e1474290850f17ea06441e4811b1b7a003c1dd547790a214326bfc67109c5356638386ff0a3a16d436686df186d227e6bf8dd5113e164ca3b8da1082e383c6ac8deb09ce52bc711862508ee002400183f310220e3aa57c4170b2620ac41688150fee0fcc000838e9ab3227c6bf8dd528ee368420b851f0a3a0e0c8e78d311ab232f401880cb071e1fec3bb80fb0522388a6acc51f0a3a52bc6ac5477a8ee37ac711889f0b6a35fc6ea87070dfe147470786df09ce1b3461b54779ab2077c0e8848b090e058a8ced19d0fed227e44f8e0ea89710648d8489f9c3a227c016802f197a512c6d0489f9c46356428f851d113e512ca3b8deb295f037408884850a764aeaa3bce231b421564a4687fb0ea61fc441391751afe375420e806b1ab251dc234862509ce0fbc23b9417018a34c4088848f09ba321ca578dbd073e4f1aa57c1df0a3e1c3429083b9058252b62a08280a89735fc6ea841d28ee122c6f584e70dfe1c3428e848d1bfa1a346078c350722130c5fa489f997a227c6d0855b2895227e0d18d7f1baa107444f91911a621feca4987771bd6033407b544b997a35fc6ea8d5903be074401b820d050e512c0b284871bd552ae143949d8abe00dc1064d7fa94e34446bf8deb2952527465e848b1b42383c7118559005e52343fa91a527da10ac70e53ed846e4fb2a54c51f0a3a14842058409003a1514242549d8a3e14741c08d7f1bd6473c698949d1c3a10b46d08e0f113e388aa4ec413005a529c68880690a3e14741c08d7f1bd6473c69880cb046e383c0d180950eb21dcc07b5427a84e1fea6bfd4a71ab2527465e949f1c3a383ca548d110e0e1bfc0e881d902220434a558d7f06021b4c0d38bc314ea0c1c1b88a9ca957043408882370b2a388c45c887122da441c16f8348a953527c38386ff0dbd529e28e8521294b01e42d88410a94708cca50d45f1afd5276a4e8e1d293f10aca2d549d81d65274a4f8da11c4616d438386ff03a2076470781b10dbe109c36684291561527e01680cd06f651ec455549d8346383a050c0370abe0f6c1cd409f813e0284398549ba49246c29d9c6ff0e1a37f434693b2a93307440ec9497a8c206c2a4ac2ed0689524e28f851d28c5524628f851d0a420ee41dd853f002e1042a47c2ed0685523621191b0a9170044208548981f651fe91f864a9ab31c1c37f870d1ab21a3ca4486e328fe0cf40ef870d148228a416582c1143151fea448e231ab2282c14b947f1979522637f870d0d1e388ca448a431416190452054899c1e1474a4086ff0e1a1a3c7118d5903be147ca448a4311be290428286d10cfa28d46bf8dfd022e0cec27193651452473c16582bf1431522628e8a3ca903278451e8509148551de28f9481147546a628e85210812173c205945b0b2214fc68880171c3a475c11b8dbd06ee155ca3b91a91155521e05192c0a90352049115485a8c61252a41c45f0bae1192a3fc7070dfe51faa40c111021a383c38386ff0a3e14746148ab70a1230c4a3fd4610dbd51f608592baa8f747a407b5479907e1fca99ac0a30be64cd28e5c0cd0c4a472aa3bd45b084a3872a3ace1d084e383aa39c7570e9951c639085eb03e651be92b83688e731d5c39c546d8e420d8a92bd2570fd151ae06e8484a8d3218c4355467898e2deaa32c0db23f1518e1c191cea8c3157495d545f8aba517615292baa8b7147429094598b4a1022a2bc6b9031a0c02953c71b0d3e4a9a9f9c55727e518ae31586a104dd515619b9218a8a71ca434a46978e4a1a5a8ecc0cb0c4e0a4407d91d904dd51469738588a74b4e944e6544f8092084aa26c61f0bbd4fae035841d27d5512e03580cd0346107427380fd0eda45d441383f3289314b423b482f905e1f02a23c6790995511635684faa887169c2f054418b4e1772a1fc5a5081950f632185bd0b0950ee2d8840ea87301ac20f8090a86f0dec06880670e6150d62b4803f042550a60358593285150ce2b383cf00820e9a8d0c2992342068444b87752319) (ReplayFast.packedGroup 6 0x145401d8cb7195a3104664837900d610742a8803d194e00bca4687f10ff61fcc8ab91750ea61d748af8497098213a402383f30a5e165c2cd8c9718aa00fc1ea819f0e62480c0318215024e19cc33d86751b420552023c4e90aa200bca4687f710c61fc48b983791882147c28a851d09ce13ac6578383239e326c103862704c619cc33a87930b2e0fac42f88390ac6127424f83c7008e0e9a2b1c51f0a423072274c569192d098e31386490516328201ec41d1992011437f870d007a32cc34686790aca06661eb8c54807b154420e851f0a3a14842438caf09ce18941f0803d1952159c6228593198610bc6048c03073e2f9201ec51f0a420ee41dd85370ac2003c1cd8c45085e164c661403b955600ec01e8263091a107424580450dfe1c343468199091613a427385630acb2fe41c88c148ac70f5c63b44e98a3a30d20ccc41d0a2a14746258e091bc6139c60889570332158a131c03b008a123406741998b2610bc70140cf9a6232f4704403d808a377c0cc803d0cf2033a0ccc6ff0e1a1234346403d808a00f4067c48d1b9900f62458dc7007a2fe41eb8c74807b147c1ed8daf093630ba01dcaab008a1c1c37f8263091215941ba8553005e108c01e803b1b8e377c31291b10fe2033c3c982071a4a2aa436f84311bb61b344a240cf8ad2338201dc423008a154c1ba84890a2a01ac0cc8c491be6033c1ea88a900761fc43fd87f322ae45d43ae915f07e6067c6718569007e50bc109936f0b16162432a85ed024619d466c4199884600bc9f588112361033e2448c76807b2aac1318565008a122429480cf1b8e37cc03585930b2e166c6f78c77084600bc2a991b10fe6457c3fd87530fe245cc2448c490a2a14841ea803d0172187c23283df1b6601041d4858b00c619cc33a93bb26bd00f6211803b005e154c8d887fb0eba067c1ea87f322be312428a808f03322fcc9ed86730cea00f48df403b87aa154c01d8dbc819f14b455582630aca108c01780450aa614548d887f10ff645cc413875d1ab2311c6ef8c7507aa13a423b8009000e033c06886a50bde067c5f68dbd81764f6a5f6d2fd0871067e211802f033e02f404746a58a3a1484a198dbd17d913a61ea8c47084600bc2a991b10fe6457c3f891570a52145435284e919c200fca17821326de162c9ed85890caa17b40918675017602f48df4dbd87be36ba6d0c78110c135ae23583a10e61356655582630aca108c01780450aa646c43f888270b26212c6ac8e29155234f25f9c55317e5356655582630aca108c01780450aa646c43f888271096139c2c987f322be14746b58da107aa2f942188dbd0cf635626dec5290b1536866318aa9191935ae55582630aca108c01780450aa646c43f888270fe6457c29483c30b16212c2c980450cf635746accaa91a3515960228d8d1b56159433d8d46988b139c1bc93eb102e1d0c416878f001611da39ec56919b91b260cf80bd0d831cf404745659b5612246c98045098231122b1c4e70c4a15441bc93eb102e1d0c431882d0f1e190c23884770ac615942b386c10d9204a494f4c4580d610742a88d6b1a42139c3128379188a14546ac847108ee002c0948da127d6205c3a188630f1e190c2b185650ace1b04364929e9b43164c5548da49ad7139c312884b1ab320ac4138815111e0fcc32185930da23694a2f8d6a983f0de442580d30c55098e60f82631b19336627684eb237d098e022806b06f231c40138cdd1b2e0f5c6d586790aa2147c28e82030ad200fc2c5886510d6455c3988863285e123c1c191cf190e348431182630c91307e38686ff0d1a2aac0228cd9183e34c633d86791a9d307e6278c1e99b3011466c8d118ad233c266cc0451c121c3437f868d183e32f63418d64989f154c295856919e200bca4687f710c6190c36686d119da517c66c4c1f805e154c1ba851f0a3a307c6ef948d0fe245d4627848f0706473c69e82070f2630d429083eb1849321e28f851d28d5313e28f851d0a5a188c9f5946b1be5307e0178553291a1fdc4318c1f091d30ae06d8282983f154c28f851d01ba1214311853b0fbe19225f9c3d50b152aae6e8806b008a385c5558bf31b3610642a891b10fe6457c60f867b1aa9307e0228d9b181a2a842a8858a981b0f546404bf3808a385c2a886ff0e1a122c2468de70d1a37e433c8bf307ae32025f9caa106f214745f98ce71902080c01f858b10ca1cc42358c3497e7147c28e852118562fcc60f839107ce3032555c02719012aa62ae9342954315a46734a9f99ce00fc64048ed8b4e176a44fc4db08c9212e2739416908f4e3c976838e8e7b51cc030406d809215bc1d340558c4a51fc8c64045808a01546ea841d1c1d0156209945b28e901160228da100aa375403680551baa01146d0889f0282147c2148d3080db383c0e881d9091a32f40d881a30a3e148421483e115522aaca488a9f073e36f202acc87004e01146d08e23113e07440ec851d06f201ac707806d07c2121c2468deb197a06c431284e7019a068c4768aa108ee0154315c82d0e7901b644f8dfd28ee052c2738cbd091637aa022c02f0c5601140758469070a1252022ce230c5618946ac855923621fdc43187fb0eba32f402288470c9501164258cbd1c4618ac31284691ab215648d887f710a21fc4413838506ea227c0a08c4f0e0e1bfc28f85150a3a)))) (q (q (ReplayFast.packedGroup 6 0x221494080be8bf317e42a54c998b7e1c643084c97813a17ac21d4c8d8dfa1c1436f4c878d5e09c419b82ff03a60aea63bc1f906e131ce26d869298b70b2c1648a4098ab189c1364c51878e493a627c39113bd312e06694009887164c2e34c11860a06ba28ad1e901f9010e01d851500860672507c01104191cf6273944927d514560218ce301d61cf4672816503a207646788ce70aa218941f081b103461454214842f19c233b4383c593188914566738cf10e0e1bfc290845d0c3e33b436f84270d9a2ac2021c73d19ca010c2438cdc8087312c1e1819506ee154c507838d0fee218c3fd87770fe2474428f851d0706473c668820708d23044621851519ce33c414886270085312e39e8ce5032a121c66e8553141e0f1c2438cdd0a3e14741c191cf19a2304467882910c4e489c92581411afd31262848ab6941f00c401d473d807603ac67384c103be07440ec81b10346316c0b1814b13c113a601493c2832b06542a88cf0832b316c01d8195029233520cac1950e7a33942438ce306fa33c42748c5b007600a401b855f1822337c67383dd189252443b68ce1104e500239ec19506fa33c4274803b1822316c01480eb03be1bfc0e8870d0982052c33c81630d1a283c143873c941f283c14b8cd49893304407d8c47850e08320caccdd06ea316c45487f710c61fec3f883d5007600a40ca8ce6833b03ac24a419599e21ddc8e88cdd06ea30440758c430a3e145428e8495070611a48e784e919a2081c14880438e7e492c913826d032a067402194a098830ce43714c11819a032c6088ce30c723342608c51f0a3a0314066848519c513a628f851d0c4a189c27441658ad233540b28cf0981b0064140416582ca0a5c01d4c098e6e1dba5f2d1a50b8d05960b2803a89d3338c8e78cd082cb077c0e884e901d605942b48ce519aa053438686ff0d2a1a0c520473da72e332a274c56919aa13a4a498c5b007600a467180cd17c913a62b4856719aa2aac274873d19bd2f960a485690a4614ac07d8775112e4fbc678473d8ad2148c2b0851f0a420ee46688c5b07860f740658149244e1cf2555c0eb00752aa68ab8748954300fc2c5916f042525963a9880692af519c50547858c9251a42c346cb840a153c9dc46c381b60a8c93f93428ce70a041814597859e16160aa91f306c9033e12c85de807700eca4f80ce833308cc0d38094819f033c0cc8cb30076529c64c8597008a32dc274854f1992109c2ca8237040a16743668ca7090e32bc1bd86728333033c2cb80450e0e1bfc38684c119921a3433c8cb70dbe109c3668497183606641c88bf8819f165c067803a8aef16dc2c24565a5ce480a067c0cf008a153ca5385770aca342c67d83750d8634242448d0311561fdc3f9886322be1b2c31285988d97529c02286cb24064e141e1949119fd1b0e67d802f1a16109c2a789450ad233322ccc6cd0c8515960678045294e1e143618623190e16642b2494587a24dc4973838a8acb38242b28e168d871e142bb80cf008a153c38386ff0e1a1b7c34689450d86313c55049458b2a08dc102854f0e7a366c6d584270d9a25943a54785819e011424485991b56011406784890b321b2c2a786c30c4637cc316919b1a7a0b7c06d82a305051b2e68880448d870dd42ca82050d8516662ca82050a9e16641ba859d1542379c31286c3a3a622aa2ccc595046e08142a78d930e7a1b0c6cd4577819e01142a794a70b3212242bb8cfb1b261cf46cd8dab040a08dc2ca86c386f6109c36686738c4a1d2a2bbd4a707ca1b0c2bb8d170cf633d22bbc6730aee385a361c3c3078e0f54a488c728aef165411b8069084a00bc2a785150a3a14848b1857707161b2c36186510fe21fec3fa916d0eba4694883821f271e4f042e483510a12026c3038c2125424b0a339c237084a00bc244859d1bce303431285768b33529c02285990cf234246cb8df90b3b0dd49f691a71155166670480450d06355402294a70ac915de2ca82050a9e0dd41c587f10fea1e4c8d285770b911596213854f1b56345c01783d1071608dc2ca87fb22c61d742b2938e819f011437f870d091a1a342cc8e17084e033c2148c148b331c3437f848d0d1a1c1c36f94a7008a16646858d09084e1b3433c84291835166638386ff0dbe123424594a7008a16642af92ba8b33165411b82050a9e1c1c0ec8287054a0a8c18080cf0b320dec3128649111e224c3c991a511722a822cccd731a4e1b3c1708bc28b2f01142cb85511c51165e022803b198625146f794a71a2a165c3c2851d0a42166420485910a7216746d2802f27ae0dec10287930c5a4d0c69a459d8a3a14842058017081214fc8eb8dc1008a165c3c286ff0a3e1c342468e291c26380c34686250cf2126c9d38c0a8b3316640138c8c8b33104c022803b1986165c2cc838b1b4a38a42cb867310d6218c2af89451bde00cc312820d050e167432446738f0a162c6ae867b1c51167633d8d5c8b33330c71487f322be1fc44a28def06f6529c68a82050b2e1e1462885150c4a1e4c2cc859d0b16162438e867325a925162cb8785091652a42448da50826380c2a9802f071638a43f9867922c11e162b48cec8d4b007408d4597878652446e083cb078e380c2468da48acb14742848b188ac707ac3c2452f87aa2292131c3d527a9011e2d3822e807b4b5c05f403b808a) (ReplayFast.packedGroup 6 0x2a720d4c32b035154361958bc2a66307c40f48978a5f307a407992f8936b3a341e4906292e74cc44b989b505a625aa4b9c2cf05a225ca998cb8113320b544b352afa6624abc4da5331a6620b441658996a6634cc45c0410b821648729d9c27127660bfa9cfc65505962ea21d5c0490755269e4d3939f05aa0b344d149a7936a25cc16489a6aa170edc027550983da0c745d45507898e2d12a82c0dd091d540e1898a82aa03072c16054ff878e4f724edc9dd0596276a97cc26125f153f667a87eaa9f7424c212905e86cb1c841b254f98e3e0d92a7bca97175e0c645ef531da63a30f2a7acc39147e131c61654f388323cd288ec71f17b52ea638f911c9457029c0274a1b94360b2c5154b9197522e42937c71f24dd53c623e84baa6bb33949ae54efa9de0f441eb8e8ea9df42841e98e9aa9db431484e83d51d2d53ae6658b68a53f00741414b67a53e2d9aa74c5710771180e29b8602a9cf005c0079151009d53961469006a9c7414c78482911fed538651882d517f1207e40f8a34a153431485483cf1d2d537e183831d063e2a32a6eca2903d22a5a2c2c1250b09536e1688b988c0714e430154d98caa2e82a6bc50b0a12303aa6ac5571bd552ce2a194b2a217442c1e490f8a9a7003c00880b6a1b3012c1de44a18ca60e7c86c84a0a9a316ac11654cf80ea0792080cb930202008aa66c29f0605532e007820ca9931374a5b54c782164882a62c67b2261530e00b83bca4fb05cc0e341a98d3e14240b981a891674db4459927ca98316ac11554bf90721faa8c2c653024a461434554bd8b7e17045bb4ddf866a09e46ef54bb858a2b72a5cc8230fd552de0888166a40b07b418e8364820304040b047898a82151430141a983521e24902544982461954a244a4d859e2e0247fc38306fe4d4c47f4a49949a29241858acc949b0c741838a4ca58b0624116476ba58a1daaa5ac1d3230552ce2a38602a9630e4424b54af88fe0fdc27d54a38b42176aa50c7050dfa1b8a97ccce3063205c497c549f8b4217722fcc5fd0bf1526613c82fea92342dc20c90a2a91b0cac527548ba112109482d458583e2161225bc4d3096d51de382870b28eb11ec31d458581e60c742c2547384ea0af225bc47b097612dc09d83bca7a72bdc1648ade99d74f4c675546b870618e42a5546989b61a52483c9070a95440e58e84c3162d33b6757910307aa435a40fcbe70992305227bc4f7103e33b294ec0a302560e7c32d929ca8cf519c16a82d113d5519e4f882d3159d514624384bea89f0c9452a544b89a2124a39cc739012951268c28688a82f0bb4115540f810e2942a00c271232d4fbe095849ea7af2c741668ae4a7ab01049c3896500c137562c18dd4a79b468497e529da53a10ea9e1cbf7099230e25d4c2d505922ea26e3c71d1b8d4ee613894552767074c15f53a782460ad239ac0610e6e1cd29d0c65309414e660918154856f1f2c15b50d9838a10ea752d0d91d494e5e06b813ea6e3160c5a453678caa0b343455363a5ea05529a3c2cf05922b2a995c6d30d9e42421d5c56f07554c4e09e82c0a21f3b6487e83c9221d4bf62b7944ea35346a458e52e7a23e106487e51d781c6475a453c1ed064a229a96dc8450fc93cee79d83cf1ead4b5e925850082b711e49b6415782b606f40ab52c58f960ad2901d20325ce0e1a961c68f09c54abe4d182c713314a868ab8caca5031c7c940529f94560b4c5f0528da1263a2c1ea9060a50307c49464beb8b7e17045f5527f831a0c0a8c3c655230e3452938c03f1bd545be2b4943522de1622937c1f1223b0d94a07868a9d67190488e4ea59d9a3acc7524ebb9d763b6c1e38eaca49706340c18348a3e3013425583bea3af0bbc14151cf88f2123a8e6c655024646fa714ce2915ce0b0c57e51a9898e2c5a8d0c79f100a1cea8bbc41f0871458e2639270a2c31f2c9b1512396160b5457b5121859627b286fc6fd0e161a3a6eac71d1ba93c1e179822e9c530b1c1688adc9c472b642de8ad29c3b0e7c2504e0f81b60a02701c0d7023537f61e783d521bd37ce90880609bdf19ec89b409781c21212049c6550d15000604b8001012537ae01580611bc747344524ddf83020bfa6eac6551b8f182c3458dc1913a220a6dec8850c1536ce3fc852e95eb36cc18f830715e936ce575831315fd36be5898aef061a2be26d5d3fb01f9368688084192241365e01583d5007e50d455480609b27189c8d94d7fa8a20e2a6b9d3ff2869356607e8009012935560658c549137226c344473386ea1cca60fc207183d25162a989449a7b0a5c9cc4d358aae458a698c55127dd066603481988b3315542cc4d278062512a692c5552341345e2f693cc9a2b07bc96d4d118d724caa684c31723e1340e1488f0699ff00bca254c518aa6314234bc3590d2d33ee017948c99eb0d549d04cf183fa0582676c0a3258913de0bc84f6843f08dc10f4ce582720b02332c32124c5120e332848299c70c649b34ce186764d1a66fc1ed24dd22ae1ba88aa91530dd44544cdd8e4e45da66ac34519a30d2c0c083028a5f154c297421f80d2165410f4ccd8ab24e32665c66d26250ad632a82b49993445489684e72245330e0c184fe997b01341dd4cb783a6072c0d84caf80960792656c569042532a63198282994f07c40aa4ca183e2290264dc5eb013a1fac3f487671046)) (q (ReplayFast.packedGroup 6 0xa402283db1b724e8c70b4de7807e339a697c3d500891f1606680cb0f89211631386250f8b34bca498de68537189423b41c1858e0984350864103821f1414d41c18f921f5c0e0460d8daa1bcc3064835908a20d2ae7c35d0bfe1c4a0c5c18b2b9d5756358854b08061402ae9c18d0d720bfaae8c1fd06e149be9378bdaab9f061c01155cd87fa13ea8c3c2cd230d572e3568502a50b063494255c9867a0dc2358c6b10d6a152aae3c479181d57162ac8cfaab874ea41d255c1853e0832adfc8510a1d56f62d185a509f5300e23c8c02ab7700bcad5881190220e2aadcd2a3181d56de28d851700e2167c1fa55b58a36145c28c8c29075a3082ad9c2971a6146b611c91aca88f1464a234733874645cc39955ab8a36145cad544718c4a145c28c84708a1b145c28651df8a2e146431291df071d1436366850ca3bf477c23855b19082200aad7c51b0a2e164c1f643a38a3614641d155ab80d60fba8add15b2b5556b60d1850eab57145c28c80cd08e556a61f791751099569e8b6806f044205d439855a58ab610bc1cd55a38c5a09b2ad0c68307ae163aacfc59307e55676013806084c715a401f87f104c6455c991476b8192031c065876aab370d6c3318712a30f13248c3543b80f250eaaccc3410dcd3f7e7ef8fe3079e395aa07c089281d565e0d18054a63f0bd498f55958c6a18c43895593884614baa57c6b1295d56463578302ab1f07ccac6c32306cd562e08381152471562608281132471353e0f9830906cd352e6a78d4b03c9561e37a868aab0b197c32e854aab070da40e287e70ef64c82ac0c72b2af548f6394923d0cba1a3a92fc1f324bd37066e09518aaff194c263868aaafb1984346c4d30d194626a1c91892851497e92f80bea743049426393a0aaf70cec63b532183de4c828f9d1f32a4d55e62028448aaef1c8c36f55758dea184aab9c1f70361211e2128846aae30ee4a74956f8ae61c4a4dac9b520d9128626184a0aadb06d40bf84108097012c1dd556b8bda5462a08c1f306cd4de62c185ed28224de2ab4c5ed048a1ebca8c55678bda18443d78244aa331c74a8c5565843249e2250c5eb0e3a160c3098883111220dc25055498b065522250c8230941558e2c1868aaac317acaa6555f91fa008a0ddc6a10375557629b853f0bb55526aa48612a82337043094acd959a504456c555b8b5a1022a8fc5a30bb54cfe19e86e683770c2410c87210bda06ec12181bf03864cfa0ddc7b1238a1f643f182eb0376498293cd48726ee03fe41187b68087010c02240f98e4249e41b1400381fe000c07c54f7aa3e53daaacca972aaf2f7c2848bd8aaab30cc61d8509157555266e08684a71b00a49c6405d80520172692c02d1a49546e30b9548a8e71abca8d533183de4cc288ec71d223951961519464a817199ca3953a7859a4e9a943c5f3250d33360158ccc9bbf1acc6ef53138cda4c4a241c13709054d2635a9348a6670ce49994cd98a2e33625f6c51b17d91b2601386c89ad70ddc6b55305840e502a8d4d30f2609444e8d489f4a1e343c420c9112833300bc0cc55358962123a529caf92a6a294aaa9cc1d1472131c612415982b247cc1b055518a1a213c3fa554f834603f4004808e9743048c0928ba0a9b353645ee5215a42a549a917c271245d54ae2c985951f915486a959520a9db53bca76554da42a4982301c603293d44461ea83c9222155262179548a42b4854a92523ba47650faaa5c1ff067a485aaa4c55b293d364e0158d92aa8f052c9d15545867a1b8aaa1c02b236539c631286271ce15506312864aaa7b153c2ab90f2a59b2e4c0b440918b2a08dc03492cd01215486a9e8a96a9bb5484a6e553f85aa28d2675cceb13e1495e390925724c554f65d7831515f54e7e0f6939eaa77044491255398412008a890cceb224227e2a8dc33706015146a2884e2a8930b34a2449db93b6546aa9ac30b06422bbaa98c3151759276e16a89daaa530864a4355198b06184a62dcc5b2a320b5450c4dd59baa3232891d12313e5549e3908368a9b32f5c2638a28a967194ca6c4a1785960b5450b405980b20562937cba3059228fa6eac5a10e0a1bf412a824f04b249bc06180c12a6a113c22c842b2966437c6ea9531041208aca944dd58b4216d42f2870b17ba54e4a9882090456549c6ea5539aa6e28a26eaca29171e0b345ed8b8f1baa2f1aa9bc4c9178d49be9378341294149be12c824f0b4216d438286fd0e16030c0609535089e116421594b321be54c411582092a4e49bca94d0e502c20a94371526faa4249bca94552785824d740e9807aa4df549c937553584b21684a99c20b0bb949be2f295290e3e0da43f387eb0fd21dec41188850c222fdc5d18abb163628fc5a38c230caa048c19093c3250e49bc1e78158aa5754ac544830914a954c638286fd066e1b8aa97c14b1e1154b690a9260aa570c841858af0aa532c7455e8321169230e49488abcaa4f0b541658a18a58b48bc9629218aa4b1c84308552386fe0df41f1552183e207b44f0551faa3e0c341928a88aa3f2f0c1858abeaa3b1a7c0b9850909e9546e53e82c913c9546662d8ba4aa2f291c1648baaa1cb074c0ed807b1725070615a81c105d122d687288b5084e108c8744d1589923452a8ac0490429544e08b81b68b0b131c2c255118a32194c8df51ab89a246aaa87c3110626) (q (ReplayFast.packedGroup 6 0x2e2139039100e017c2138f01001612341e590308017153c246848b207640c4815849b0ace0ddc33c862508e6002c00383a9100645cc3ff886310ca1e542bb8642900f107c21384131712409480f80f7a84210f41cd800f00224ec41de405f8826109c20f805f002203dc5c48c4d073511ce31285670aaa126c33c84751052209c8af888f287903de213903b084e39cc213802d082627fc1f090312a8e40e202fc02d083e109c239853f1a52017c2439025207640c40a580f71a0a407a07bc3db1ad6215202fc05f084e40aa02fc427082632c469484730a7214fc20f8427082603dc1cd800f00be407c1de843d2049017e0a580cd06f600b402083cd00bd03de0a580cd06f600b41e183db203e010402fc49b175614cc29583a9100e1ddc3a9800d01ee01f402f4bab829603340168041093611d45d588309ad7003c21e83bc9a53109c7394473884e39cc2098427083e11cc812902b081a40ec243843d2062407c0a5802d1a0b4e8c81c4473883e109c20980cd204a103c20684e5086610f4739901f08e632c68188c7987c227fa239c041079a126cae18472989b4094a10901e97571ddc3a980f7010e017a5c4c3db203d2b6e04e81ed069e146ca9394710fd649f43f488850fd6208c390935b0bd602742a784390b26021403e85cd22b2567a53fc6530986558a363c12327a24e9a348c30b24c5192616492148ad71cacae844ef8e4e0cfc372428da712537ca878a80841f0a34107949d04c90a361468d2909de4c5465844ef851a34a464a849381d61242146ca4b039e075c0ee81e11a960aac38787010d2238141468d750e120d641ad83571bea1b8c3688bab172a2e2416a830b143e531c53f434d80d6069c20e8094851b0a1c52581dd03c2073c0eb82a51c0a32c46a5862701960aac62a91d1111e56cc6fd420f949607740f081cf03ae0dd41078dff273634140178069069a32c41468287092634a40658d4b165a31e2249c34d070a124a146c34d070a0a346948493992a124a146c20f1bfe0d349c58d7527363414170834d19620d640e781d71aea06bc146434d841e37fc9cd8d0528be35d411993151a520b8452581dd06b207840e781d706b60d3220bc2a5092d083e1078e04869b2b6c1558d4a841f155c1ba835906b60d741078d05277a37242c98417005e22ac03587f10ff61fdc8ba877710c60fcca14939519620d341438291053234a46ba827f0a8a505a1a6c8270b26292c1018c4d069a08446948c951bc2189406684752a8213bc6b587930c9203ec32993a10d8e15ac9dd4211a3a2080c31380cb0f261cc41088c54a72b292c10193151a52189c9ca420f841e10846fa420f841e34a43138557272e46c40158c78a72f16542ab83751496080c3f893958f2615a46fd420f8b2a155c1ba8a4b04064c5464a8cb11bc200bc03488ab019a18943f8873122da1e4c107821ea58f147c96353938c660a12173c17105cd4d4631280cd27294cee25a83c0a5db1704a9252e59722291294ec71d0fce1fa444e88852aea1a2a92cc35302461e0a8f5c1d305fd44860f9809d23d6325a70bc30b24c605c499d4e1387be11226f3c6b32931374601f8db98aa60f549ed4da7846e3f526ced0d5046e3f720e0c3130381363e3958c769acf08a403994ce9a87198c34a4a379a86293451b4d4385a20b54504415782ae347e0f892e49a17034cad14cf7a72e07925ded2ed011d2bbe5de8b13061a2bba5dec32306122ef2675cd0b19d5000697680009947155c2a98559227d31b62a9855922692c869a88b210b8a30fa599c663057d2cbe13982ba958f05f40d749ff806e157c1cd49fda856084a134d42b285d099652589ff1a3e36746368d430ad200fc15582150f3a1efc132826904d6189c6d342699a8627fc68f828b1b4d09965258d9d0ad227fc68f8d43055631b401f82150f3a1efc1328da705163152132ca4b1b3a15a44ff8d1f1a860aac636803f042a455c432879d10c627f4380835b0e1e09941348da70d1e19ec2a88ae70c8a34242c3428d851a068453449ff9666350a4feca4b0e120d64380835b06ba0d5c6a189ff1666347c1558b2f158e0c246b389fd28be0a949c949fd98da350c0ee81cf06b60d746518161029227f2599ca4b06b20d6c62b93151b1e33dc6d38ca306f60334016829718da2cb6101803f029249624ffcd43149607741ac81cf06b60d741ab8b2d16660aac1648d1f13fe4c540b04d9b805a068404a4ae195c22be41658b109a5f15a42c44d0b86be4482673c1f103e625ba640c5f325392a7e2ca85cc908b15a4155858b10ca455c8e88215000e09b23e2c8451b361f146978c808f8b21146cd803b006201142a9838d153e1fc46738413108a366c28e85210f8a019420584191ba12a7e6858c808f8b21146cd803b00621f141ba8203153e1cc2685c8451b3601142a9803b00620e2c3f887c506ea379c6dc8dd1294e342c6fcc20500d21cc26dccde7108a366c0228553007600c41c587f10f8a0dd4021820300d61cc2422c045190236e401d802d0f8a10bc709854f02ca10a46e8859300d60de46f38df9032a080c0068791108a385a6fccdb9007600b4555842f1c261bfc28f870d2bb237e41f0922325855766555803b0a9e077c28f81d10982052c0b1914f0ce2575e1c88b689b73157c01b839b007632041f08df90296) (ReplayFast.packedGroup 6 0x50aa3bfc33118ed1a760158de28d171a7434d87948bc31c0c3714597a1f2107487344b99b42109420f90ea860f0c1ca78891088ab1c742c1918687cf048c16692f51a290c2e0f89526860f17ac2f9891484b745c4a1642539d4e3ad41e38ed281e303c44af419d9246016c46440f187ce03c4ae1837f0706229c4a893530972249c46f82cd0bc2094c98a895d2a2a096c479819d0efe228434585830f91067625c88df03d20dfc1c19353124e048cae1837d033a055212dc92722b2255428b9547114e15240108899123e0a0499989330d4e098443087cd274d094e12981f11d61094e22a894b059a048c8ac89550a2e551c12d82531226028c3a2817302f223cc9e8893284b71f8c43a8933061623cc44c825b123e24dc18385968617096c49b830b29f121d62a4853d0a8e150c43a88f304b6537c49b487586724e522f0c4b911be0dfc1c19353124e0b34091915912aa570c46b81ef0bc21de468a87c9927e1344a1e45e191ae543c28b95470f921d149c482b502f2097c999893287cf152429e85470a86241c46195db118624fc2f083e711ae543c676891f1182194cae1837d06fe1c7c0f982d10636497c5d483cf07aa41522f0c8c32b861784aec893e8bc303c4461895d2a2a4c541f3954722b2255432985192b860df41c083830786160c23290db19da3324489891f10ea45e444186a7113a12544998a7f02be0b44aee893688b707f4aee43e79186576c49f80f122b2230c815837d07064f8c1f39409123d0f9e16886532b8623cc4aa95090b06257422a894b073e116c2f083e7128540ae81588c2abbb0ccc90b55dbab86576626e943ca813044424a40ab86fe0e0405548c391be03c48ac88c312a94e26479954711ae05cca878744918750ac9c480f12bb61dec3f388c32bb24f8c38f94089187230caee871f05aa0da2aeec1250a32577aaedc0f1285604949c485192bba576caefd27d126e0cf446185490a7a007c2a3854311e6551c46b891302e6543c3c587b5242e095c116890703922574a3991e5043224caaedd5c306fa0e0c16a95daabbb570c078942b024a0df41c195d927c6576e0ce8ca6abb30b54aa58936921b0d441aa890c91d7027404d88eb21b6238a9c4d3891132247aa88c92d00b6232a9cac7250d5e1b8a2cbc1f10e3e570c1be8383033a165a9bcc71d26f14e26143942a918707a40f788c2a503152429e85470a86241c46b808511e540ae08695d881e303c4a15493d927a40ac4744eb184b624da25cc4d5097103c60788ced82225762460c257126d229e1bf83830ca619549ca40f181e223cc44cc1172bb11b661bf83831d6a139c75845e186fa0dfc1c08cec81e325842f088df12be250c94088d701e2244c227894b014617cc9c440f1a502235c38b93971182570c1b9837f07020e0c86d927d12960c9416a88a70a361f9c3f587e30fca1dec3f0887d194e03b4078825312ba54549c4809f0eaa1b644aa928509f624cc987870316e2074c25f865312a11b6628488990db216fca1c5281a72e570ca8793892a2a2574226894b0be6244c93e832505aa4a0402d8457127d229e16a88a6a7131c5c0f493972a8e0dfc1c083832712255498784fb02da074c3818699097e54444a853898e2e07a49cb954706fe0e0c28b869f02e6071c8e6885f124e194c9c4550f813a026ca8745e1882614f42a3837d0702178445a55d986fa0e0c24a5235863248d2468c37f07062342ae8c1c90601572e17d82fd03921be41b855c389824c1a3edc2c50fb5568e38d8960aaeb117423380ab81561122ab1c71b24bd551e1a7835524fa244aa92c39f250d548e3908612aa2b17ac2f6950f9296436c48954f18bda2532a6fd4f90642241a25cc37f070612e299cd33919c5533e0ec87128f77156431387bb1a15531e33182bc99ff45d43f88cfea22f0d4c1a782d6a1c7445c212841f21c543c68788423083a438a1d0c0d307121fc48ba88270e620fc41d09382a87b0df41bf8ea5287947ae13882bd05761c0c8f554a784723e22a4cc2630a5d51c61be8381086150f6a91893ea85714f400a820ca843155c11b85c9234e22926f1cde300c5504e2b79514a81f46544a753e384aa24da9e8c01f0a8e08b496953bb87020e0cae553b187020e0c496928512794e5e1bf8383024604949cac92727134d4c4a848d191924d4c468531783920dc298ac95f0e3a2572983c37d0706123a977c1f9067e485a93ec24d126d12e609984b8a3eb136ca91515987020e0ca2250db8c020dfc1c080b5089140c684683d51d0d40ae0c1930ea04b0f3c86d46e9816a1ba280fcb6d0992282a292c52507e1381657881c115c937fe26a91f49baf109420c8dd69bf71c8c3474df580ee104207bc42901ed37be2d085a30e25378619089809b931be431d4da78cc253c26bacdef2265350e3958d42905f22ac01792ee84df20bc1374d6b80620e2a694c5590aa64252682c62704dd33a60178cb18aa615a46bf42e185c2504c11045158062108c28a838a989b45fc8cb48458c4e0a2c422456587aa15942974bab83fa1e825c4cda7212d1f6e1898261262e1f6c98349898ad24f8a4b2c03f19d1215611e8472905301041bd91730e6211b49c3400b884a002c2139016900f503c4c447ff887a32f22bbc45f04b21172239d43322f650d21d4c0790b6208b202fc965278d))))) (q (q (q (ReplayFast.packedGroup 6 0x50342cc48fb88b2177247cc0cb0c4e4c120acc1f102b123de33084d728a523d60eb94ce91e717b4a9148eb8e3a29fa474c4192b75239e35686de8b0b1c7c2c244b78cba12da472c4d31b4d238e2b9933a91c31cacae448df826a2cba46ec337245d03de1ed80f691b3005491c48d786a64732469c02d2a9d23461af89da8b0b0b542c244b78a8212da467c3cf27a923360bc93289193453415d42e98bae1b9a10ec2e9043a0baa463c7eb10464dda462c2bd05761bec453c1cb06e120764119286843b08742b6480583fa485a3cbc39108610ace1f0843085630b9415882b3237d1d8eac883428ddb1c6cac74691822e06c22a4c1f32a4d151e0ed824a8a8707ccab0453d819636aa278c11729610fa638c85bf0da90e7e2fd824a870706041a281b687031c0c37d832f262e0bfa1bfc39f103a20cc21d86f51c390df6245912a829f189c1e4856f0ab200ac1ba803f04060a2c15594130f3e1e743cc88050ea21fe43df879500da4f1c030838b18aa09ac2f783e9013a053c0a2817517d90c1e5fd8aa30a122fd20e1c031038508c632f8574838751ec1c6419d863e2ac2078ce711cf218b476440ab805634d2024c1ed03d626c201ec72128dd007e00f8e8f079e428200fc3c9078e3a6a00ac0150a9214f42a38543120d006e0f891f3194d005600f8015003618140ce401f802a070c02481c30462005400d872106be181401e88d703e6549c64d86911295005600a801b0c0a00f429e854706fa0e0422c85dd003d005612780f104aa24dcae1853d002a08341838dfb06fe375433080ab0f2e24fa183c3070a7a151c00d86050bb600f41be8381003d0c1e00d8605007a113c18389610b7e0c8c07c437f81e20dce3318dfa84c315641c641ff843209847dd4049a72e24fc01e95c311ae543c02d81ef0ec64c82010c3cf20a9006e00d81c3127d006e00d88a71189007e8a489428037006c128895c8037007c2a3822d007a0df41bf905520be3f1c464804901d6231c01e837d0dda006c7b8837f20aa159c1c190590702415c6a28d41038603c433895c30042007c00a89230b1a243c432823f22e61cec12b82590256557c49b88cd043207fc0f993b111ba13c49b1404981e200f41be8fc70702415c038837f20aa3dc4024820320be159c1c190590ce20dcc78580cd119e16344328731005239f2467c37d007a0dfc465d055118e417a464c03d06fa0dfc82a905f03862504463c3cf1cf9231601e837d06fe230c73e46ed8dda07fc4ae825911ae03c433188c5007a03c446f950f127e37ec02d95a324bd231601e837d0702115c4a1861f2291230e73f83c71d11229e01e837f11330f241ea90688ddb24dc078866301e21cac347403dab8650f401e86ed11bd1e5e4a88913124e32044a546ed89be03c2230c43108c11b6622484648d23436c12e419d81e224dc395927d033a1dfc940423191ba07fe07884df260d00f60ff8231007a070c07886630c0a14f42a38dfb0d1e1bf405585db28e21172118c0f10462198c4ae85038e521a3a118c03d046224dc16488988463095401e41ff807a249c16493e2807b00f40e1d1f501e106762a4853d0a8e150c49988d71226241c4ae80851a1223cc9778960807b07fc078801f0a8e0e041c1823124fa0b2401e8145033a09443e694c703a6076c12f822f04961c14281951124fa07c40e188d90e42231418488d3267a1e5a0e1d27d03e20d3c86d80210036007c00a805b12722504453851b013a1c840e387eb1a9e557a01ed27d03e20dfc1c1803d038623443489353124d1a4693e90db126224944a3825112a61c8464d8d4f11fd070e01e927d21b6070c465892f04a20e7c8908934838700f449390db01e2152401082510f9a531c0e981cb04be0a0c0e1837f0702233c1cf8eaf261e1b6446941c3824a146493e81f1069e436cae188c3103a20cc0e187650fd2543c3a281790d220d9c93086ed1c3a2532348c30d06121a444a7921b12c51a469dd89008387230c3eb927d03e2436cae180bf013a25340e181530ef61f9c348926111d60c140da41c3813a070c93e81f121b603ac46388eb0342338c3cb894f22b22522463c1af060a0d0417486a1281d230e93e81f121b6570c3bc875f0fc6054c05f80eb013a25343489261182223aa01ed27d03e20d3c86d837f070624b449188cd12724d4c28d809d1276229c092803c8f770a2c3dd48c187aa3f9a453c17902e224f2118c0f10462198c34787c98e561ca412e4231803e07fc2a382310a9200841be837f050a1f2449b88a71186232c46688c7118a086446088c905563d841e48f6291930df41bf8fbf07923ef2461c1ff0f9224dc45382c501e2230c484958111c6021447a48c383de07fc3e48937114e0b1409180f10042152414288c300b62464ac088e9010a23f2461c0f10e56007c2a38231121a2304461957b122e086447b48c39186239c04288fa9187026c10c88e102e2230c62c803c9187026c1558c610079230672882ab1c7d229e00f8547046224840ce88c91216229c472808511f1229e29e854725de24ac12b88f90bb624a410c85bf1cc51f26164892683ff07fc16487c9124d226612c89288f9303c43e4942a90eb0d3c0b9941a8f9309c4a6341ff926e03c4395877f0f9223cc1b881ff0a9214f42a3854311ae021448347cd8cc60b023e4c937065e) (ReplayFast.packedGroup 6 0x518a29ac5550b260de4273862510b214d440a882d18e9379e48b8023090a062c1ff807a9bc740040658f149bb710a44914dcda2062c1a6d3c189030a008a291d15f0a4512d625a92e29b4b01dc2074b9d85920b545ce4da1839a4a3a6c6c35b02620792668ccd105f9359e05780a508c935960fb892c9abb137ca5b48a784e20cbc4534d5588f257326a7c2ed22fd352e4898d4191b2092a68ac28b1a29314679590af1d3a349c3a987fb1a8231448514d41805205246a090c727464352693c041079e349a6a0cd411d39351e01681a3231935066a38d41052e43526a3c0370abe1db43b788270e6e351c1cd848721aa42fc8668625189610a485b4d4787860f7427490ae9a8300a40a4848701f6033485f4d2b8aa2454a693c1490052018a68dd1d10f9d33de2728484999315649274ca9852235525ffcb97059a28c25f5c6af06661b8a5f4c115196d2c2603a81e49603198c347494f929e2c2458085bd1619253e5f58be90b8a2ffa01dc03b129d15c601d8570992700ec7014c7d807637ba638c03b19ed31a601d8d6698c700ec9c94bf38076573a5d4c03b19512aae01d959492d700ecab849698076566a34bc03b0d2d18ce01d863292ab00ec9a0492d80764d32070c03b01c117d601d85f481af00ec06b471380761c4a0f2c03b03c9025e01d9595012d211e3928dfb0e06197c49686e08f8b00ec4a783bc8e1b03240c980fc8dff169c11583a90c2915be26d8b808a3f15bc3c9451d8ab2324a0f1c627055635548c095b283bf379c2a541d98aa6349a0e8c01d045d06561e58cc882cb003c97f416392d20b0c4b5404584c622a201dc03b0f89010e11b884680772aac0ca803b02c605345d48165032a050438686ff0d1e147c27183c31a82524c01d8163029201142a98c63008505960ca81411a82121c01d8163029231c20b1c1d1092e058c209803b008a07446a38c590fe6457c3fb88630ff61ddc3f8855306ea06540a081650a3e14740ec84e3078616243028d411aca524c68d82070e7e0a44313819111761e4c3258d5d0b221af44aa820b0bb5076633881d11a8e01140b28bf318d107460ca814102c61bfc28f870d07224b0c0ca814103c6077c37f851f03a20764386869516d2352a0cac19502c6077c37f851f03a21c346958aab18e205841c892c30dfe147c386869516d231f2698c777103534ae6958aab070a1bfc28f870d0d1e125c91184e29a572aac02183c3008a154c0ca816326ca524c6314c938522491a631c04518d2324c631867b108906560ca803a98231d4c9e341958dfe1c340ca868f1a5506560758d4f292601140b183c3072206546a38d1b0aa6032c91382911ac906560b18391078603ac6a794930052011420981950e9e1d4c3b987fb1822032c14480fa832b00a403184e9032934ae0758d4f292607440ef8161005201140f1851f03b2138c5b48d2b1a96032c14480fb0eea225c70486271a61353e0e881df02c235060b186ff0a3e1c34347849126ca138a69ad175104e1cf2690d5410556223c8e88d0a97a346443f891d10196189c6aa855923222f443fb82cd26fd34561558d0a8fdf00c4a1387ee99db0544a404cc98936326c9d4938299670b145c74ba983c6077c0e881d9175114560d18514995f154c9014389806203f48f483889937126c39d4c75ab3e002414d4c618502004c1064c598aa600c48d84c1198c614bc690487b8eee21ea5e8d1910062509a5d4cd4b18fa05246594b7d85922e6a597c49107c2125251bca3717a2289c1698b6292af1b3402a4195807e06520b1caab03b207440d8803b02c6068c556452192ae2dda249c5450a7617720b1c493083a058a249c51d0a42516c249840882c7058c2118d8c82c72cbc290845d03be07440ec83e118ea373401d81a301d6052c0b181b113c12cbe30f85210a3a2df42048b2e972718ec2a54b7d8c3e124c597c427083a376a249c5390a3a1484a54840b165e00441cd8b2f07c2124c01d4b2f8846109c6d24ac7813a4b02549c65b27dd229e1c093b3057e1be44534a7f8ba617644954a5f87222fea20ac031082a0e22170c6270aaa1b3c2ca864b111e45b48e882e093b702bc059891484b7096c9c34963852e05249a849618ab21084366919d071d257e33c83d1070e1fdc3f9886322be45724aec18d0d72515c17f83a903724a124abcb730a0a2df24aaca710a122df24a9c44d04b9254634c83028b1b048c092858c929f0134657494d8e32190416886d5254a51b24a5c7272a8925260fb817d0361251e393833f246d250e0598022928311e4a5a9324874f4f641d34477819a11da49fcbd5166e2e3c6408bd6927b297c53b8a9319022a5249dc4d5238124e60f7805b0b1f46d4a8c458da342504a291c58f0a46163249bc2a5293924d601494148ae315c4ab74933a2f64bf200ac0152ba91ac600a86b0831700540c54931802a2b1a497c0152b1505f600a817c925b005491e492b802a5612494c0152b11249e00a9288924b00549664923802a4392490c0152a71247e00a94e6923300549ae4101802a04022fcc0150bf1245e00a9368922b00549934913802a4802488c0152601243e00a921e921b00548db490b802a4542484c0151725178e00a85e280470054011454b802a152a305c60b0dea1a12483c9571701240636685ca91ff14b445c48fda7da)) (q (ReplayFast.packedGroup 6 0x320458a54c38ae23032a5ad121068952a62a891509217074c03d890a94eb4ed4535832314e92a1618a8a6a94d30c241908a848bab0c241908a688ba317542e8861d1255369682582331f99062e0c58da482b3048c0ac549785023352a49c57528ff13541dd46698cd215d2a3dc54b076319a41d8547186b20792099c04d02660f02a37d52b0b8d516e11b8fdaa8a7369c1a349638052258aa1fc287068550f61d98022a8571fec8c853c38b5e08aa546d3c3151a2a0418b8a9ca84f010401f8f84a83708dc72a5415a0c208dc7e35413845248e463451538076454c0f2540fa2e255f44b5500da01a43528a3c41f228d40368518f2b0a3a4032a04d0a31d3a0f5486853efa7de08e41198fd2a7df414411b8fc4a7cb230411b8dfca7c70a7c93f42fd85460a9417e927f2ab54f66828842520854f566fe8239003d4f468cb8b68a6eb13549ba53c7826619ba3e2c2f527760d642b893bb05e61f125d6c29f057d0a369e1828c951b0c241918a8c95df2bbc5d6831717a54f0e190832d062a2eca9e0c4a309094efe027817ca77708ac114853f29852e6639286e094672e645198a15059628929dac31b064e0ca454e53b385922e5a9d8ca19147228046408a3aa75b2fe45cb939f154513de61a8c25178213dc5a44b99a77e0b2416a8b98a753309c9bb8b4aa72f070450c410184120402513ca292a6e2f7250bd3b5171a285c5134b8d971a4eb29cac1ef12f90e8610383a0a7270d1ca66834a9e0f01d4783538d858a2e929c4c2cd05a62d4a9aec4d5254a19ba963c1cf03ba05828c0ca012a0e2d22682c71718751ade04b849486070c0c35986b694fb0b441618a7c90972a6c53582c714ed17d61ac87130bea4b1a418c10900451f0e15e862d8e064d72137c7c3200e41e484890830196212c316826e8f874604066862508ea20c441387c3111e341480288bb200146068408ffd20fa032c31388bb23023412913d22718d14dfe2d284489fc719ec7f1536998fa176a9b1c0e109090bd62d782f4a6bb16cc9445351a78628fa9a6cc57092949fe35c927ea5c74b8c27153418ad2159c7b94185853e0c0c0c4818512414cf62ec85d325114c1e0d69306a473005c91c44b38966025a99dc0f303514cce9a1849485eb0bd411552cd976e2e5c9668b6ca65308a411580110a720832983d2bb03564c1a8c5c4d1092d3136626918aa64f021453953258e562c02606c03b077d0ef6606820d001e004ca5683bc981b14dc29d8c0d0779468e00780172346083298bc6ad262b556c45a530fa5121c4a983c5370f894c0676790f507aa44ca4b4c72312d14bfe26094eaa5eb07340ea949681d303a40114cb396ca32cc51452e58b464b1e359854aa1b74b1c334854aa02b282c1668b529f2b436c5ee4999934a0b2c4d84997a1ee416c80a90f3108a3e524b3c99912ce0b244cb52e3894a12525cacb9517c50ec61d8857495532aa40314bff97fe2fe290dcb8f24362f72966c1c117f14b0e5e3805b14514b0631d80e108f604fa952caab09294a3e20984629e9b19ec12d46b78d6e152a5dec06b17793d067a68e3b029a3b3a6bad1fb1ae92e767ab8f3507aa38ea5c6cb9d17193cbea798f40971b0b345c64e339c663ccc71c83c91e7138ce79783d5078e38ca797ce31079e3cba944c66b0cce152a942c35d04460bcc48481e4a5034e944b7527d8d62493e0c58500a48f08bc2a282848b5b16b4389523d8cde1c4a4a4c117129148e600e813ea46f0044023522f85e60d0a913c2f303c9488e256813ea43f1b6c36e871297932e2c1638bc8a4370b3451451a1865a28ba8c6d1a1221f05448c650459cf6410c1e49044896b013425a50c99cf6410c1e9904aa133189c3c24fdfa4363f7c869867d21893f7e33d8683219135fe0178d7e9d7319ec8524e61a8fe03f272cc3d51cb937f68878dfd1d560f1c75c48c19fbe39844608e589cc30f1c1e48e6098a33144828492b92561a3a4bdc08b011225ea666c085151d05760ae815f03c9007e00f8ccd2131486e829904f0cf2412a422c67b0aa22112901c6e324031c0c8fac575121947369058283057546de18086b703bd46d603b943ea14f0ddc1bc90a6972b2e541668a2e97632ec418b8be29bc3157447644e189c21a4a4bccde112f13d360a881491e994686717814d1d2d46360a48f24a30f39eca97904a98a33144868517b829252028bcc22503bf082c0ef51718e061be43474bcba2e22f2c547517186460c845534e9189a24c426f0c3231bc1070e0a5938d03861fec0038753126925e64bc832d136d333685683d51d21148e66686790a461fca8aec44908c545662ad842f0bb92f2e1968bcaa2a712ac1dd4d7f8aa635fa8a8c03f0ad24f92502ca05278144860fb81810361440e0ea81db01d1439648686dea1b70b1c5c74acb9c522b2c56782cb1701407e80f8b80a15f062c27f505980f6008a6acc6b109f531d663a8c569a0700b43ba875b1ab12e460a68d0292af068c2aa895694372e4450d92e4a057068c83e4fe79e2a122c83e4eb59d6a481a7dfc28705013ef65e382cb172d3d8ead884ca9ec321042654eb5a6da5292758c63305011a461a28691068d3abe27c8e718b5a1042731c111054d340e1558d029c3b1ac42804e0995561212701c0cd034600b469a876d01f901560d1802d00a937be8bf8c758c2a) (q (ReplayFast.packedGroup 6 0x239c204427fa57614e413f93d91fc22b344ae84098812452213fc34522920d6413f848e85fb082c152811727b2452466b888d05fa1b84a7b546f81d6588c12c8605161e191c95d8b730a9a14e45e68ce706360d843f385230f8e0a748ea86bd11ce102436f82f5282a0e1c4af87f521264694a3751d5982e190460a4647ac46130414382a50546191a5e9c32906362f4a326c4c123aa109432652138982125a511ca2314513f868a48cd727dd162690985888a47414c82790430a4639ea72ccfe91cb23f82b11d62320be0f5c73e562387a20f4c7445621a0c2109c82e561f80b639f2679c26519e6356c4148c66ac3b41d433c907884ff11e4257827eac37037c1404ea187ae3a82b0cd285068504ce09983e28e5b07f43968370ac2f12d4224561583fa2492b09c287069558460e781dd02d1583e1b682f50e255836150948e844f089c12552998c024a6437455d9a9da5764b0482332c170f547f05609a18a08cc7f4553da6260ee465e8573058136ce2a996089b2f50d46cb879f011236ca022d1331d9e43d40228faaa94f54f47ec960f294e581cb05960d047a0f54b0483a921c543ce8798f4b226a2f44819560fac1e581cb0583d52c19238e15e88e30575583ea9e9607294e582c8b794350f3e1fe4b0685c11149583611c909cac1708e474b560984c62292b03c239218958163009296ac0719841df5601857a3fae25a82ba99d33a14843905b07aa522c7bc908719d2416a7eccfd91fd608cc8634fd9847208dc7ec4e5d9d9e08dc72e5431a26650c476755ff9376021455151f5844a47d2511c3230612288aafec55d288157ee38985710cdd579eaf383e2aba34a2415e55958b4e1cac1b895952ba2318aafcc5530aae424aafbc02b006238b2afad0430472418228ecf1720be425428e9002abe7418c78591d91ff157c678c82371de957be80282371f753fde2df8a468c8f3fdc11c8646abdb037c14255eb831e00ea7fbd04320a639ec7ef8d931fed191e8fd8e8b20c2191c84b55e98b7e2fea7b0c7f70cf23d82aa1c29f05794d5e61e84c7186119367a093568c8f550c31390048a4f19342938646a3ab475473e4c099812000a8dcd35b2372325a418c1191061579e22983c0a9a30924a6855e18fd22214af055e58a122722af1c90d0e2557862df860eabbf3a1c3668e8aabbb004c24255db81be0a0aaecce97046639729b1d36309295756a938369223a30e2ae7d0e3161d1df63da877ca97b1514a5e46bb8d760efaae6c6ad090957260d18d02a65b1c7c9969486ab67339cad955c386422ab2addc913049547d646c839e96ef32348fa4a6194aa05c457843258bda17ac530419d833a2d8c537832516ed06760ce8bd306562a420cec31d03391aee35d8570a3b7074c8ed55b386d22b1e3f191c5137e2cf45638c04ab632f2c58346b18d6213faad3c35b01be4c6a316c70b0c5954e614187891751037e06f9538ab470ec448654f98e1e1c0434a5471830655ca798c40d22913cbe797841f084a3cc213fc5a90811038e07180df28e209fa6bfc5671afd16b639394f88b5316a42d64a058b2a2812526c2d51499566e9c5832d06422daaacac35b0cc631f2ac7c4251ab5562eac5905f078a41a2ac5c3cb07a24152ac4c6f325515616391892aa9d753ac57b530f86b64c3a7a4c1a11e9155c614f82baaadf0cd4100447f88fe3562a5ec53b0bb5523638187050ae9249e9448926a8434cf46ea921ea76b032c4fe51db839606ba0e1c3d30385148e1e8852283c70a5c0f14bd185222f42170c28f05c1388e0e691da90eb07b443a4829884a20a2324c1f10c912926a5e8e228bab1754524538ba76a52322eac31b0ba91c36016870c808700bc0214d058e3a34126aac6b51aa9042e098810a97d71c9c5f548e5a8be4e2a09bc13711c9238e02688e2a53f0a7c176853b0a724a7c11752fb8a324bea596c029165927f610189fc90eb145c43a48298b2a5082363c3530d8d14ce29988288c9317b43245561840a569a3b5c3530ed52bf652b8afcaabf515ca31533b83d24ceaaa7d54f2abe0c7c1928a70aabf2d941958a96aa9f2afc5ef831d1705536e94482c097932f2416194daa72f30545b982d11799486e5058a4114424e5c5214a1f85aa0b2c50f4c5b98b6486a659ccb32a8f551c50582c31431551e16482cf16a528569c082c3059e2852aa2ca4305922e9a5becb7d146954e607181e48ce700740c48672aa6f39f42128e8aaa5f107c839539f96ca2d4c5c0939f14e14eb69d68bc6a5f34be455153b1a76228c2a95ca6501462acaa91cb4b16622d2459481c116694b369668bfaa5f32fec5188b9716da4be45db44bb8bc612eaa8ac42508323afaa88cb0b15ee0b2c56f5467a8ce27e45268afca9cf27d458e82d515f540c6818905ca1b7436c3894acd95ea2b324f7c9ef13e15236a73948d15fd513ea278afa881701dc205504589c612249a949d793ae27c24dad0450d9e26d26b2c34b1aca0d12a87c4c11996131658384c513e954260f6836894af295c1928b22a9f31ab438944c5898a2c5aa79c7050dc927be4fd830d13dd513ea278b1ea9e30c345784113820a044c011528b824a4a2a4ebc9fb064a275aa75cb0d064a2942a73c31f063a29621b1c71f06c5537e26091c11b991d8e3b1834aa8a705f4a2954cf884e4242a66cae5162e) (ReplayFast.packedGroup 6 0x410c73d83d511ed294663980209203294418c8aec827704ec4804a3789a64a9498849eb884a3a9a499c9ed13f20b1c4f549018166542a20bc93300d90616455919f0fea16548d28fcf12023f52010c61f00410116a708bc6804300840c2825904ae105c2719313134e33ac0228089142d234621e88b4808b008412b8185082e138c9898ceb04a201142268431075233cc9f247c5810a14864688a7713ba0b3454d441784ae0114010818504fe3a9420b8ceb2a7a113421e95ce882f011413f862126023a94128825700420614a5384172a7a113421e90e3146e148414f8fea882f4c0411b8ea504b2280c4d3829f054a02248798a17089a105cb058e5c882f4eecab787c4808b0614010825714664c4c271912304fe191c0228417294d4156151849699e754f462d40218c3e09440c2827f04b218146748cf3251a188430d905522860ea48e48b0f0042117a8e4c259131a18142098d7f2c3e27d28a1c18504a209fc3028ce919e6188430d9055229210c45875055a51a138c12c8fd704720ea48a182f52392117c219907504ca417c73e8713079e12a482a507591561fc48ba942920ea0f5474051c99fae3f2e1d4843099e70614583818519e620a45f34cf384a247241d494152bf24fbc3028cf3030a09fc67484e32626126412c8413070e102c3f882a50912209c310861b1376021455181071d6257bc9c18fcb046e42028e4c185229210c45f3519b85223fe2010d4fb2a6e109421e80209aff466c6bf519f805e4fca8cdc02f0b2a4fca8a1ce7b2bea0f548274fd7a82a35fc11b909307aa3a2a6bfcfd107aa394a4afc1070929061630f818492170af415d928903b61694485492f83b6242a3e1c32d06422e52203c1cd125e06c21d0c633054d06161d0840704ae1f0c4af84511afe0612798ccb7057535fe323829f054a32dc15d8c5a830b191c45a8413030a4c5c8c94185853e104c1a38c5b24fe0aecaad81390309191e7988d7f0c8e28a26bfc2d3059e2f724afc407105358842118425211d1f0e203841308a2173c45a46b78112022c4be44078742095c22b86210c363f5c4148521146e285c381870f053e082c152931326360aec3e1930f027224840e581db080e1ada414cfd704fe115c1d08257161e0f0c3028ce9282a0f7cafc895f032220a435e8d7f070e1fdc428851290530f0c58786e5105247545b9495f961e50541e1860512be102c859c2a523263f6e357834292bf0d1c1a582df054a257c8cd8a8a9fb34f8c1a54fd78c36188422b845104ae0e842e78fd70a4228dc50b87030e1e0a7c15293130576074c0e581db0a021ada7ebc45708a2095c128821704b22f3460a871f2b6535fe8468d7f20cd335e26882bb0cdd238e1a3818506951b96152840a8a4328dcaa18a1688172a2c11b895e8743102c47182570a420e8422b84510dca316c80f8667116a47240da81cb057606dca898c2a8dcb3f6445a440b91c6095ca7382570a420e84310845708a2102c37288b48817102c546914317333f5c11b90a28817515c45a840b1731238e12b85210742188422b84510786452447186e5a33e556c37248e3a7de1814471914919ae3f64a898acc9fb34d2ca2b955a99af452430288e319ae54846d7d20b28ae102a66bc60511c64fbca274b99a8ae4c541804aefa286428c213909e8a430e8430d8457078609fc12b8b0f1fb24fbc1ef8a37142e082c8f5838f15de48045cc438f99ae506c11b80271fb63d7c7eb8263071d0e8622b84510b9e22d41d0845704ae1484a898a3697a72f34a9f8c148a43115c2288257161e0e842e782510a422e642d786af0455148630283c311ee36bc5e992130c2a544c29043a188ae11442e788b524b6114422b86210c36095c12c82010b9e0f0c51b8a1704a20d6c98991eb11be31a411581d3027214fc2a285af07821404242871305722e641158591045201942e78daf146a429c98e90b3213e42ec80490ab005e0e8298ed31d05aa2f3292dc45108ae095c2e783c30c0a452458788f72b862f32909d04d0472423a80fc2c103a60b040e581b49fc30a9c06f8920851f0a3c14c8efa9e632e045b282d5141528be51782d317c536be5778dae99af43448518e9d1b663e3a596c0cd1659257e7e88fc712be3d72545d09320c23dfc4afd5f7196123de8278e7b20863dbc0158cb09053425c7ea906310523a32471ce7b208641444148fc4911b07ac4b747c7862a2f12326c32d062e2a2a14ec509186909fe30f84c104ae09fc14e869308122da214ec4c10d260964260825704fe11441f184570c9a484c3e3829d0546238c04489a68f8f444c9898cea8c9b280c98994d9120e0b3c323c2d1148110269898c5a853b285c98993b684ff1304349840904fe588c12b8259144e4d545f38ce71462191c80f831b06c21f9c3e3864d01d60a74a7d8679011226f2323c6470c9910262608693082609fcb1184c104ae094412c8605144e4d5467386210812407c18d83610fce1f1c24b80eb25760a74291854d111a2fec92d82f5282a257c8498e8910523f42446c64117f11026b1184c1092e0a9408b86e71796148a13fc4c10d2613041f1845108ae09fc2049113242600cc323820d0a6e14e41e080171e61102626082fd8d264eda13fc4c10c36188422b845107c6095c12883b111ee4c4c90984c128de0bf495d853904fe)))) (q (q (ReplayFast.packedGroup 6 0x102e0fa88c286073ef45fc42e9821a48820c2c61f030907860ea81e1298506160c28021077a0c0c12c825708160ba44d786b7272d0ba61818259030a095c205802105d2464c08886a90d5a1aac24a8485003a103c57088b50be90ba618182e90786096422f85f7030a095c5488a8b0e4a0084208866904162892208c4a9076a082c34b95e2860706140108303077b48a493a4303830a095c548843105d21134545840b07861c94010825119a2186c1d4922506064f94565820b17150c0e1de820b0606239c29f8efd08212a460108cd102cd2a2e373818491ef0214425440b84b2102c41485cb8bea2c3a205c40b05d20614946850304ae0f0c35e80210c0a104c226953d04a210c466883a9244a3f5c2e5887911ee0ef61a183bd2b2123de81882871afe5724785469786b24b1c152834288170ba40c2861b251a095c302840b10524b3c66888f70d2e2a2c529440b85d2181420988f7047240c41c7c1a714a90ba612c82e9071e187c2054a6994d254c45484979802e011a205c02104ae39740c242e984ae102c22b82e90baf2db45fc82d1178d0ba60c2802108ae186c226820b05d20a940b385d70e4a239c2189193245239c44bc890c85d30ba40c2440b84b2061412b8251081600841c7861f1cbb3344926440b8c0a104c2eb845708620ea4668840b160d061630f818499d3075417d4a7599d2513a35dc6bb002e0064af54185830a096453a8bcb961e26340438a5494eb061412c86b704b217d24dfd59b14e917d64df80851559148e8fd82391fbd06160c28457089a2f2c12b85230be925e600b94928beb0084a2789788a47061422b844d08622f2c12b802104b209441d493e50bea2f242918e5d02ce39c477ec01728fd2f2e22b8bca9cbb0d1c35c852292f325e41a5829f245a2be24bcc01f2a7a2be22face5d12f202142fa8a969cbb007ca9e91ff1332021454b8cf3859629e2674c5f517be0cb454b45f586460c8455f4523979248949c941858c0a20a40c2825104ae0084310861b0a46588c281928d19d22c3c7eb823911ee0d2c1a38bc905ea0bb410583590ae248b42fa4523905218140108259071e1374a648ce906960674291418584a2095c30284130862115c1d48185179223dc9f794eb251a4cac58f41858c0a00840a08bcb251a3f5ca2788f706960d1c14f82df030a3c2c01695f299a342cc3734ccd854a3f6a5e4c2a506952e2e18192290ae92df621e8502942b28545c08b6505962d4a584c8b5272d2c06580829705163bf2580cf2d0512403a570c431116a2b8257ccafb163a0b2c57245f5868e4d742fa4303853e0c0c8728346944b24348c94a159f2a0b0c1688ba4919707d446549db9212013a4dcd28924e926be12b8aca92f7276c6d0496392124872468cbc911a101ce0398b0891a32e045a782cb16c1232e08688c3a612058206dc0db17510e3e1c789b89133226487189dc91330c848d04847827255c2403c67b0aa2258a0c7c3bf181a005c0c7416382c6259a394d4c70f9a0a7c8a645c38a8e1f32281c8cb1132230a1c7c97b100d09fe8a681b5228a4efa010c27f0a06008213fc61f0b860e3c12b8251004209fc34991710e52136cabb825908be211caa389af130a23445ef4729aa8e1ca4abe8457089a24fc42349af95ba2b3c16289f0816f006405b80de8a07198c281428d851a2b324afc65f2c05211e9c08a15144a0b145c545c380421ca4580861f1052170c1c780210e52094412b89b504fe18140108729108e33a41a2868f22e21974587895f19a2525c7eb80db0815257e394868f0cbe55f412c91a30752136c22f8be7077e10cc94690751195211e0108b7d00421ca41a583450d1e45c432e843107523344a4b81b912bd1b960dc84948b87187c4148021108e187c12b838f0b86181447b8c1716e60ca418f8af88b87095c128838f0c0a23dc01091712a9e10c41d493ef26962b321c7c0210e522c0401093c90c3e00848b89577071e095c7f5825900421ca41c7825704fe0944105892b135e170c22889850dca448c468c5c511a126be12c87292afa115c226940f1fd626bc9a48431294a4f9437249afa76226bc49f82c914f2294604289a4935f4ecc4d746e594624ecc5e3438f8c3e0e3a2e1cc7308bd0e3e010838f22e209443729577053e008412c82870ce21814528845f086620a45f38b0f182e4a347eb85c3075241d482f8f7120c63fe42b490988dcb1814209845708620ea4372928d1fae4722372c6e5160d2f2e12c95ff160d26be66689ae96fb1ca44dad2290d1d0e3e30f89b50042095c423838f130a448c7f586050b8a2f2c191940916f92f2e12c8089136123464688dfc96fb171474e90d121463e3c86a802b011252a24c2cb7d17990e3e01082590e52211c302841308ae1134a07951304a2082c4958591071e37f400f823913ae467c4c28b1f00b61b3c756438f882639745e58fcb071d26d60108257108e26d46798c1722922c7c9f78251075133ce01088470c0a104c22b951311ee56c49468239163d26d6010825714a226d4414860517ce2c3c67988f6936b1ca4423860508261134a8988f7281e56c44da928ca2874cac84b86d1211d448eaa28bdea1e72c7c5ef83091785438e19189e69fd727d457d82c915c926164c289869cbb4f4c4f94a8b951633ce11c928c951708e454548f7a09e) (ReplayFast.packedGroup 6 0x2894139806f09e2104c2d688f90b221f0c33d9115206658247f4912d0c4e3f7c3de834c8b5b0d5c52887270b5a3822528d4bd0bb612142c884e50f8619ec88a806b07e51f0e8ff8b1c8c7f13c42ae806f04e62894100863f04121f0c1f1839d0856112c12e835d0aba16d483a848f11b235048e685a7064a23e404b94f525021c548dc955291f311eca3d47c38c7e01bc139855d144a0824143842b04ba157420983c3296241d424782a311b235044cb91cd0b4e0c9463686bd070e1fdc43186890c96188c75d854a8d13422c89a8ed11b663eb231fc06f01ba13c6037827309e249fa2a3d2ab17d623b2279c8630a4d0c9630a86ad2606011a14ec29d15790c4e3e1852084eb09d494482c11226151a15ac5eb1685039e55f8abb14ca024e6848a8880df09cc2ae8a2507be0f8422580e725ca0c4c14384c108260f0c2da824d04122e4c47c8de10bb6164415a91ff00de024c04289ce81270c94049808512dd0c9619693151cf63dbc821863f007e02149ed4093859a2942037cd0515760c947ca8883111221fc44588850f96227441191c513c223c4559952b14ca29e44be88ef03de146c935925904860d5432a82cd274e024c37b806f09e61a24313857d25710ad615a8b1c91f31c9c90142b58b6a29544fa81e91a0a176c58f859116362b9432a82cd159226344828b1526f617b468b888310fe371c2b4877b0f9622742be86890246146c5b8815511f20ad25c9c42b114e4c4c955892f05820aec37d866b28ca0dc49699364969f074c0ed8b4e944b5284a514927834e46aa084c2791449039e189827308560f7c104825d01ce12241518109172623648e640e784ba08242ae84d1054e4d9407394630c72236430a8913239a0a1412585d3246601d44934b938ba61764a5085e10aea24345c95315a0a608cc7ea51cda39a0972972d51306254b4e0e482a70aba3874a314313a8c20c4a540c3270baa0c3c54052c58a8e0b02352c0110d494a96a68871297670c6c18783291765334608a810700450c4e1398391062531862ae8c60964b0d5c2e994a10e4e3342189cb2509a209cc9b28313133e2b540db9111810a29c2189c55d041a004c0db9111297a176c24283fd1bde2c042ae820d002652f42428615062544461ab94a10b5a1c9c88851cd8aba3784a51824a964b09cc0db8b24a3573c240d1904c964b53749b284d1085637bc592864725492c965808a6994d20c9c18e8afa94d3295418d8a9684e74734a64827294a729a45294acf925e0afa139c5df159e473490b81cd0396072412693cf04e61c9c98a811902121574a99949f0b4a384c2ef872706ae124c59291ab114e4aaa75cceb92141447e374825c9287169c96292aa84e715742ee85a50bbe527c1398acf242e073488f42739286473410493cf0bbe15744869441054e124c56783570e4e485c0e4931704e62c924a1c3e10aba17742d285df293e250c90b81cd1c25250e8e682a725a608242ae85dd0b4a527c100846312864b9406f80b504b94b961ae825c9287250c70952d38bbe47342ae944125a60a9c9a6855d0bba16942ef92a3092609cc97251aba62e1c0c3568463235642ca8e6d46123994c5e1f1846308860eb4afd51cd8bbe2b3c3938357279e124c8e653158ab635fa988c3df0dd147362ae820d293a1774a20801318fa4734337944b09a212bc1f151cda42e07240e591cc959f1574a2084632c0a0972542c5d516b22a145674ad3810a2b4a987c08912ed4c266a0825ca5cb125424b84d109094a965c08495092e11a42688b6514162decaea94bf26bd49fea3081b6a4b719ec69546a98df61aa2283cabd0a0e30d291dd473050948769728300a427026c3634b25964a0f8a580cb0129c5480648f8022a3ab24bc15d51c9ac3a41c261bd091210a19e48464b63934e021c2904133826605a25a8c92302d129ae53582d513b12c9e06f827c9413535c61b464994122d445b18b270c922dd28d0c6f301f107860e681e0a33f05fc03d511fa23e119a8c9c6790aa250b28aec3db07c2332a88fc3db22b944469528484a1c701ac4fe50e186b209f254aca7725062a52736c3c71cd942ce24790750909427e3bb8002986f305c2838c36a133194c6e35075aa0a125a4edc9db004541666048062838327340e0899e9fb72e9c9418c309faf07e4498431386260c44a86429d853a30f20e0c9cf134a07044d64fbda2fe1252668ccd121b53e5638e86108b5b0d5c2f085ac81bb125c24780dd23f1384e709846297734ffca1741af83aa07340d74b3b8bd62cea5adcb5b1772540c5534bb986560c445dc4efd86ae0d641464ebb8762121242fc5ed10bd33a66749362928702bc4a145e18df6178272ed23b28b119a61da866896df17b407c4b61883240a25a7c07b0bc52c9623183af088a10f482c4a07940e2c945b78b610c922d3a6bfc90d0dc5352e94e830a99a31c14ad14b9b9d32427c1ea90ca971752fc9d04ae7a1f2106488d4ae1946a4e645cd4a91830613f2545c42b0db1289613b8d4a935f06dc9048c2a926710647904313957e0c4c54446a98e061c2c38790da81c7038c14046978832109488f45f792660b141698ae68b5f108c2138eaa88bf0c541968bb885f30a5c0e8cebb222243841e790fe830b16bc17c81d118c500860c280210823137c3494185830a008408681850042)) (q (ReplayFast.packedGroup 6 0x6340c48a09081e22d40ce8b9b17cd12e622784312a7a01dc900418b84b21b9c397922503a6093c25c845d0a8e4aec29b85390c6a0efc0c588b5206518d68d18a2b27de10f45844547959620a458744b983ae074c22784310f7a01dc4b58a2b00450d8e0fd825904aa093c25c8111296e1e8491884d509be0d8c2a3842b0b4a54ca2a3d2c70aba08242a38923066e4aaa1b1c4b9022248c4a5b84df09aa368496394c9049e095440c839903f609641b182f5075218d422e8a0f0e5e530c45a8be702d637f2507c3a91baa0cdc224822b0a7e47c231ac24f06c60ea41cc84308a3b2f1c5f78b3915462fd45a28bfa86c707ec25c8111246204bc080829f04120964a6494b709be04b426a8da1258e1e8412a88190732050449187ff06c61174202851d27260d1c35993628a3b0a1c35e8495090a188c28e863517ce3abca88463583a24f946fe8b0f163a19ec5ad451d8a0620a428e436389725324a5b84d5022248c4104825909be07ec097829f025a13043d08287049e095418283990282104c22784951bce188c31a88e30d7a0d8c181851d8a3a2c1c5c494150aa246741c344b990320e640fd8255049e12e4a2f87a1092a06e43b18697a66e157450744b984aa0d0c1ac834b049e20641cc81fb04b212e408781032576245c29b853b1b1a45a40ae82810ec60ea434b845302651a5e2188c0d1c0912e640c839903f609640b392311b421e8426e84df1fd2117457583a9201a0044106853723e240cc79791490d2e12e483ac297278940ce9cb850317cd40361d4822d29a214fc8f884489fd310c41d48aeb8dca1d8a40cc1d3073202e491291ed0222043c08184d509ba137ca2f92bb04aa14dc29c922f068606340c48023007228ac1dc9255089e22d45f38b0f272e4a3411b8fc71ca636e47e8469790321a5c20f90e686232bac1888a4e9f2b092cb0294e8973f37345cf4eb1a28e524270bc559233933a65ad90fd084644e25adc427084a43e240cc697103129be170894f201a2d6ca2b8ce885c3230400f8e331bfa074417081a10532002c5374a059c6600b49f288c1140a37f26edc24f0751320606081e4985f1b3c6fe4bf1809e514a540ca811509242600f8908973f3ac4583439983f60e645cbc10d196e24fa596d08d03463c5a1ccc399072713741c9839502ce04441064a5f8d06531249fc169091a05821ccc9ff0732059c088949c92132fc44688b96873310bc214844f07320e5c0fd82590982135426f848d090e48c491287a109fa32f449f890900ca083412a824f050e0a7c3738a7514bd295e52b832306422b1252fd0a706c60c1c8268f271f163a6459690ba927f1234918844f09aa04742149225090e13f40fd87a109be13041cc839704b208346ed8255049e398c10b8305127e0d8c52f8aa317ea2f1c5f78b39168b028c43a493f860a0cdc1b186a795462fdc5fa8bc7176e1a9c70b436386c6320449f8c2f0b060b2c5a284a1173d0d8e640893f06c630ba6d9d08d1d0e0f3c8334ce784b20954aa78bf19b662db2321c5510c851ad69b69207045e1ad427d4b97972e4eb45f88bf70256339a1b1c3631d77160c94e4eb1a99a2b22640cc23168e2e8c6408c2c9d5f022c5514db3970236cc5bf4ea38bbe4f3c6bf4e098bbe124ca20923a9bb70e646ed45138346144a321c6790c85381622e8c8d089136ce2c1939e98930d2c1a186af2aed151ea51955d0a8d30a66188c491851339e6d98bdd186a2af45a48c2528da05cc6734db3a23a160c5fa8aa316722f1c5f78173240a339e0f694fc968b2f5c55b8b450bda495a617cc2f174a2d246408c24911b339c6d981ef136107a60f4888c9b8f1b9c1a186af0dbd1f1e12392848c9b19343e38ac49b67339c5144daf9d56107c75144bb803a11f425d43878aa60e1a6c9ce051639345e4d29283138d33b619192a898db1574a654c1da1c23ac208dc1ab0235262e04d80a313152ece0428ac4835306a458c4b9386ea0ddc86b4b258a32146c60e417d8d062512074c17d01d114165ec8505179928265048aad157e141455c4195a186402485d90ab219606547c54a6b94d62e02499c24b2206350229ac9331e39106e20d853495eb173c6d74a5183064dca170c23505c1265e5d98af4929b0cc495f46698bfa19a247cc71b2b19089e05682268f870ccc8f347bd80ee3aba3c2c1db25810876378821c85630d44158421185220842344d4df26a91a062a88784874f0ddc1d34677a792503a31fd179236d17a618f894c8bcf0d4c97d4159859205622a3d4bd2a3e1cbc91e44f189ba01ba0ccc5e70bd21e4a073cb1f1632142452a406f80de0e44139406f84e601bc215844b0c7e15741268547144a0f8c1ab84f1078616d4a5880dd20ea123c08c82a3050e572c8ea81990d0219dc8e78b250d123f7c61b81a701ce2952344c29d212241747438d93200119de1ce911329ea4a0498a86890e2a19dc38c8aab2bf6573461e4681833218fc2ae806f09e2037413994b105460f8c1ce844b078616d434091cf164a1ef4520829d02a23b5c7248ed3108a39ca3dec6830cfa44ec6768eda8d03444ca7a92810d121a048fe4689a37216b60428ab2833301bc27880dd050e09cca5882a3091e41d4215863f0aba09342a384130786265c6368689070e1fc43fd91750eba16b4842904b03323f322d6c55d0a8e) (q (ReplayFast.packedGroup 6 0x40ec51281a714aa04146a0825d25de1862433d4990826219c5b046199eda40fc73c861f200e177c20994991d6d023630f828d1f86401c69d8d3704aa093c73c8f6d011a0a9c30c811714a9186680781a72075023601f8027014a02e40348205060a215c0a4805d11b627dc4f889e90e921d3411f87310eae031c064808d03da5064931428d8c3e0a342ae88ed0c32215c1a0861d94aa068c81d4619854e403c2ae88ed200e0a342d3903b0bc2069c52a947d229a4bbca6d8dfb19d50a362d3828d201e3c1c2ae8619266e011c128945511d9186673c8f6d007e40fc2b4828d201e215c2d38f07004e157469c8065003a01e481483790c3208f4128824913fa23b406686dd0db648cc555461980f240a400e828d201e215c2d38f070aba0a1c69c92ab05ea51542ed861d0c3240ec2808e0315572aac817428d8b4e1574182903f1dfa187c1464efd9eda39e411e82511b2e54cc75bc42f20392a7e03487a50eae4694883809506322a7a134c03f055609a2758ceb11db63ab41e88ed09d633ac41e983d522693ac687f83d721ed3abe86d851c851f0a3ca728f1a9c27384c2334e719f2a1ba2730c4a92985387672483d51f2d3826add825c9c0b06d40bf8cd088ef160c6734439aa7a4d4a1f5d2ef04b906669c792cb153d027e06680290ace45cc41381990f2650cc23b83eb013e10e26f9c1db2c2d379e57d8bcd1b93022c54b45078a0e30524aec1b712ba29526d7c6e7263e55da6c6d25d0475362675d85489a97154468ec62701963982689c1f1098e194c16a94069273026c2f6893899cf0b546a54ccd83de016c264871f05aa560c92f4ca3a42a1fac411917698e3035c08d8c7098eb4c7c95242218b2a0882628d33919bd23cea9688f2973f2f340f88a3496ef2dfc1678a3e96b72f3451a82cf16e52d16052825924dd17de14385f696134f5c4fa4ab1956244ba575c35b04ca33acac74ae78dfa53ca558c423084e43d2555caab21b6121209fc4ab027d2abe30f93e6954f19a427143c587a60f12547c05b13e90f161e28eb6950b481c2184a83a8b64342540cf8f1b2e428a537ce9f214a0f548694a57a50e03fe07f9486940f029412c8a06949f0184908942c941f1bec6e44a09941607c45b24a05891a10c24b0d14d241231a24aec95d034e3d224aecf250346430a4a7ca9714ca24ee2f6954c925b124c1424923978e0c8455145d587661752484ca5717c60cb454d49018dba1b6c2e990da827f013409f48f5956216fc55748e781162992468d4b50695230e8ed8c6923b624b207cc0f915f52066602948716791ef65908c1b0b7e30623ddc66126d51e268e28735984a521c5a44711a466557470e45d58bc628aa188c5d515020c4454242fba94a0bea359c37700821cd231bc6df24522dda2b9c573086118d62b482148c63002c73b457391ce39c436f44af895e15cc318866e8b2f37cc2c54571846608e468945478de21a1a28ec571077d13e6a8a8dae897300fc73d445f85561eea1d0cae70846165a03bc077074223d218ec595064d06260c4831c88bb41348048f8b219e2114865440fa036440487e8f9b108a4182206c077081910162ae85dc87ff1b7c66686e6874313e420741fb83f6007a1cccb1b0b062c7206fc07501be0bdc92341fb846623020cec0df03390296052810d03f6230a1b1cca306c643fc2aa90fc86c7153c2a89100864f15542e691a723210c7618e8af683130c6c1938a8e82670f5480b40a780563622052c13303b602940538915246104ce0c4813302ce0444a30428d928623b2099c18902ce04440fd8399051a114c0b392bb0a6e04ca146c18904aa059c08883a103f60e641b191ed1b1a093c34986e7051a4ca47ef94ed11a24fbc58543a18312059c088824f03f647b46c6836312ba0e8417f86b303f624ec1cc90b28743383c29d9342831306241d08111246204b491281fb0f4213541b1839907fd0c36186845f154e0c5c54143ff84b2093c153855d1c120a9c24a818d1a22518a1d0c189074207eca3087a087430624a3092310312137412c83a108ba4f3c8f8855d0bba527c9bf43a1849e0954918812d244a4b1c0c481fb09be137426a84c106c60e6412c844f08562e7c25c8cbd2466242454086e52431062612a8188861b2404586418da69a0a9a0c5d08d0da2413a0c4c18d022248c496381fb0312363426f84dd06c60e6412c818b0e5e0c3422e812f022213541538fe1074231d424a43a1887e10141d09362861b062c127818d022248c4097811d258e07ec0c484dd06c60e6405c8413089e454c21883a907fe1474ad893e51c66281458f81a1061a293a1ffc3ff0201147600f851c85c30ffc218418d83f606246c684df06c60e6412c818b0e5e0634081815d09121c4413293df1dfa35c460e8d3f1b0636046bb86251a3a0a2c4b0418d83f60d8c26084d509ba137c0c48d8d03164b1c918812d0972113c12c872f049e0e640a08547041a0044806818d0c6a2c9c14682e1129e314231ac95d06020bec31b9362831b47c43ff94c30a82063435c93628a8f14dc29d91f126c6586c4ae932914dd12e612c872f049e339c9c58b01033b586c3c48c1c831b0634565939715023ac20c6d3ef22922c3a0c5c3630dcd06261cc836309aa137426f81fb244a0444087810303161b9c0eb84b9257648b429c853b2bb6) (ReplayFast.packedGroup 6 0x3d0c03580371de2156c1068027060a0a9c27682671df210bca2044ed804e1d541a68f5484cf00fc10180d1085a3d0c1bc916d22ae1cc48f7942f018a0b7c154842f1259025678d8f590a9e009c2af8037041a3bc404a8f4f04c70f5c4c4921112c90256778803f0a9e009c1f089ff090e3d542148f471e8601ac04a8c1f0472098a10ac68302a2453a068c0211c7a009c0688ef90c3e3d6c302825107523d0c1bc806b293a3d647788f1b0a9e080c04a82391e5a215c1558269285e034c8ab8f4710ca56842438f4e81a3187c7ad82371c7a009c30f8f5b1eb2153c7788095042a3c6c7a180d108521d4c4ff896507c23d3a131c8571e59084e155808c81ab098c78d40d18ff6034479b84250a5d03460138ef10ad221bc2c580951e8610a44ff83e11e9e1a0c78d40959de215a42c9806b083e0344991879f0f361d6c3a191a5012a567c51185cc81a3107c035859306f20854778803f198e034440d88130ea602f403040d19eaa107c0358593042a3bc401f8569198e331436480d510de03447a789891e35035620f806b2b3e13b42c993eb28520de410187470eba00341098095024e028c284878d0e96099c06a4813807e15a4101881b10261d0c3a9875d001a457c3c7806100c60254133858b017605bc36340d180d60de4778803f0ad2080c66384871e8e4fac60f881b10261d4c006915f00c2018c068858b01761b1a10acef1007e15a410183c307ae27fc7a7842f0852121c7aa8f5b1e863d1c1bc859300d6009c62293eb183e188c40d808d0e8e1d740068215069a03141548f2d10ae0a02511c5091ea910862108f5493ef00b478b49efa276068c7ac49e983aa07340d849af836e2952025d60500963e524cbc30f119925867ef829d08b904e609c82ba928328045218a211a1227d248bca2313dd23d647a921b11f74e249c648f5a02a2e0246dc3d30aae1a72301d14320a6413436690508bab2dfc12c899e89ef00c407e91e92361123e001923f26f910364cb840d16d62b641848b5e881b1af4566831706462d6208dc1d303ae489a06cc0d90235038e247840d01c5123e2f0825908b24f3c2ae9343041213dc4868b2f091e493c30a8ce518ad123e2f0946309a2123c0e984bd07b64152071d3f904b2116424980a50baa07240ea95db01c626bc30a860328c613448ae80dc8c072cbc05294648bab096422c8493014a123c1ca93731bde0f8424a86a51856482c1279336881b11642d28453081a516472e8af50902463a27bc2590b4a23ea25cc4b91edd12c69a19484872b123c23e93f911b6096422c855d09263a8c2ee94410e4e169495b923321660e541ed8259092642cca4e9513018603040f2892f2bda13dc0ca85072a423f7a0cad5210329123e23e93f90bc209642688453128211642ae94592882123c1ca8b4f0976245c25e807b2879123e268848f07c612c44b044f7a93a122c153447d84b2116406088f50aba51042ee85a500f613dca2f849709220e54a4e847d0baa248227bc25908b223d42ae85dd0b4a48cc229824f0c060304061849318e61b7405290b3072a0834a2f8341066e124404b820f19de4edc28384f691eb114c22c8259049e180c06080c3092631cc36e84d107c21574a2f85dd092a16949198485012e569c47a49618186320247ac0b906ae292c13288d31aae374463348db89b647dc44348d3814a316a433c4d107c510b62d2842c90730d4c1a78adc8cb3152c48982268c5f48e4039461d8b0600f22c4c01d0022088c6a044f3a3220a5c259c4f30fed127e497862d0581126e21294d488df068452a425b8936096a0d2c1a5000510b62ad842d0bb904161e98964812320e40e39437093d023681f8e79200e0234a4e901d1eda5264211903a811b02348208091201e08e481d86e70da6069ca898a58812302440108857207600b40488605011a4104803903f1cf23db42a7803f029215a408283c30b1104168038149034600b414389ff085240a482c8e0307ae40bc243903681230234820800b200e40fc73c8f6d004e00fca4c901d012208f4a1a879f0ea21d0c08288570292349c031902307ae03dc81b9029090e164c03583f32076139c8174105811a4104048824d0416403c153823920761b9c36981a7020a0a36a3e8a548123024481f8e79011a4104013854f04ba0a348078239001634e481d86d3034e066452a8fc303f22582146c09104ba40fc8038e79011a41040058f6d29324074143885706d60cec197833d06da40ec0058d390346295447a823708523f0c81482f518d208a4a608e030e26076c98184b3205d024681f90071cf20234820800b1eda0a1c05c824f0122403c42b805d0e9e1d343b9875711a640ea048c0270a9e002c11c828d01221b4c81d428d8ad2080c01f80270a9e002c7e183a920520de42c9806b287246243aa915722ea1e4c3989435285e0fcc23786a30cb218bc3d99486820b401c4fd8aff05920b5457494c716450236143828d1f860234119900f10ae041480e903b1cf2401c0a481a30846000c3b987f70a5e40fa082ce79200e052401b8f6d020a1d3c3b9903b0c33068c0014105807e0524016861c811b1574803861f0412023473c903f1eda009c01f8867203a041442b81490c32097411e94350f3e1d4430ec0630786569230cc33b0c3904162ae861f011a0824146900f054e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x113c4a94357847208cc7fa42658a8e1b52109c2d31d65083e0f791f3264107761aa885e83af19ec04a41cf842600dc2af820d03ba083c0e7835903ae0d5c6a886912a2634fc546838e83bb0d640e781d706ae0774348820f84ca084c01b87090e02569436f41dd84ca084c0e781dd127e0d6c9e4835719d628cc1ac95130a42083c9fc8a8c841f099410989ff006e292c1018d7d18d615a41eb820f2b4a10a4243848d1aee31146b68d710836360a472c06b0b264bca387cd1f194d1b861eb8d3a8c33189c2cf8cee8b2f2a8ca0f89e0897b052430c42658b2e1c3c10983db03ba0f8425e820f29f2575c10983e129f223942cb870f07b6077425e820f04ca4a0404493b684cb084c52589610dc2157c01b820d053e51741f094f911ca165c38783db03ba12f41078259276e53d413285c11c32356c65f81e31c49258610986e103ae10bc30f8aaf08fa177a370c21307c2075c370842f0c3e177c1ca8aae8dc3084c387870128d20f841e188e50426157c01b820d0e121c043708961054e3254248496184261c241ac81d706ae0a8c245811709fe2a344b048e58b2e1c3c10983db03ba0f8425e9113041d165e10983e12c2109960058d328427084c1328c8286bb154c974426584260d741ad83570042319c9f380a51912314c62e8a4b053e323c0f18c5e84270d741328a4b06b60d5c015803f00424f9c05c80a515d6154c1ea859700c237ac33887490ea6455c3fd942f0426280c472958e84270a7c1094aeba7ce029405c8a4b1aae2bac6448cbb00ba1d4c3fd91911c3d32261ad8357054a31769e48a028427292c1528c5d0426358262eccc90cf6327a575c4231c1515c650180a5255d0d761ae8265273600849f380b9014a15c45758c6b04663172575c26506ba4e6c01093e701720294525803f0ae236e46be82331a19165e01f802b0aa615a41ea85968ae30d6c1ab857115d639e46ab4aeb9ba2292a2b8c35b06ae2baa1aec35b06ae3a8c01093e7017202941ae857115d739e46334571814a02e4525856904ca154c1ab802b007e0f546f580610ea621bc2c5867115d50d76132855314960d7411c88c318d50d761ac835d1b0232242b893bd1bad3a8e70c8d7d06b60d5c0108d5727ce029411c8e79a79233aa644ca4b191252646ad4e7183aa060c04b4e3d8e42542270bc2a123ad37ce145937c9bdf118c1c88464988b311479581a71ea5366e0d18ed49a7700fc6cd86791a75366e1eb89349ab300fc1eb86792b3a34ee9088d2a9a730dec0668daa9a6f032c0464cc7883e331a677c37900e24bca5a7c031169d331e11c859300d647749658d9a998b14bc3fd87530fe2455c1ea8569007e50d4a178caf26de484c0304c8187aa32c2622c1a10346433245fc0cb117d01f60d090ce801b01f4028800c972f432c89d86cf22712e4e0d181a121952d86313925296bf50342934ad98862112ca52432795b214b41934b59809e24825a7ce1704c12cbe2ae8af58b4a187c21585dc949f0f3c0208a4e95bb1b447a94ad98aaa192c92488aa959b10a463c451f86ee147a461c03f00560f548a885c11bd506be0d788c2856f0adc3d94aaba9821a5a41ac3a918d24f0ca6088350e25296610c8ff0944b4d5433084c48dd7156c21684871ab1151e37585469447159c1e5858a93af0a7ca4e4927883e249a4a1c0cb0c4e5222496c2a523f1249e213911a914b5664a4e411b83aa046a44cc55329fd0416015810490af02d473844bb802612ea23fc54108fd061637c8184906b1c2c6f94813815e55e23c6c3791725089e2fd8226815309640544785946e125a3a6c1dd0f091d1e2d1959485630b8c15846c9854a4c1a34bc3572c1d11fe29d847e830b1c140c2462f9132275a187c30f24ed13d627a883526bd12b6a9e8cca8153157447684ad0152093c4a192ab2bfa483c052842f28ca125a256c5a71e0e12b412792ab282e51546f044ad849e1a5a054c24f015104f61a194a08153378405492ab0d5e221c2d3822d002204f2054c0a908b257f2253c9272356068478a413d866e4b7a054c0c30b4e456405284e301524aac1168075002249049cd81e5094e125464982a328a902a60fb8de10152483495540a9895a02a40528de1273607dc2d386c90db63c1c0f2813d08fa138c1248968895b378405480a5273607dc2d386c91e0e0ce40f280470c5e12b4124921e8d9307dc2d3934e8a13176448690da89db03249fd870c88432bec58f8c5115e103460fa8b96812b10847a784ed012a3cdc0688f5b0aae38f47788f5904c63c6a276c0951e6e00ac71e4421812a3cdc0688f5b08423bc404a8f3701a23d6c2608e3d1eb200fc01585570a5e0f542b487f1196237ac34e856522ae18240f79449285d099e1e492fd27fe229206ac5952ac103467ac80d1012a3cdc71e852f01aa3bc2068c55d012a3cdc0688413083217742d28f42812b38f47ac80951eb63c6c2ad802701a200dc216820d1e860a1c778806b04ce0f747a783d70d0605444b287490e9e1d348ab87d10eae50bca1a82dd055608f41af885704ba3cb405c823306423be4047841328810f7601b84ec84cf02547ad80371eb23c6c1338f3d0a120f74ad245099eb23d3c0b386930d0605444fc4267806e3bc42ad820d004e0f3c1338f2d10ae0aaca17879f0ea225947a784ed87c25692133c0d1085a) (ReplayFast.packedGroup 6 0xe8c2a8867922e6219451143c784c20f0c266851b0a320f1c2d68d9f1b76321402083a51006200441688152852374c21484711bd2156c2138e0c8b5b0f6c6cf43c78b960f6c2668261078e19e41e185190b5a132c41e882708e236442ad84271b31172e2668261078e19e41e1851b0a32172c6c384cb107a45d4413942908e236b46d884290ab6109c6db45cb878e19e41e1851918490f1e2aa85191b2a0f6c6da8c7b1e9a3532130c5cb04c20f0c266802f07ea1eec1e38dbe8f7700bc2128c9f0fe21fdc8b98851074614346db45cb84c200bc1e183f51b76386c6428c9f237a2aaa2d6c51b0a2e112c65f8c208ab714642ad8453181e11e4605455b8a36145c28c8c03180109861e184cd005e0fd41ef82610ab61fdc70d8851084a1434706455b899a00bc1fa826115221fdc7008851084a14346fb43f5994a156c1fa85ad0b95190e23c8b248b97169420245ad8a3609642e58451180a02244e143f58c3e13341fa87bb0ab232941e188e90ab634342ef455b8a36145c21584590896308459289c3162a02142d68ab287eb32941f0855b194a0f0c26683db07ea2bd465d43f587b610bc2ad83c30a36145c28c8cef1b6a36ec0358679099620f441f9175112256dc1fa8cfd0a5a510c35e864299df146c28c8cef07460e940208c8499df10bc401880110822054adb8cef288e34cc6874cef9a66341a65dc5191ba636b46e58679184b3d8c1d147bb997636542668d9f0cf2329428d87bb0d26309458e89cd0896022460a47bb994a146c12c845908a6177c59287bb184932ee65284cd0a320f7c6cf8d8718de1544653cf4d1a8932966538cef1922133465d8ca499ff146433c83d1099651e41c34ca58a2e32946cc841d2b56205c428850f034e517c6b446178c2e527a653ccef19222cbc2668d8b1956373c65386d128be35ba677cc91165e133428b8cff1b16373cae2842319dd2a4628c8a9099ff13345978c9119fe15443998d3f102e56ac20e8d989a7f33fc2a8873310a2347c6cc4d338aba187ca204d1f8a2e1074ad64cff99fe374a677ccef0fed343635e8ca71b9d33fe65d8d9e99df068cadf4cbb8ab21cca653c5172b8a108caa84733883233fcad543c7878e1cca648c42f13fd2a461e88f6104c116b623c8a90899b16b46ee84cd165e389a2d6ccbb0b5a32444ff8da89923324420c8ca6997732442668e27082610bc2158da91bba329ead591750fe214bc71045cb8a36114458a45ad899a389c2ae861f15ea16b4229844b0bbe303c95185cb099a389c2ae8af51bba107470a4c0f8a2e303c58c8089139116b62668e270aba2bd430f851b0a2e308458a85ad180a177c04592a3156516b628d8b150a2e30842ae84590e22270c0c185ac899b133465d8ddd01ee10f465383df2b6a32fe8e78b24994f133465d8ddd087a329c28d8bee9977329c65d8da90aae23a265dc4cd0a2e157c01b83db0736104cad78e15102e214428781a3034e0254a2e8d84994f38842da851b19220f5c1ea8e071b522b3463c84871bba37c4502942922b60252266cdc3099a38841e78c90994700bc64f44cd9922146c28c8041074a45cc3f88801102a200c42080272852377464f8da9159a381c26681511ac5327e2ab94249557146c28c804107920e9215bc2b70c5128ce1158aab146614fc2a28131278d2eb653f8dfa96eb37ec2ef4ad7996e2eb40db4a4994922b5c5ba85c51709325663989fe99273af47648ec71c6a331c74a41b383020cc40d94c8f8a9252e464b43c59d4a323c1e883c4991f323c1e683cb1d51323e75090dc991300ec1dd4c83abc21bb263ec1f5238131d62f5927a917f425c78c90051d16424c45f908898e333ac3e289a698d7068c68e4c699eee3b847ba8e031ef5319e6cd8e3a930f17fc12541ed94aa07b40f5898698c703cc1c741cf839e39c2284c1cf0a1120d60e78834946f073c51b4073839e01ca62fc1cf18e131760e78eae98a7073c7304c2f839e31d2480c1cf120106be0e781ae8a3b073c28e40df839e037a0cec1cf03392c9e0e78b26981b073ca104be5839e504a06dc1cf01b51e160e787848d77073c35d418f839e063a0c2c1cf03092ea60e795fa8e8f073c3a34b0b839e4da22d4c1cf0b512bde0e7921e95d7073c86d4aaf839e489a552c1cf22a52a360e78c0c8d93073c364415d839e057204bc1cf012d00ee0e7803a94db073c6494a4b839e31f2519c1cf18d126f60e78c629337073c5d4496b839e25aa4b0c1cf22d118ce0e7863292ab073c4aa40e1839e038245bc1cf116d035e0e780d68e27073c38941e5839e07924a9c2a506e124fe5858aa5010a26f205bc289011900760e79539003a02da42fc99b010a29b2421c1ef25351c260f985eb013a328c2a4453583a230bc00f4521815e33421b2c36518250f9e0f783e6864f0a6421286cf064d0e3e717838f1e563ca42a785211e3a14d44ff83c31e120f841ed8f25221e3c7c3418a2310da210c26747018d9a2f9229ac5211e3a10a47908f271c5e3ca401385211e3a0e3c7958f090a9e14d477145218a4238ba348d4290a8f45d43f888aa8a433ca41c78f2b084a148229ac2030ad2098c7928487012a106c791438f9c5e3ca41c78f1d0aba2bd429a85219e125264771438f804e3ca401b8f09085e569463c83db1e4a443c78f93a301290d6e1678af686b3)) (q (ReplayFast.packedGroup 6 0x114c22c85df0aba09841ca80a504aa2c3c2ee85a5015210740db9145233e216c6d293b70766334220ec0a5161e16d45568b9f18262f341909291167655321cad45f092d09861f181958aba10b4a8d83db085e4564afe85df0b46527401b86932992252c429826101720e540e481d303aa28ac9278da70d0e178407182c1054e122c0ca85071fbe316c8e4841d14a51a1e349945f0dba0a7c248890b012e12643438c5b119f13ac8338e87211a00b446746878a0e316c27591c903461a1a130d49d22b2168c21785df12960f6c2168260856b0ad4aa648b992122bf2316c62d057922ce1c786cf15b9221e01488738556052406580fb0eda1df68ab91d127fa4c8a175c171038e1f7417546b986a60d3c1a88b86880f0754203434d8692492c35c930311650696746909109d600a40d289ff192210a483c81a300d60de41a6949d1f020a1c14f8203007e34dc6d5434d89d642440d190970b2600a482986e70c0606dc11c834d0eaa45d49f59083090e059c845873d8296279a343c41d1559166e066873c834b13ac1f0908b02960f6c836804121220f0c01489350e9e1dcca4e828701f6069406590530adb0a7c04644eb9c5a15b478c84eb1e1600bc78b8991193e1fcc8af87fb0ea61fc48ab85571e2a108c46b8ee1017a15a4640803f285e50d42c58063024602542ce867923ca1df40aa456d9e2e157457a8f0f1c5a16d42758f0b1e2a32744c88ee107e701acac987fb0eba067c3f8917522ae154c01784230ad200fc6409271285e32b42b2869d0e3a02ec09186550bda190c66c859b07e513ae78a855f006e13ac648861f085e2bd471683e11e2e3c3c2ef820d1e261a4c4298ee1083a2ab404a86790d0e3562275c0370abe3c5464e8f19084e3c5c2a78e2d10e608dc11c820d1e123c6c14f8ee10d9a3bec1018569007e189c4438f0f06f201ac2c9878f0f2a1e4c2b687430f3221c4a14959f195a171ca4384eb0bda18243dcc7b908e1221e78c8f1b110e3c5a439cf191e2e02544398f0f110f2b344438f1290e73c6478b8e2d012a3c542c989d911720f6c1f088731e1a3c4c8af919293b33c642c98f15012a22e4438917527d63c442438f1302ce26d6349935493230f5471648e9a2d650ca46bd2711dc1224622b8c94836707e40d948878cf2154407b84291e1a0f2c71680411e2a1b345118b4d10d245cc8d2889527da10cc2e78ef490ef245c5d8830986460c2416a8bc485870b0c4f645d190b621dc2e883c690ef216c6398877039f221c1a081f710b61c8cabe917121be55dca4e945f092a073cab948878756216a43bc46710ee17642e9958510b521de1e3885a90c35274010485ba5de216c1a0864690b7216c2f0901e90bb07dc70281b690b74bbc50188538682544a37ac3410c3e1b9a343c085162118362df8cec84cb1c64306889d04ca1a1c45786f51b79183638c8883115a1832427c6f906da0bfa426c1fd25c119162aa86cd0b0e21ac4348863234a171c2968c470c8920fe57d88f3159120f60f9941c905b1fb4238482b95a20d6e1ad89f287a320ac1e983d11db120ae87e83d71d55205e28687e2900742242139084900325f4af289ce8f7715648d8478bac0a0d623c1c70b24e91dae2548ba88e8b27944ee82d113b11cce96782c084c3447c23141dd84c207721f3c26107cd1bde1308cc48123098404842b184c20ac2363c261237d190e13092d48b97098436345ad84c249622adc2610ed5146e13088d68a3309845b8451784c22172287c2610f15071e13081c68a1b09843a244cd84c21e0a265c2610ded11c6130886087eb098442d43ef8d5e31021e3c72313690eae8b88886874b02944fa43a3961a264402d89fa8533022452a4261899a0e942aa8261005e10948ef91b10fee21441d18de504c213341d2802f0aaa10948d887f710a20e8c3f891730e66373c14c8df719fe383214cc50f1b6e2aac63f4261874a13341e383ab07de09842148dcf0d9a0e8c428885310ee225c9f68d0107ea121c6e58dd30cf24e742938d23050e0a646a78d6e87eb0f1c1d5826108520fbc2458caa84c30eac13089fe87df0f1c1d284cd07de3714238882b109e0e8c6e743ef8756098421489fe875713341d283ab1b2211c4415884f074636621d5c3c71b160e942668d99084e1434426885122e621dc9f68cf90756190c1fb83ee875701e42d892551b0e0eac66d43c7899a0e9420f851b2852205c428850d078e36621f7c5170a32571c60543c7883e146ca14881710a214344168471078e121c6f243c7883e146ca14881710a21434416847110c615546fb8de5091632d46638d79293a0a7c6968d530cfa37ca1d5c51b0a320eaa1d2c3f5074a38041e38da30a36145c2468cc11c222b346ec806b083a56a468f43a587ea322c1fa83ef1b7e133428d8519079a01041d288031082132c33c8e1a87df0fd41e38da301ee376403583f5078e368c266851b0a2e16b41f78817105a21442388ded0916156c66045ad87ea1074708455b9a3e38421e3c3f5099a00bc1e38e011522386a287c4a3087a2c921e3c4cd07ea0f1c6f68471105a1fdcae28e10878f0fd470883f5099a145cae284230fee214428781a3091233021d1c4270a1909861fa84cd0a3209841d183e107be361c1b18d9f194e31ba1d1c26107860fd426683c71c02368c1ed8dbf1c36) (q (ReplayFast.packedGroup 6 0x1a6c14890951f02357c8488e8d07e641e234dcd191cce3fec80090031ece0fce1ea83f28caf466c831453d8436187c27a855d28ba2cbc10283b30a7900262ae86bd28ba452c004853d892a18e432b91d724650026275802d00110ece35e84eb005a452c143829f00131a6c004905f20c6352c7fc420584361574a2e84eb005a187c27a8b2f22960ecc143829f0d36002473e90571f8e3dc47fc837900d6081401f853c801313ac0168d2909ee002406480cb1bc6399c7b39003033e1bda34dc4eb005a1d643ae87730ff603f40658de3011a57147fc43b38436157430f951f297a13d4a2e8b2f0d3633541b68b0b092a125c25283b28d37157430f951f165e4b5c27a945d092a195e14f9463262606e2328c723146d18d630f84f5885e324463c81948437086c5c4439b8e9218d210dd3ef04365054a4e855f006e1864143829f054a49441cd8c7909d60f0c45f80ab046e394c69d8fd08437086c27a8e8b21261944af886c305521444928465189ea3f4c0348205070a4a348498e8b005e0dd466487f10ff61fcc8ab875322be49446cb803f285e34ac11f87312b3a14be05e855a89eb086c21282371ca63f4429787f122ae194427584250a5e1fcc8af87f122ae0f542ac802f06ea494410188c3007e50bc69580bd00fe02ec27a46518d860aa4a1792508437156401783750436109411b8e531f76081c3138fd10a5e1fc49288569190216e43c9421ba00a189c7e982051d161564017838506ea424c94692511b2e00fc2b4821b0f221e4c3a986358fe25674044838a8c334fbca4e8429053e0a949288b8909d6080c0168619046e3f447298fbb1f92032c31383790a3d18661018e8b21263f4c80290770aa2032c30c462381d6068c4d745cf884e2ab22e4c4290aed1636a89949c8acb55541838583053914ce5b18b8c8a6347448ab82ab18aa001c31a42ff8066059a01ac2ff03fa0dc43968034845711942988466806b07f40b4812f049a059c3fe91c323da1bf40528035197a0efc29f80330d86249442784670456499201ace2302ce02941e2803508ca119c492853187f6112217fd4b70ad61ff41268805259a1e8c17f81fd06e21bf437c872d014a074c0ed830107521b6217fd1c303fa0dc437c86fb24ea1e8c0e9812d05fe52b4546452d902e337a28fc0270a9e2392002c1510cfa0aac16d87cf0fa647443a8800512c914465dc88a888db143c3da824288770a7c6a744359fc63f9220fc1b724562ab214cc08705310e9e556930f14a90dde0248a968527410c1198fc682df1c9c199883482530a54149809481573a1484380ab1ef1049e30f8194815702ac09390890c3e04a482d8195192104a609480ab024e35241f99084825302ac093908907860f54648905a815741c428880ab15ea4222055c129017602f40554129804e41c420f803f025201840b78748824f164c09340ab804e153c01f8d4920e2107c055816f0e921fc44328063193e416c07b90650b1a173c9ee8fcd0c0e0ddc013854f0ad200fc10180690b2a4bcc42c83a70f4a2fb40ba910682df41c42b4917322ae50d411e816f20b603dc832837728661b2c93c416f86ea1b2c21a40aba0e2009c2da8d490a5a05bc82d948b0a5e32c43f8860722ae02aca1a8237047a10d61d48fcc82df41c42a7803f01ee41940b786071a5e45bc43285f3272105be83880f720ca14b42da8d49086a10ec401816e886b14c42968027007e45cc8ab9433270e18d4a1a9279025608dcab08bec883f0f3c1ea906501ee416a094c02720e200fc030849b0e92416c8b9915701ee50d4832943324f24ddc0348821106e10d2093c1270252107c01f82030876416c01583d50a5e535464087f10c12455ca1a92bd08d913d62ad873088db45d4035942908da325a21dd49d0472412c14f9199211504a6093841f06f2153c2b4803f040614443c787f90a5e416ca4e802700d608e43a0904b28ba0a7c27580cb1ffd049e20f83790a9e15a401f82031a9213d442c878f0f2a1d5c40a91a50f32172431a8607004e01ac0949429199e1d04a1c959f013a10ec0f58173024e133441244f5883e153c28f86070b9221e43fc852f09e9147e6a480ab09eb416c84586250c4e527483d8fff09160a7c4ae40ab8ad20f542b28437015505be2a784f48253153c10183cf1a92009c035841f025223a405185f302de11b427ac86510e250b421b85cc88db188c020837722e645d43988533270e567c062907b093233da21bc6510d3618f438b83f5113505be20f806b004e153c101856700820f3c1bb851f10b24bcc3ca92f10e961d243aa88150f321c5c9f4959d199e567c31a81ef02de1a7c28d4435808245cc8ab8533270e2a4c31a412980d6107c4748435086e009c101856700820ddc2a7916f286a4f344fe86090f3e1e6c8ab879902521d443ad8743234a21943ca93e92b3a333cacf85cd285a195c23681ef02de1a7c66c84f48b9f10a42e783a9086621520d5c1ab035a0792343d4b5036d18ae38f871b187d17765228bfd00b62742283c14d1da1044e08981b085e31c4c178899a885b0a445b0441d819a0dec035862b1895102603c86b528750ece96f92d72bb90e561508e0e84c31a4c127819508b2177c2ae85dd0b4a09549e780a504c2452c62d83952bce003c09c92df053e038a1cac0a504aa10248a54261832a) (ReplayFast.packedGroup 6 0x84302802700060174146829f0dee3ee4046854f01960a6c1f083db1f5a08547d0429b8292009c4ff842901f63ecc7d1876f1c06457c7d395a1090e3eb2146c20b05360ab41468151012a12347d6428d841602547dc8f9104723ecc36981a7051a27ea156c0eb054d0a6e9a180951f723e44063c58d05ad0176001802700aa079c430802104ae096433d855100ba03ac0a48807229e031c14f86210536325444886932afa45c4226848712d63e7a14dc29b0b1a22e214dcf87090e16340b38b54818f0a1c40381490aa219ec063829b0d9a068c2478f6a85373da47d293ab090e3ea2063c149004e250c2938f69112e1dd425e405d8aa2015433d8003004e218414380210c0a0174152829f1dde3b7c31380c713fe104c6f986811dd6224c2948700818f0f841ed8ee9042a3b9a02ec1e710c2008412b805d00fa031c7c781171171031e12c80c71646275404281858b1a2b12063c6cf0d9a3e2a03ec48d0d2501760f38eef071e08e43678b1e8007009c02a8861050e082c10480210c0a15a403e867b0aa2161c131886510d614c4431800300ba031c9a188b30a4d031e15380c7091a40d2063c5510b0e21a48d2800b235a1914804405d854a0a7c782800b0c8a3c02001c5690aa219ec2c3886522ae50bc156835310d6218c43787d510da1d443ba814900ba0b7405e80bb0a4e1c34296800280fb0154430828700fa0a7c37b808d0556031a03ec02110c2082c02a802706fa00fc10181e7050e095c03e858d030a121c89e912b012a435462286231a7201fc14d418584b21a4c0b38f410c5e2d5434190c680fb0084430820b00aa009c1be8861054e02543028861050e153c06382a90ad201f43b8876f234a457c39b85871a5e349c1e1867110c2008412b82590c0a27fc2c68413235e31c4a5b84d5030a0b5e11c846e830b19c47ee90b10c3618840c28633175101f60a484bd00fa000a063c149004e50bc3cf879d0eea1d443e8805d222e0b6c16b80bd017619fc07d870d0006031c28681a10fc650421bec28726860234155942f0f3a1efc685837d0a9e098c245848d22490a6e0a481a118120172137c0cb05561df202ac1e710c2008412b8287041608243028055004e0a6c7bd8f7d1efe3e04366855107fe13ac0d1826f1a3a3ddc28f8f6687ff045ca2e8a751edd0a6e105829b034a045ca2e8a7520a50a6e302820904160a1c02a80270536423484986cd0aaa0ffc2758b2d04de347483f90030a3f121c14f94b7015606dc39e43ff822e517453a904e85370824105828700aa0a6c246811728ba1a4c05586030cf23564562808516450a6e2a88027050e13ac37080ab090e0a6c840907d20561b345668d1d20de3ff4663829f20910a6e27586e101560a6c8478acd1c0641da14dc62509d603341bd86e10156154410180270a3e09bc566907284df1b34acb40559d163a1c7448e8d1c82155421386cd0ad2191433c80ab091a121c27580551d05079e43082510042095c33a87250d7a0a1c1058259078e1b7c1c886f507fe1b9c91490e50c6e1a6435782f5089a0a7c2b0953d0b3e1304243826f1bfe489464481e705362be48ff871f010a266238fcaa319e624f233ac725041627fc1ed863685f737d417d4531851614c2130c25904c104be09781608b531c0c33a428f82520a3a03bc5a900ed18ae390862a832b0f840ca411b8392046a06fc1d501bd1bde1528094813f0dec04f44ed83961d32033c06709d91b663388c5a84d3080c13445098ba614220ccc237033108d611a8a9e8d970d7caea46b58b421d1a33ac6fb18a5192e2ec8900831306440c440df8392037a2f8c2b903c91726569899c88eb11d41d342998532263c045897e88eb0a64045898288a31ef458843e7ab1255321e5c6ad1295083e02d9563038a083a1c9cd471d89086e9d788a0807b17b40f8830b007a1fac1e5881c814331e4a4e8257161e2f3405083050642544c55640a193fe02841c98c95024e094412b8b0f08a20f9c9db8ccb142e086c10b8bcd173e0964563836087cf2f4c0554393872627fa093cc79024e27fa14dc5c90c3206942758c6914aa2c1c5648b1d15ca40ac1018b2d13160dec06686250b0219d4325888f104e1e4c14d84750be205cc2f3426f8d72172412c84e30932316c30c84eb14aa2c1c5648b1d131a27d4572826f131605c41f3459f82ce167c9aa869b98b600222cfcc71015514f65268a4705a228421f9cb67149a28341688a44876748b43338c2a85272b0416a89e2840b0fe4233419f93ca0b3c54d419b8e4629fc389418b80362bea064c627169d002610d861f09ea0024149821b0012067c01393150c3e13d4597914b0aba16d406484eb25764d0c143869b0336081c313855906ea46c43f887f710c6192c35e85db0b221e4c2b4818a819300240cf80c90335067e72982331cf5032600493150436187c27a8b2f229646443fb885101923f147e786d10a25032601f8009262a03ac253821b0c3e13d4597914b23221fec3bb873f0eba1fc40178375046601a46fc904d0192067c37b904e83373d741198f6e8013086c30f84f5165e452c2ae945d09d600b400481a3032602040cd905d1f9e3a1c83990910b3e46443f8820504be2cb437b8f7a840b15641ba84eb200208447bd400984361574a2e84eb0c3e13d459785b5040a0ecc004853d0cae)))) (q (q (ReplayFast.packedGroup 6 0x2d0a2f3c1491ea5166e633868b03463cea047c499085210bc20980b91d1641dc01385e701561234035908f09d6068c047875522ea209c243859b2101179e24c842f1d16425c05c90931ab23dfa24cc0b913fe03841f083db0d1a126400285e721263a2c83590970aa2096c5279081005218ea2f3c9ff07c2038424c80050d261a340528255049e179c8ae8c5a8bcf029412c94f529b246048898ca112760c1418d8323120e1b3c2e892cf18b64ee457944998932173e12c816a893327fc1ed85e701c21b9c12a915d0932325405c855f114a517446984eb119e068c2e745e7992a1a3405282590bcd1b3e9ab8a428bcf179c9db468d93fe0f6c1f080e101721a3436791331d9e44dc88480270aa2293a367c68d13fe0f843498c150d1a27fc1f083db0172109c8988ecb225a44142aa8027149d1a66a2e86e68d1b27fc1f080e1000a09540558693014a1a6433d868d22611a664ff83e101c2001412a80ab0d260294896868d884e2f4a345d139079e4432340cbcf167e301c60c81f1265919fe49392e6837b096458d8255014a11640c581bd0c6119d675a800885e70bcc9034365814a096451a8b9f02aa1dec3f383651799062e12c8b1b031627d2336c43d140919ae08685d085b70aac33e828b1a2a346c16d466189121a4a322c259163518f6313853127e918ee24584ea8c43188439745d596ca175449d8b288c6f2a5c0798b648c632c1c57d862faa4e3aec58e461b884a20ba1a9c0a514060d4c15e43b3876620a2309c37921c5181626086790d262c8a2d8c06f0dcd0fe61fc8448873f16c41cf419f94d61d14169819e8bcf179ca7a45ef83a607545f845e78b82444a2e4c1ab009a33422e3c6ad2605161e51c8a410bd6161a2d7c5eb237649aa2cfc5ed0b0f1c7430945618086394a273c09b0bcd11c63bd8837113a11d48b180410e360d3cabf93a11a26194c2a893dd0ace18f4432915f22e61e4c34588950bde11c20d3c1a72a3a139c9534521816614844f4452da50e2c52237c61524da0d0a0fdc1fb1c6611bc00f45298656318a28fc1e927290e0e1c181b08a2f3f641a3450f8bf22a2a283c1fd16a10d5e1ab8d9c891f123c7368e74891f0f241ea9020879b021453241b9837245fc989955e80bf0f3402f8c9a88fb0aac3be916688eb07c45c594048007187c00142bf8cba18ea149c0bf0eca143a130cafb19be2c7a0cac1710d421b1a09ac2931531038e8c6918681c3116405480a504b2177c229819504aa03840e781f700122c3c8a591b508fa06d2070c2590bbe09841ef84d118e602a424780e30dba11f40e481d303aa04d415f8dd5012e038445b8b58857f09642ef8261014a31cc2478c5b01c611f40e98493032a125470b82ba826b029423a946681c709642ef8261014a31cc2478c5b032a134424980a90bc2038c15f81d3026a2cbc9198acf090a00cc24a448f84b2065422985df015200245878a55229646d472e847d0912129a23ac0a50c8e002222bc301291a4872228c017008e012a226c1ab02c90ffe17f92de87672cbc8a541fb815207ea1d3cc39014a09645ed83a385aa28fa1a9c5e124520e8c052825506a609643858c5b0cd630341d38847077d0e9e2ae8af52ae90e8e12a8393814a191a1bec0a504aa280a1a9c66d04aa234a16ec0a504b24d42156c6610e561a3214dc4dd23d90a361d384750b9109b61b5825c84af0a3c58042518aba2c2a10aca451fee27e20f3cb2108a1069e66f92db24d1031e44e851680bb16bc4f58ed480ab0ecc160400b887a10c2002d1fb1aea02aa001c05503ce218414382510042095c001805d004e00147da800b054a0a7c7ab88732079002e868858d14e9001602e8027050e181410a80c7053e069c2aa800b1dda3c0c313800513fe104c2148f511e7e1b342c99154800b0f0c1f080051e95002e14f82870c0a09b4146800b08ae0282146c149004e115c2aa82870142532469e89430b8a27c2136c9ff04da1db43b8877523a2469444b828d0c4e32a445d82ab1f5d0a362098555085240e481386cd188509b60a4802701f612f40659038834f3edc04688730129031e0d380c721a5069e14386050aaa069c1c7826d15060ea449390b50b26432c36685c710f612f2136c38f0c46432a0d3c2390b1a0b5c52a81a71ea1085602e820b28ba4d0c03e826d042a434c11c81a70b1a2952136d0cb172e08e457f8b2305aa27ec165922d15d108569a18259084e1b3405084570b1a12347318c7107464f44b03405d84163b647258edb00ba51749a18e9b1cea3b4c3678239034e0aac57488c914a901761438e39005a017414f8e750c4e0aac0658b9104da3b343e084870eea0e4c769405d9c723a6c0db82d680070084430805500060a1c105860500ba15a410a8edd0a9e0a34046829b0d063b4456684871dae3b0476480f10e0d0a6e15585690b0e219443791d10faa0b6c6858ec90916121c2838094851b3b7414f93431d3e031e0638094842b0824105828700ba15a412c86050cf615442c388650a620854448845701420a643188117053e06da10ac5510b0e21ac431828713fe104c29382151cee3b5414f86d11d3908562a8858710d2469432291ad1ce60a7c74c405d8c0a3934727854f0cf601744ff84130852392472386cd0b262d7c2e3405d88ae02842138e48800701540f38861050e) (ReplayFast.packedGroup 6 0x93c2568b3701464ddca9283e517ae50045c785ad02e618545ec4059849e0ad201ec25902d611640dd803d2bd22c1a01ec1bb04b205ac2278459035e29d41278075007a54f402c868b0b7e2afc5a58bdf0cca1fac00f8823068e5494a008c3080b329d452a8ac904c22c543f58823003e54941a39401162d00f60dd825902d6113c0d78a75049e0294a6e80b9092207dc52a8ac904c22bec4fa8ae5163e2c5441f87e70fd600f409185bb0b061dec411815900b2293c94341f7892206ec12c816b089e116412781af014a537403a868b0b7e2afc5a58a4317be2e9c06080c31c7a00f409180ab0a061fac67a816d154906ee12c816b089e093c0d78b1b168e30ec55d8c2317b6337c3f191c5046e521a0d7c1f700ea029412c81af039e09540dd85b501c202a42ef844f0932093c2568b1b168a2d1c5df8bf72a7a086446044ad814a096427e852d0c7506ee05281af039e09540dd84ad2a25179e0528459089e54f4a8744ad866a0c142568255014a06bc0e7807504b2173c227843107ca093c2f785e709fa2b2458a81f1118e0d9a2f7c5e709fa1a2c0f883670fd6208c9bb93a90b7e2d1a248c0a509223faa2f3c4fd0e361c8461d44ad895a095405281af039e07dc12c8499049e13f40f882d50a5a179c49d8b450e5230e22f3c1af095a096405281cf04aa07dc24c824f09fa0b2416a807516922cc408b8cb71e821254a388b330b57134ca31456184b22c6c49d8ac88a5b43cc19194f089fb179c5ed44ad814a06bc0e7825503770e940fb8499014a096451f8a431452288412781bb1401126619a920886ff427ca1541af835e07dc12a8009049e0da4055837f0d261a221bfc1af04aa093c1b480ab00ea0294070845906fe0ecc51a437f83220bd40a5811709d50da612c8009163601d40528ac913ea0da4070845308b22c3c8a483e515f62c54463830a86d300245648075160e03fc1ce8259163617b405284c113ea2bec18581f10c5e48543f5820d02d6208c227852c835f02a40c880750172093c1d49149035e4184849928d20ee00bc2a98bbd071506be03a80a9049e06bc7e585ce835f07dc1a08117035d0bd674585611cf9000682180b9209a0ecc000959280f7359c03d420d841a552c0528dd501860bd4a6e83730e461c4cabe85e1060a0cdc127820b17ca0f1c2da8bad15ea0da40048365130a372449d88e686d301d40528b0f1fd6452a1b2c25916362d1400442f58e460d04371820d8e0637ea07fc50300122c1a04bc88b0fda498c5e3408f81d6030412a8305035604741b2407580ea123407f808f00ea12642438429085e113c0528b1513ea09541278afb15920d3c0f880a3012e04740e98cb709fa295458c817310ea143458f87e30dce0c1493040978932113c0478b1508b2093c56480a3014a27d412a8afb03e2030c06081e502da025c1ce953d250e2b942d68824812f023c24c8459018603040f282550abe00dc1068075085e02942568a2b0bde025c6d382a714aa097c21040ff8c8a023e03a849908b2121c2af8037098210a4217844f014a096410685ab042e095406080c3049e023c45286e7245232341e39445066e537414f82f5155e1c4c27193bb232e047438a86b90d4e316c6d980ff18722d1c6198ba30caa308c2f980a319b249e207fc0ff06d21f8c75d878881ff2a5c5ee85831659023e12785ab04aa085c03a861909a6023c24c844f08b20964345837f0b7e30c45fd8b4b01fe54921bfc2590932113c047868b00ea130422c80a5147e2fdc5ed8c3b185a2d1c0f888f9024a028c1bf87e28c33093c2d58255042e01d424c8459011e113c052825909c64c4c30c81a50b361a2c30e8a3f17b630e461d8ba3168e07c41a788f90c56195435f85f3105918762df85eb14862f7c61e81f10c391a2e61185bf184d1866248808e8b57095424c842f0852157c01b849f001201d405285ab093210bc214855f006e127c004807508b2023c05284e3078e12422d5c4d318b512b691483c728a101d612a84ad00ea02ac24c8459014a26d2256c0750156023c24c842f089e11640528619042e093c2cd84ad0b7e1a2c2d58a391402290ca4383c7114a47142cb87e31c7916ae05584c90b551a2e51383c717bd12b625680aa8b570c2c3f191c50d261cd22cdc0a504b228c45e38b3917ee2fbc99a830a895b1a4c16e4491814a2d142df912280eb095403a80a50d26316a03ac69304aa527424c8459089e54f403a80c1123e025e01b894880eb126422c80a5008a029424c8459089e54f497f94e709321164227953d0182247c061824f095a023c214842f014a08e401b855f093e237c01180752152237c14f892d05ea574415e84910a0216ac37d809688730294022408f893210bc2278459014a023c2cd843904aa234ca9e92ff2862011221cc59b011e12642278459014a138c243843904aa316a2cdc6930b36126421783c68b37123412a859b049e126434381b7060a4484047844f014a18ec5a2866315ad18ee2f382b503e2250215ac93b0569179e57d8bdf166e34245d7459b8b36095405294dd04b2093c55d8a75129d166e12a8499085210bc622824f068e185424c842f18ce095404780a50b36555c2f38a288b3712642178c45060a116412c859b17ee4a4459c459b893210bc622830504aa023c22784590b3654f45a2929118ea)) (q (ReplayFast.packedGroup 6 0xb3c4fa40b9807a029412c8b7680b316fc02c4001817209540548075086200040d78afa818308f473d90431ede365c827400180ea02e4054843107ca06bc12a80a50002537401e954f06c21fac41180b9089e2c549bb824f159102e612a803d0002553c1a580a50172017451a8aad01e60e3c060803d01860294047c03314d9000601e82550d0e00040d3805d015203842e7808f20a1038601e82550002017405284c102ae0384528834526da11e417e415780ba000460b40e1814a017412a8001173e069c12c80e1179a304c0b583e681c3130412a815700ba00040d380b904b2304c28285bf16de0384349824f1681055e000805d161d00060618255007a0e0c0548075086206e422c8b0707ca03ac052845904aa06e422781a70186030401e807500021304262958b0d12179c864824f096e17241a283a923ee19ca000c25903722c6c22781a70322030412a803d00ea02944fa8b1f03161c640e2811d15f62c540ab85af1aca00020dcc075015210c40d7cddb0011069e0618255007a0c14904840c817302e401e8ad4817300f402e800916e602a403a8ddb086101760548075105200f4209825900ba292412a80a5141202e45b58b85142214f41648b570cc633941278b2b12760c1442e954e8173017401e841304b229240d3824f007a09540528a0901722d9419185d4834f00f456a805d812e029402e8159059e290a0acc25517bd017612a8259034e0b3c5ed81f7034e0b3c12c825517b6029401e86471966198c67281590652478c5ec8dc904aa02a401e807510ba0d149b6805d0d0e05442448ab0834f09540528a2902b20ca42e28255007a029412c8cb30c8e198c6728a3f034e32648f1954d111228f40df94dd104621741a2861507ca49ac3438a3919a210fc21e8812834f02942f6824f140105ce57f82cf13f5056604b8255074a0b3c57d40ff844630ba070c5e9063e4682067cead1d5241d471840a984aa038401e8075014a157496f92bb165e004c06788d10db6125c24a846f02b202a486f8650815302a4070803d00ea02941be84e3094603fa0acd31306e6138a067c03d0aba4aec05480e100ea02940679313092e125427181b9298d033e01e855d257601d4372803d25be003c2ae92bb049e095407085b500ea095c50380cf089e06dc0ac83bb03f5033e127825501c216d401e8075014a0964067864907560d4c1d9415980ea06dc24b8495094607ea04bc075076500f60b98255007a06bc03a80a5041a085c0548159012e13049aa8a2705ba165c5b4832124c61f8c3f487d7110a069c045881f089e098426485830b0d09868e786e7186a0cdc93b8bc0834f05640b9809705ba02949aa8255144e06bc2cb832124c61fa4442820d042e01141278b390b3617b422792ed103d025e0b98259034e2fdc0d382b506d2083410b8173035e09544918bc71546025c1278b390b3617b422792ed17cd069e15a836902b2083410b8173035e029412a94dd034e093c0528259087217b41308bdd145244742c1951911062274055936709c64c4c5c7426184b21b2c90a87e31d7617048e28735089e30520d3c2b502b208340548217035e029412a94dd04b2093c1d481a7089e098460942b582b2095415a824f074e08341d1920706d20564054821702e606bc12a80a529ba01d4a9084390bda11dc5ee84912a3219fc43f8bd3238a113ca438bd488ef17b405287212a9a23cc1b385c10b061f8c5e991c5089e1cd221ccb49166e11dc50043a782b205cc052825500890e8e01e8337041a02a4373436982b205cc0d780a504aa10e215ac259074d08360b981af014a0954a6e803d04b2083458d82b502b20da215ac4c126aa28949b5420d801205640d780a504aa00f41068c5b11ba5482106c20d001205642da824f02e606bc052825529ba096415a83a317b61246022858317b90e8e0528045074624ec9b843a3814a09641d142b5841a00240ac85b5035e029412a94dd04b2124415a83a3874630e2248c25504b22f6c106800902b216d412781af014a095401e860f10fe471462d8b3711ba2ebca948bd5089e379a15ad52d0c1d083601e820d056a05cc0d780a504aa537412c849116364d54675863089230ad405282550d350ad60b98255007a06bc03a80a506e60ad4227953d25fe124400493e5008912460528439a9ba09641b48b1a856b00f41b980c302e606bc052825529ba096415a8b1b0d120da6a738630856b00240b98577014a095403a820b04124c4c24f84e3087a0f1421c426180ea22d20d3cb4718462f6ca4391c70d9505ce127825500ea038422c8453035e029412c815902e6069c4698369042e0ea48a48b0f155a28d43408bcd1032471c33241a781c200f437392292a8505ce03a803d01c2082c34c849682b3083401ec25504b2056461d81af15760294a6e8b1b17b605cc61188f90fc6471401e8217290e0ad201ec1af014a537401e8a7502b2096458d8c3b15762f6c47c87eb0fc2069c61987e30fae09845df9361056b093c5a342618a2e515a0b9c259089e022c6094159835e29d401e80a529ba056422781731bcd07de2f681bb849e2cda0b9d54d12761bcc1278561167a2d2c532850b0c1905660d78a75007a0294a6e815908b201646f34159835e29d401e80a529ba016454b8bdf178e2f5451487190bd61844444888b1046) (q (ReplayFast.packedGroup 6 0x1b9c33c86cd0d26306a00fc01f007a0e3c3118e98807b007c73d80311d3e19ec01e8e9d11561fdc3fa8863234a3a6447f8598807b39ec0be82530fe1007e73d8031003e395411b8e9d0aba2cbc749803d1d2a07641c793431cd23a7c721867b08bd076601881d9019a1fc469a8e98807b007c72a82371d3a2cbc74984191cf605f43f8917519a61394129838f0c3e0e140188e9f0cf62f442798e690d7a518c0db8e99231600f42b242538aba00c49a18e9f1cd214c4721417d965e3a4c20c802f0062154c8d8401f9cf600bc01883851c8600842b482591d3a10940be8e97003e098c2a3825284c70f7c130c00108c9094e219843d04a5007e0188569005e0e1400f835d0cf63a7a12cc385004257f4209855d11da1af40188e7b005e096474f87bb0cf612ca12cc55d1cf60a1c95d838f052e3a7a12ac5bf049d079e33c81e684a750a4749424f80062fda106c37523a6328a0fdc61f163507de2a7838529da328c3f9915f03ee39ec74b89891c8507de1c294ed0282328c3fb8841084a153c34e803f1ede3e2434184ce83e3123c80c9011079e39aa0e7c2391db106fe19c86e6837b000423341bb83e250143f387ed08e1053630f8a8a81f73aa479990191f32052407d414591be248207dc0cb08f903562a7802704c5017e1eb8c4e8063413c06a90a101f6017c1c780312196500c3fd8777037612f474d40fb828a104c07d414580be0e3c0a290c5029a06f40b38a34837b0354850805f071e0514862814d21a210ac86590b5172606ec84f87fb29de10520ddc05f037a0e3a0a2d0d10c3e017c1c780d52142000407d84130856432c85a8b93028a11942198e9b029206ec84f81bd852e434a0ddc06b0ff6206c2928cfa828b03ec02f838f085642d486580d5214200c41e183df082a3a6c85687fb0292304207dd0cb01aa428402f838f172606dc2118aac81ab035407d83dd21a103ee06a8e9b00be0e3c24390d301f642f206ac05f071e3a6c0a481670c6a43440db90cb1726434c37386cd13cd02f603580cd25d64faa02fce9b00be12348628151219606f48688f8d0916434c37386931fbe42f436682db148e06ec805405f837a434402f8927216a3a6c7c6803f00024284010820d218a02f41ef846108661a4205ed0a100d60de474d803f0406009c856801f19461fc48b991750e621cecacf846b039d017e74d81bd21a23e3401f8001004e35ec1f281fb017602f402f90a100420dd42ab8425041a43140fb8ca30d3a1fc40a29173037e42b4133806d0be649e45f6823701a906fe1ef81be83ef017c00081f6841b054446d405f9f1a3a6c0138acd01ee4314856848b02a2017c85e41fb837a434400081fb214210a456686931fbe432c21389c083f73a6c0de90d11f1a00fc0008385093607de01083c3003e06fe21e8464837b187c27a90a10aba3a6c0138b2f1f1a4d0c85a803f2016434c20c806b037a06fc8658489183e42f20e7c489217906fe7ef949b1be506f62ac8555214218d486840fba09e00a40668625052e052407d8775112e22ec86541bb82820a8ca4e8e9b21964284a76842326de3e320dcd5f91ad506be77b82371ead069e94f95c0831707f4519415b8c062c7a053c5590792029c2744045808a175a03ac35508d901161818075041626e402240758606237c113807502b32484151813880eb0c0c11385fb11be08240608921023e35048fa8139008e097c9678045178e258c03a413784160a8cae8411f908e2482070c25322160f5481240c3853e5252060c209123102e600c8137077d02a61b68a4a814b26849938b1a812f19ac20585d080eb2fec5518c51176d017608f81210e8101660b881c6807b125c2d58494800301d402e80b9012e305401e8b7304b201640528255173e1b2c3f191c50fce1dec58780a9146a000437380c1155a03cc2c28c0b0012085ca47919715c2207c229824f1031030601e80750172025c5b9825900b2029412a8b9f00ba1b2c3f187d7161e000419c8bbb0012085c903830f2b7102e60008255015200f405285d101721c8c6e340b984aa00f41c94075889e116402c8255015200f403a80a504b2038458d8a3f16fe2fdc05c8c2303e20c6c1b087eb104605641ce953d250e2d1c0618365086203040ad82f31911056603a850281c30004227845904aa02a401e8075014a056402e80e129ba051c0ab815b886200240c5815b240d062e21894a50011055e5b484e30155051e9aa863081c30174052803d01520954000815908b201d40c8920f0862481c00482f526aa18c44fa81470379017605483c7000101660008255015200f403a80a504b22f6c02c805d08b2113c07086a50862055c0acc3c70c8d055e5ea8bc715f600246d794a5240e2f740ad84a117ad038612a80a5145200f402c863716ca29a4054838f1892191c275405d84aa379c02cc255000202a403a80a5039e01644148bcc80b3000412a8afb015201d4227920f08622f545d783e52aca06ea000c05d04aa02a401e8075014a096400080e100b205645ad8cb317b61164227953d0b7e37f45e34059800200f40ab82cf1706055c0f880e10002017412a803d014a0c8c5ad80b9089e01620abc0a50002095401e8cb3014a017451a844f08b20384000953d015201d40528a43017228c42df8dfc81c3029401e800101c2095457d40e195aa) (ReplayFast.packedGroup 6 0x4f470b85f08027187c00a90df289a00342ae946125be3784a4e85db001e004cb02825d08d60ab400081cd03620dc200ac61f07fe52f4aae944d001a10bc05380f901921574a30878b019e141400a81d503b6368418392e3030a09441d0884f25f10326a3080c8827b0db417840c9a89a187caae80cf019103e630f8de0819f10bc1ff849509464b7c00788488193029ca26842f03a2140c0708e33052e068c53840a7801a5134217861f07fe52f446584e30a4202942ae8504814b0ffc2519461092900460af836b035a0802006c0110019025ea3387a115950046038861f04c24b7c008855d07fe187c1ef80a504ba4cdc04b80a708ae07240e9921706e24b441d040a787fe187c9fb932508ed02961ff83df25be004c00894610c3e093405293f70506011c33382c1297a4b1465b813c814b5184a4e855d014a029c2d085ff28d61252053c0a7049a4b7c00994610aba092c60e81d513d209ec22b40a78df61bf4962824b0742075436e920a814b15741ff861f0b4e3784ac282ed08ed025e96f824d08b2157430f826d06da00740ce82ef17d60ae40f2400d869a0ffc26d861f001a124c2ae951f297a0ffc59792df0026518423b92d71d21003603894610aba0ffc96f8011004a2cbc0068257051e004c00785d32ba2561404b80a5014e23ec52082c71431029e26e83fe814b174c27584dd0dba02940048f072486011c6178beb244608040f240a594aa03cc4fa40978dba4b7c008861f0b6a4bd404b92ef07de0974023824b0012179407c81fa801b1af41ff83df0926187c03884130ba65744ac284770dba003404b83ef15aa011c004400d87861e3430f80a5001a029c27580951dda3ccc71c8f391e0632e40a740a7814e425480180c920bd029e0538f9921f2406415581a314cd029e067808d1cea029c81040cf97a2032c4f78388801b2e040eb857d001a19ec04680cb019e0e2c28a87f11f6609bc76b40cf819e43ac7ce806b04d10036006905d20c631ac7fc400d801a3a340648e66801b31643fd8499040e032c28a87ef09ee3dec0069270893331643fb88510a264002249c3e107fd10168f6810d0ec50ffea4e9461092d0fc6636851c8743187ca5e8c608573187c476955d03a60ae490e836d161509ee1a1834b04f61abc2ec85d3267a1b745f9854a869b187c13042738c3e073405a921704b906c6126836b06da4c943c2834d249606c2093c49b15a101c61d0807109b6187c1d0827300e251341f883ff279e124c2ae8af5024e09745f5833d25be004c141849903b6335a093c24d0c3e57f42ae812687ff187c5ba8af704e50fc630f85a108090e8630f81bc851b48842e84071a89a187c0de8d330aba1a4c139812725de0cf4038828c824f187c30b82db252e0972038c61f037a15749e786930926152c2c88af505b610cc6998127053201c400484a080e30f0c16983a10d0619ec87890f722323fb4017855300e220441f843a187420ffc51a4369986e297c89d867d22590a6614c8aad162202141b443ff89ba53241ff4559811611c200ac61f0a0a075400a446d879a4c2c04d884314410c7e1f38259082a4d1420c421387462ce45fa8bb7119a2c1a0b1c46d02c60b3c162831e829b187c30080b5029a06f2063c7170ca6131c063821283af075c27543f98a9617e41fc44cd86aa026c266454789ba02aa299c4dd22c914b60f9830e8a4b0ed4374403d940228f44cb8a208003000401e451f80021ada0a6c0010299029600080a482c700040b1450f800216c2285c0010a3d1416000850e89fb0004984426d800209b2279c001251d070600081c08533000414c44f1800214ca115c00104550dde0008376851b000414644e980021772267c001100112de0008dee8967000454541ed800207b2256c00118e112860008bca893f000449f401d8002007224dc00110bd12660008e1287d700041f5449180023822247c001290511f6000888c88f3000468b41e9800207a223bc00109e101be000806e84e700041394471800217d2237c00123fd11b6000896680930004024446b80021f22233c0012661119600093a488c700044b944618002269a22cc00129a5114e000889e889f00045aa425d80020972100c001040110e600089708847000446a441f8002267a20cc0011319105600089ac881b00044d5440b800226a21f3c00113290f7600089c4879300044e143bb800225d21d3c00113990e96000896c874700044dd43938002271a1c1c00113950df600089b286d300044e04365800226921aec00113250d4e0008976867300044b743218002275218fc00113450c3e000897c860700044e842fd8002274a179c00113610b76000898085b7000423142c98002273a15ac001136d096600089c884a7553c00f4205866245043bf405986a201620ecc4272a5d061698987cd09c505f61f292c8807b14fc1df82050891007e00f8e8f007a18d474e403d803e3a3c01880010b6a153c74c8427007a10a474985931cf605f42468e970d063a7c3738693030a1b344ea80850b9a21c4245917527d63a520c2c01f1d1e39ec018817d091a3a5c3418e990b6a3a7c37386930d9a06120bec01f1d1e39ec01e84291d263a642da8031071e06dc915949d050e380c74a8e9f0dce19ec24386930d9a2b1201ece99084e00c42da801f1d1e107c2468e971d3e))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc25983b504c100360128071001a004c0528727014e176402385f909061c142e986a917d64c4c041404780e200940068013014a1c9c05380470c3e192c13984b2814f0ed42218508814b0094038842b001a0d64374842f0149020e13e9474808f13441ff402580e2009400980470152187c27a80830c3e0094a5e80fa8107020c012861f2aba52f42ae8de1008e0304038842f07be212400c8485015e029c99995ca814f011c04183df01820094057861f297a55740388849003212142178de10aba176c1af8287031e07f427186710d6a033c18680d7024e05340698133014e40c2099ce1d1f5d034e0999038814f034c053414da24e0f5487641279d0e3a9c7618ed71ce6117c72440d781ce5204267800900b608cc72d8e651c7e395c22f8e50819f007c05983072902032602d84ce81672e6c22e40af865e0db41b586ba8107011c04180a98676544a041c083004a187c2ae85db0b4a5574a5e8de1008e08240a780a9053e4752054cc73029e19bc0544083869a009430f94bd2aba01c42ae83f9015e176c2d286e901662484062842f0f1a0734080844b0b22011c14380c1106242cc24a84e328c61cac3478381054e0c14064830701ce55542678e3303e207440c38083010a03f410386270afe15e48f040c98c3e0304070821317ed011e30f825d008e0094038861f0856098407c8856808f31cc012861f0e5e52f4aae80f9019219bc46f80468193187c12840478c3e52f430f855d04122364248402580e2032422580cf008e1b6c0648071004a035c27184470335035e064897b004b035c0678047060a032403885d90ba60304209861f029a17f4300825d04da05bc9778185077e517c96f949d2b0a009427184b102820634093819d833a0254275828b1dfe3b7c9b78e2a833b067404682890cae3e049b78e8c833b0a4414b86571cce4dbc7b3418d81c207440f88e331182068c14891d905ca295452d835314e60b8c98641878b6a183c444887f0ece47143eb846d063d061606b8c6c829b035c02386db0dba01c42ec85d30c3e12cc6368c5c81af011c36d86dd019201c42ec85d30c3e0cf419b825d0c020534025897918b9033e02386db0dba0324038861f07fe0cf419b825d016a180422584b308a21472023c0c900e2112c064807104e6187c06b80cf07fe52842f085d90ba612cc10481850a8235fc1df8727002e0064672825d1a82011c6ef81df2a7612b40ab418581ae033c64880fb818242ca06bcbad00e1033e06480710182187c06784e3100a09740a6804b0bb210bc2588e6301ae48dc96f40d7a432398c95d9224819f01c422580c981920034a64848e819301c42e985d90192561430f806f091d0326006861f067a0d0402480cf1636187c0648aba8093012406b40cf860a003419e8341019e03ec54b808505e503ee182800d067a0d0406785b50e4249843f4888526b600341a08ab3010a0f22067c5b503da2becaa685eb1629032604283828027033c00940c18182032407d814f8c3e5324639806e81f701c4067c44b0019032606080710c3e112c215800d0192174c2ec9233064a0cf40ea825d130e11fc2a540c9818201c4225800d01920cec0c240c9818201c4215844b001a18541a3836d0c3e5574a5e855d04120a7c128927d027231cc33740c180e2187c0a7824d0192344406783cb2aba03ec06080350dd604445d5818c81f7187c395837103921a4c99291710dd6063433084fe818301c40a780c9019e0f2c2718b690c3e093407d93031a224aac0c383710df6157406085db0b4a56f49a4850118ae05b4153819d091657640d8c30d1fbe127a0c3c0fb039210ac28040fb8c3e1574a8f40cf80e2004c1ff8805175a138a064c14f00e2187c1b680c90d5a174c2ec833d2b0a0ffc00684e3295e25ec1f885048193053c12686ff06da0d7c27280710826187caae8013050e0cbc19d81870b22168c2d295bd14964c0c28084690902193c0b681d303aa517c14f8b59023e33c41ce83b9095e10cc21786710d261304064819d0012033c07d81db036202547ce8ead0196029a0edd017202639ac77f83ed1a6212f20d8c55126fa223c8ba853107da3e4a067c6ff0a0205b40ce800900e2104c067855307aa00bc8d887f122ea4f847238ec10a6239ba0cec61f1636295456481e90bda2c7c5788b1708322b9438c86a109cd033e280816d0c3e16d40678b1b14aa2b244fa860f03d22b8c44584cd0831033e37f8071082600240ce80cf1dee3fcc5e88fc0833b16d40ce860f110620dc24e840d010a2a1a0cec61f177d033e30f85b50432033c3078b46819f220c41b849d14c602141ae40c98026061c2d285a32b7a12040389303023e053c1b68a4b0a0207540e98b59095e1a4c2608671085e0e74a2f8cf106760a7c3278469065e0a1c12686ff060a139420985b5049e2ce458380c9019e183c4418881106e1ea424e823b04322ed2067c387195e1fc42958569005e45d48d98f6519a63e8a064c00901f6033c00480c90292277c04283a4830f187c2ae85da830b187c6f0855d0a2e4d242ed414f80e2053c30f825d0856171c919832510ae074c0ea818700962d64006414f8c3e52f46f0855d0922176c0ea85a50e2104f6395892a81af14b41bb40cf9cd63ab44228e448193025477f88451dc9029e155877d0f9e0b6200ac0d7072a) (ReplayFast.packedGroup 6 0x2b540448b72832b07ac0ca405983d601621b7d32513790da6a1a803f15510d761e9905e86b32e5450f951684a74d042c5421184220214129435389d602540eb867d1e950cfe14f820b11be047c20095d080ef0034646807704ba034c06bc407049501de0fc833f128e035c03b86ab089655b203bc00d067e4b3c573872703f201dc0da40d381a6481a147cf7f20c2099c83540a78aaa029a12dc28f010a279c2df825a851f0eec2df828e84ab09545fd4351a222107a007c00f002e24921a6c23d04b90d260a58020864f002c0de418585aa131c0928d1326be472c00d417d82fa1de2001c0030309053e001814e8003000c0004135800604d2131c00304c501ee001807a864b000c287431f800613f210ac00304290c760018b1a861b000c279402580060092181c00307e50bf6001856485f7000c27442f5800612da00ec00300390bc6001955485df000c1f542eb80061242171c00307310b6e00186ca8573000c68242b58006286a150c00329e90a46001845282d7000c0b5425d80060972130c00304c10a3e0018438851b000c616428380062aea13ec003147d09ee001838284eb000c1be427380062a62137c00317c109b60018b7e84d3000c5ed425b8006278a129c0030605094600182fc847f000c5a34235800629ea119c00312b508ae00189588443000c61c421380062b0a108c0031581083600182da837b000c0de41fb800630ea0f3c09b03de172a0efcb2317660c8206ed49d01b9076e1008a6c83b30ad457f8085153901b601486b301da01b2065c0cb1ff907567f98237227d06fe28f84708133026405f41b1a19a42dc0cc90be8337066476a40a783461b34053418f8cd60a32071c34b04a50286b0682ed054219ac1a2406d804e1b02035d0d9049501a600f8031209a433c1c788072175011e2a7905e8043008473e80470c6a3a2a023c0211cfa3a240508e40804300840068e8a80430e1473e8e891c82011c10b85b52a6e15a4101855718ca22ac3f887f322e6455c8ba915f004239fc281873b00da22649c292fd0ca617ac304948724f21ed403585932b3e132c351820c804339f445587f122ea3a24720802f004216d4a9b856900d2098c05589450cf23a32034c433087a50a474040479d1a390472980690b2a08dc73e802f0aae0dd42da953701c6087c110823f05be063c0239191063a007c17a87f10d7a06441088349053e399a0c7ce531cfa16740348237005e155c2da953711560bd43fa8171046a158c30d40e38aae4fc43d340a181c613ac2b482030a9e02842148e81031e3a320ccd4ab1c05063e74381a3084e00b42da95df198e106c0538199003e3a0c733843b1ca502862758e870346109c64a8c7901422ab4055811903ce3a32071c5690406123474380ab09163a3474186790836189474088fd0852102472940bd817a038c2468acd090e13ac0d28cc71a4a41ba071c0ab017a153c2da86e70c06038c0c78427299e07641b486e101ee3f9c12d9066831f02ac1eb823916260e4458640e3847218147c040bda09a109c2da8f6f0ad2017c24680bd192a1b9c3018fdf183502f6101904d0852411c24590490836414a02fcf6f040612e48268427003e009c27581b7094e2ab4214904706f2164c05e9049090e007c055816701c6017a0c6c0390d3901762d6850d285e01743cf41878b061c7426481871116228cac39518830f1da43c08843038a4c820c2c261037a10a4374416f801a0f1a0a7c4d704c1053696182f282670b5423a4127aba60bea08cc00d1149044e26c91c281f7003491440f9801a1b9a06bc00d09dd034e00681be819f050428540c1850e0ffa015c02b073502ce0a084f081630d4417540ad805a1072054c76b0e25029e1488d1c8107131c8c24067805a019a038c2752ba101be3848ada808f08e419340259ace08aa009caa3010a0e8a006c0a70026187c2ae85db001a020c03880f9001201bc2608047004a134c26a8d5529021594183829d2aaa133c67382cd12725564042824d26262972006c08300e2029c00980f9001210bc012800d01c24c4c054400d8aba009403784d30c3e020c1308071014e004c07c8009085e52f4023800d095612a425183b7088a0944248836f06da079424a81190546369c8cb80a90166193411984351cbe0f547f740a9804a01bc26a84d317fd020e041806e814f01bc01284d100de0094269806f004a135430f8b1b004a2c1c4fa8b1d083211549898ae4814b07ac20c406f80e210bc24b80130c3e37840378071085e00942ae85db1aaa003434994b7008e517c151917d0362033c75880a500121934119867d1cb10296009861f0aba176c03880251aaa1a4c02380e706d22c72037c00d0d2652dc30f80a528be01ba052c071085e125a023c61f001a011c054825c810713440124047802603e4009861f008e1c2c37e8250808f003412581d5039a02c405681128027187c0098705004a01c42ec890d0762020a009c00d00261b740a780710ba600942ec804708f6029c2a54047808e004c05280a78c3e020c01240a580e2174c2ec854b2686283a023c0130c3e1b740068071004a0a9c02380838cd20982023c5d90ba6187ca3584f50929004e00680710ba600942ec861f0026097457586e312260a7ca3b4013801a0cf490b81cd00e2187c5d68cdd0e4e17640128d7f2942)) (q (ReplayFast.packedGroup 6 0x41847cd90e9004e00fc2b494350c261e7406287bf06c6440414a805d03ca0a8c80d863d0c4e0aac18b826a83cb003483083ab04ae0d445ce863902924f0426f80830dde245a0d8c00d27aa007c018940907aa3e0ca1a82630f3e10cc21e87432852426a026c28900e60eac2468487293a27fc01b855f036e137c86f917104ae080402694f7006201a4214838f003e06dc00681b109f645ec02f404d84ba042417b82770b1218fc12381e50046013411842898d2601ca0a7c3d12601012eb02814f0095095e12b82f880d75814035426f886209b492a42159c66140c14481f082bf232c1a1415784ba04340af82a500660d0c3e3837682770cdc02e407388de232c03940e5945a0c8c52340738702039409d807301f104ee039801f070e008443b838700e60974130801f1172008409d800d0302055c194832300ba289c31f8aa71d9d055e523815717c504ee10a813b06460c240abca4d23d60d6209dc26f0b7e2f8a08bc11700b901ce130813b00e60e1c12e8601016a581494c844905da055c8cb81bd07ee0bec19a8337053a316c74342fb940600820abc38704ba01cc1c084e300060f1209dc38101cb0e9c02d8a4080e70e1c12e8377070e09741cc839b00420bec11e8381001a0e8403980e521264a348028f7f0afe50d4a4e879d050e4f2c84b40e58b7e085402d832080e70e1c12e839907360e841238021047a003435e8157074a52742af8037126e0a1c1a08337245213ac100920700520694130852506ea04ec486888f112e455c3ba83b103ca01cc49080c501ca03f4634943516590ec62f184ed0cb10e96006832687430a7c17693f687374c4c0ab4399870e09741cc93130096580414f80c30ba2523a1ccc38718b50c9e1938260872b10c40de4387849a0e1a1c5d33f00b90e1e237822125de0e1c11092ef021a06cc5a48c3d1a122f021c3cb4907020e9c520805b03de4c6461e4383801a3dfc1bc909287032fe40b7827e86f3097411e856915410ddeb02826086eb52741438526811b1d243a9915710de50bc92d82a905561b0c0464307853e017213fc26104fe0974b028217049e2fec38c8255178e0e8c1918d8d282109fe5fd824d06ea06f41bb827f16720c1c688837884ff0dd40de81f9036e0034019811704fe5274005437786ea06f412a8013082616341bb437da93244ca1bcc24f1a122eda1bbc00d1f6244e484790fb29323b521bac013066209341278bfb176e342459c436f89ba1ff21a8d0ef1d5643f479a880722010be6153805c856f2bbc674867b0c9909b613083f7037907ce39590df06dd020e0418a34838b0be4719414b914e017207ac7af26150246670805c810727d4044833880cf544c02e406383064a4c8d4405d80c6020c5c1805d00ce282c006816f077a2852041c05d00c6019c505841f16ca07cc136872115aa320c19185bf11f255343f286f310fa1b5433d84111701018e041809100c62e0c56a826d083e22f4684808510fe2d7453891c518ee06048f286f925b9024656a809116ba0cc41a8409195aa09b40318b831a12020e1268b2880c74bbc0e2405d84da107c0418b290bda01745b281f3265e485411b8ad480bb2b5402e814b083e00840318a0b00b62db42688b7b04da03d45c084eb028601440f7808316521304014891b001a02245b9839101222e0c97791108123194c04d85ed06aa16fc64c909920c222242be8091005503d620f80211416016c5b6805d09b6052a031c05d0296137c010805d03fa058408e808304da2ca42f6841f17562d4c6d0922512c22dec32d82b7007e050404d84eb00522e041ba80630e9e0de43b9852f01e90dd66e088ea8107093420f826d16ca01740a584c100ce282c0418b811b1213745b6408380ce1044505405d86ea282c033824d06ee31cc1368b810e3a107c594809b0bda0d541ba8a0b03de03ac1be805d0106167c5bd888310fe222c98987cb238a2d4c8f28655274e16b410b82b107ea097c0b6895116b90df61368b810e3a0df45b2841f1652026cab38ad504da0d442df92ef17050176136857d06fa2d9420f8b29013617b41aa802106ea282c028805703de0ddc1e1891b123a003456a949d06a201fc9778b830b7e3264002906110fe222c244802b00ba50dc840437d86ea282c1af806686f3107c0428ad486ef107c0108b6d00b6282c1bac10d038b0d4456a4153882606f20a5c0ab09d600840b3814b1415019e0a983c316ca0504136841f15aa097411e806716a632cc2a487e70f96071426086931702241c9ac84c706ea4f346474375847a0f0c136800d16f2112c1d6841716e6170483541c5883e09b45b2814100ce32cc2a487e70f962b54390807f16a6048c12e823d02a60dd40288057123a1c3c055856f26b24e9c67385692769019e0a9837526260ddc0e2806686ef05042608693120d019e20f81ef16ca0d3c13683770a921fac9898b7b024a071c390815306ea014448d891d00ce1c3a1bbcad502a62d94136841f0282021453885d1170616fc19180890a862dcc2258b78838b02ec20f415396ca09b420f81ef02822db4666805b170205bc5c18ad5010a23e453887e70fd61dec3b380bf038a1a4c260820f02a632cc0758663196e0b021bacb6504da107c0f781410042191c1ba87650fd2498418283ab17061bb456a4375883e07bc8ca8b790896) (q (ReplayFast.packedGroup 6 0x94a01fc01300420f0c11e800d20c23dfc84985531ae60e3201bc5bf04fa08cc1468221045606ec1344013806e005c009800d009e008405583d307ae417c49b81a513ae00fa027c24d006e005c027829f06ee069c061948f05fe1742027c24d006e005c00086710026003403282a50416059c0398005009e12b2032c0010ce20174a4e82d1078a58045098571252a23da02fc02106ba02aa027c2b50ba216fc1ac4037802e00040068fdf0472001200bc01700be017200bc01706ee004c000804f0b0600dc00681bd0862481c19b8335064e09b417880e0809f005c02f805d054a003401b801700be0174009829f064e38cc0e881f1009e140a02fc261037a0a1c01b824d00260004338800d00be10c43238b7c80bf09341bb8017006e0a1c1248013001a055c0af82ed0b1208941378214806f0ddc00b824d00260004a4e89d7091a121c143803700be425476d856d0dee221c7db405f801a00fc02f8f571dda3d147a88f030d9a1554690405f801a00b4027903d205a255c81c404f809e3ebc4438ed2809f00b400681a3014e10b41558fb4807f13ac4fb908d2006029c8494037a93a157c4eb8073050e00dc1248247047a19c42c1857b0b02075c02f867b0042019498f803f0506046465b833501d208bc02785450c4202a201fc02100525274143902b159a0dec0668c69007e02044fe4065805208f40328079044631a41019435007e1e7c3ce877510c602b40c8902b068e1af4aa040ad81fa34e4065407391be047c11395d080bf52741438671034a15b4039805f056a3cc409a405f919648b402f407380e6221c0d18fb280e7068c76b406b867a0172009c24d00262f1c1918bfb060a03e2009cbc7049e00043388045074615243f287a900260984b0282170475004e12a81bd04c2004cb02800d01a6046421840539b2e418200bc0010ce2005c029824d0089014e00b823d0002014c018801f036219ec1e7848d090e42c41c790c100d203dc0cc90b880bf09cc165823480a7093402982e9009703e453a4017849a014c02580f9001a008400b82e914e9005e018905107aa005a029c24d000219c4271823d09824c4c02586d9004203e40298001001a017c2c19093029a3624062405f84fa016c13a832304a1014e0008671001a00c40d88583091a0ad402f905080970034373827e802f410c246805e800753dc8f5831280030e040008305002e012c039800d078e52746ae829f298e1a4c26084d3054a00dc86f825d090e24cc10b80030abe0d1c112892b0e2a45c415f854b04620e74029806b107611e402d8099810a2782035c38100020c1400b804b00e600341e3949d1aba0a7ca6386930982134c152803721be09742438933042e000c2af8347044a24ac38a9171057e152c118839d00a611f43f683670299014e23e838507b22024405880f10661ea43f6823b06ce03140428a9480070004025949d053e0a9401b801700e6437c12e8693090e24cc26984c1298e357423e800d078e0e141c08335240e000c1ce80ad018a01ac02983d925b20262056c04b00e6000400b825d001a5274349829f054a00dc86f84871266000c1ce821709a61304a638d5d078e0e14182838104761eac3d6880d106e1fa41ec8fdb08fa23e40a6406ba93a0a7c1528385018a01ac2df827d015a016c7438e731c923b5c71b81e31da502b6a4e829f054a1b3404a856d034a052410380f11d9202b4760406b9486016c1ec880910663f6a025c0730d26005c12e800107020034035804b019238cc6fe802d04c24a6407082ed03e2029c0e840c984c610f40068394818b0b242df827a8097005c12e80730702003402593e480d7005c000825d00e60e04006945d0a6e437c062806b27c90316a2e8539054a0174006929f1e0e490ca63815d078e0d2c4aa81ab027e01f628181d1051607c200bc00100e60e04006872b06d6005c03e895328ba093486f85390d1e1a4c8b882ad018a4f94012822c818b257c25a81e109be113205bc2610cda06f2057c32f00b901f600b807d00e5005e000836b00e61cac0068017082252742af824d21be1a4c156832f125645c49928be5159a16ca00bc07300021cac347865d0d260dac1c0824d002e017400385a90236475c004800d003202545ce828b046e3bca00cc297016d005e126807300021cac347865f055a437c1c0800d065e082c4958017077e009411493e4802f01ccac08001065e0dac47082ad22e2437c3958381001a005c11493e50b6602bc2018676800f0714281400180e60eac1c080070e5615ac6c7837103920734062855f00fa0934156813d0d26121c86f8257019207cc00c800104c103262af853f0d624adc1d480c9033608e4034419ba902133c178805b0b7e48ac55f40c9801a31144f0819b1ea6032471d419b988a0684649819b1d7d06860a4805b0c060b72062c381001a0c9c9ea404d94de0a5c1c7400780e60e04144804d04ba08f40d8800d27aa001c0628239251a43f47da8263087a19fc89f829500ba073c1518b9d034205241bf41cfa27e095c81e845f091244a2062c00d039d001e12e823d036200349ea80c5047200840068263087a13e476e800d1d56154c726829500ba079473b82a3173a06848c884f70fe2001c95041e5852a14c431e82ab0f9e0c8c16c40c584ba08f40d8800d27aa0f54131843d0472) (ReplayFast.packedGroup 6 0xf841ef80270042295423e825d13ea08f400d8011098213445718419163a0c7435e8ae5162e2bec16d813319ce01bc3f3847322c1006e00d805d01e613ac8fc94652635006e12e800d0412082c00d4027801a33aca3382090416097400dc8df190e2364a05929905d62a141064017806201c400f40118116005c0088a75004d004604584dd0022005c00d8305002e022c013401b84020974027800d004e095c9679521003629a402e401b8d5e08241058c8704f209dc084890f23ea037c01d85750a95005e01b834f0022022c03684eb00421374017801b08fa104c00b8191001a0f0c01f81b700960174a4e834506c20d8c16f87eb00122b64061807f017613940ce86570286014407781c702f600aa01bc08b00da008426e825d005e104c00b8011047a00341e1803f036e52741a2800907be2b649b680470c4203fc1b184a5051e00dc5ef40478022022c03684eb004209740178413001a0f0c338804706c602041bc8f7280c300ec1e040118162137400884db00c102c6008802f001a12243cb844b0ce9012e0458017007e017418d832917bd004604584dd0022012c0134011a8ca00cc12e8bc9054a03641a180112b21006602e8019293a02541458f031dbe3bfca4c8e2a815b2b6400440a38ae60832045c0ad049a022c04283e68117134404580ad09ba07a400580c90162026c05183c908961562064c085067102c610c831501921bcc2f680b1024a0a32064c21902e20c5412180750f6204745d087d90576097c173408b811602b40428414811702b4045800d0f86021416440ad8116002c0068abf015a1f0c54440ad80160c3c1268a6501360a0c2f684d1156e022c55f930b04321ecc41b84dd09b6278455e80cf024a4d7c03a846902da05e48c18ab8815317b41aa87190d421ee4985408b8116002c187824d14ca026c1418719001a0224556844b05662acc1f292bd24d5022e045809f810a09ea045c08b09a2021412683e7065a0e4c32985ed06aa16fc38c84dd0672027c11d8219082a22f4441887f106e0fd49af869f08d24db412c409f8f52220445e408b89b6002c2374081801a0d8c005802f04ba104c11e805300db136c26e8061801600fc32340538042417c7be826720d1006e00d8338807f002c105802f04ba004c00688cb0566112c01f945d26860194494839f024e481c9f7824b21be316a01fc8cb04ba06dc4f4833f066a481c12590df0d3500be029800b1196020c00d8089002e002c0b5825d047a00345e98021007e00ba029c00b04ba136c009402f9efe014c849400b8016544c00ec00b049a0ba400581f9002e363c63b86fb036a00340e9817f03020b0411488f527dd002e19d833100160934994400b849a0cec02e8017001a527400e800100120b4c13f93e51196020c13e858303aa0a5c0d7800b0d91007619d833106da07e4030802f003a01b4385843f05822fa4497406da93a036c7de402f80c20aa446584db07860ceca4e805d002e04e415e82bb0e0632dc0198489215e0024017806d05a630f42df822080db0cec02e8331067200f413e402f801a0d8c207802f071a1fcc8af806d227e3ee42888edc80db00341458f6b24b640f2030c8cb09b60cec198801711ea002200bc061002e0bba030d2ef00ee003412e931105660832020d2890ae900a603b82b2803709ec12e8013028211f41e184c105e6108c39084db09a20e9c1c982d5024a4a2c0998d130616006c02087e70fd600a40308837113a208c3a4935f2afe18942a8809e804f009c12e801309ba029a013c25d00260f0c26080a90042009c04280810116136c268827b05e6108c1d38393024a04cc00d804100d900fe12e83e10025009e12e80130152008401384670982136c268851f061e11c44778a97050623c42378ab700fe01441c883610266344c94e803f0fce159c2a885b9106e0612054c14104ba013c001802d015a01741a180a9058a0b3c357808514ee25a40cf40ad84ba000c105816f053e01cc25640a988c60dcc0b140a781320ce2008c24700660a94008961914d900b600983c3047a0034018801f004e029c7c7807106d200b4a4e40a7803e00c400983c3047a153c05380a91b2e3ae41bc40a9814e00c400f823700060eac0098f831ebe091c0548141029200b410084ad071e569c8fc40a9884a153c00f83c30d3a509c1ef8f8903ee1a0c22740a78062153c00f802700260f0c11e949d005a0da4053914f07b63e12053c0310cf63e42016c01f00060eac0a08149014e12b2001c02d00060d2c4df803101c6527402e8013047a01c42df81d9059e0b4412d84e103bd01c60068a80805b000c02e802d04ea0214139402d80260b3c168827d09c20842001c013299201c4016801318e6000a016c071002600c4a648c73005a316c053c065071d01e6013836880e3082c14f807328ba004c9268c7318b5019646f8137044e0562016c01f00260f0c11e800d005a05241b4825b1f1d013e1248009009e157ca4e90df049217ec0388013299212b2027c2490e0a1bf43858013001a1a3c646804f00ca0d5c03c830129ee0adc5cc8031003e5264922407983a60b0414d84ac80cb0924382870b27262f24471922519ca12b2027c2490011011e009802107860034126804f20be3dc4830804706f1013e0098021078608f400695f90372099c3f98f7d22be)))) (q (q (ReplayFast.packedGroup 6 0xa7c0398167095a014a030c7c508c1014e0b380b3067202644fa40198032136c00c801104ba014c14384c1068a0d2c0c883050c421374a33806101fe193c58e8419163e190441e8afa80c30a1ca33949d163a2c7c320909720c6010c7ea40198d26014c143949d07c60d2c94a8191068a097403080c3048e088c1b185c9050e527405d946708c6022400c40bb804202ac27581c30cad018614383450696060412e9605017651740d6853700c24c4c3618cd50e0a035a05dd49d092d020e00480b313e9014e639805d04ba020c1f08363053e082c03980111072130411e82a50786036c23e8ceb083200842758ae513ea2c741ef805303220cd494c820d082610c4681920701761e9c2ad838901ed014e58f834714aa0b7c04380ed00420c74029828f2682181c05d81930b6e10dc2e589052609020e02e82a5092e017415281670d26097414f820b00e6020a059c0c909d5020e12e8391010602cc19a83db25320bd2059c299016603241a9410780d218c418e4101837e128207ec241056103de7e3821f20c103ce008806881e3131401f40efa42e4b3ca80405f80420f5c02f40e988fa051c18e40cf83de033a070c71d0bda552206fc653024a0652067c35501360a4a05fc09b0bda0d5438c8319019e02fc3af8761238a1f5c28c850d10fa091409080de819f0c6404d85ed06aa1c6402880cf0f6e1f7445881dd048a037e36b821c819f1e1c0e38143246900f6126803c8153093402c409f849a02d201ec25d001f00f402c8cdd293a00f40fe84dd249a016440284e108b6062c087850719ba003c08992bb0a6e14ca01ec05904fa27d40538339001a33844a3805d0f8600f202cc059013e27d405a827d0672290c52080cf2626286432a80a8819f09f452183391476194c054c0a9144202144a689e0813f02d402c827d06721cac4fa80110d2a193c52180a914421dfc04c405989c2016418e8011252a0a0c02c809f0639016602c80df019e2afc1648085163d033e06f80cf08de16fc008800d0009033e06f80cf14a9037e08681b2819f2c7420c81fd010e2c3c06794c900ba01f457282c70a8d033e20c81eb163a00342608167122253241c880eb00ba0b840d44059816a0dbc089800d00b2033c5788bc10022034e2df8004819f016406780d315ca2e94a5980a881a7034c6c980dba9920172069c011043202a494a80cd0caa2af2067d4c9038101661648c31174e2f0c58f809b02564c2c00887b7252a016455f407d83fa01f43d040cda3ca4bdc95640c9869202aa05ac0b5166e03241f38ac9019a0cc41e640cd95920f9c1e680b5166e4afc064c0c915910156098805502c1032606480cd00164a5450040cd879a0f9a064c0c916962b241f392ef0799032656480c90ce20004065c08b0d2503261f38ac9079a1af45a48b3515920c5c11f85bf001a050400580c90676431c8289181059a4c4c59840c99692017406482d32a0e02aa064cc4d2a4502de4578885115a22742c1860a816b0d7c12e40b180ba03cc169808e813b0cec02e4095867a485c0e5800d0e65023e055806309d50206ae883fd0c5901fe361820480fb018c3fe406fab020172036c54f0d39018e0378063002a123408783a5001a281413083fb088201b2037c1bd00c7137400ac0150022136c02e801d13ea013e1698b1c803b13442468011076600742258b0e803b003418e84c101d627d420c8b17161e2c5409281ef140a17ac04e817d02a90056246801d09a60054027825d016a0a42027c671000245c402e872b264a1a3c0f0865d1c1e01ba00ac01d002a059426980630e56013c99286710002123402e86c300df01f45834063802a08040474015803a00348b895770ce20004246805d098200546c7803f105605cc0318534802b4aec29b8115091200748b88cc3020e0034abb86710002437c269848d00ba13040d680d9151a005401f8b07063e028403e4015835a437c338800100ba1cac992877f002a01f458689f315be2bb458287db160500fe18e841913ea2c1c58f820f15f50076260801d00d201c200ec4e3091a122401f9045003a01bc4fa401d801a017400e86a500661b0c2f1807d097e48a413f4071863a11f4a33863080df0c7402e9045160e17dc58e8187083100561b68633002901b608189da80c70f7c193404fa2e21472025c04f0786012c0128069001a09840de82e90dce53dc0b386ef090e039c45c831d00c6160c89d406980260972027c04b078600c40b38487001a09840de82e90dce4894034927305f9012e1e18111037a0e5c95d4025808e044402381fd025e0dc437e83c300960094080404b83fa0584096811d025e1e841e19375006a130400683710df21c54402839d23e2150449082a7050a06cca1186152782013c04a804b00d20b5c89e404f801a01b4031804e80db0bf407384cf006202143688abe80c701a4031867b03ae0b5c8474063a24e44e46928f50809f000458e404b853a0bf4a598c2904361a12023c1fd06e21bf437c83c3006a093402381610f4204b4025804f23e215041408256809f48946d0805d078611240de83a908520c049fb821480970f0c1304047878609841e1804703fa0dc437e810f020625ec01289da808f0f0c01a803f801a02da01bc64126f100be088805c8057018c0c181cb2569006e26d801a804f52ec4f8401b8022) (q (ReplayFast.packedGroup 6 0x424c1c580c4803b000c00c808b000219c4005809f010a006c053809704fe2afc01280af01260a0a00dc08500022a8c49c82828033000c04f80190036106400c8003163a240c482800f0136050418e85ed00e60d5400e819101222c7c0118b0915ca008402b805100522bc403f81b28053195418e871d03de1a8428d864302ee05d42de87388047000c06486fb013a00ec4628ce500ee3f5a00ec003063a2c7438e800f03de026c2f6800d003a02543e18ae514c22bc409181e70a360b9403a401d8006295418e8b1d001e026c0a085ed06aa2c7c0438b0f0046009c584801d094d009e001831d0e3a4c4c0a58b1701be2bc2011c003163e295418e871d120a07bc04d85ed001a0c1c0578a6115e21a8406680bf0a36085c073808115c9006e001809f0036106400fc003013e000c04d8097063a17b45838b1d163e009415c95192ad2027418380af10fe29549168af10fae02945728ce301fa033200dc419002f27d458381ef00b6005a00cc4df18e62c1c4fa801900b6106200cc419000600840378a55014a05bc18e85ed06aa28743af8767163e471444487190c524dec00c801f264a1b1457282af07e90066001806f015e0ab49928ae30021005e20c831d0bda026c2c78b1c8023106453080ce80070034008834d005e000c00b83c3003247b494a81672956138401192cf24ea1b0c90c8121003600b47144023805e52ac001938b01c600c400d80b5006602f40468104802f0034008834d005e000c0a0806902ce4a540758a5529561a4c00b808f008a062401440178022000c0b38693005e1f7c29d854d05fe52ac94a8069069a0504a1f80171b9a040c9898fbf1c5204b4010805f00da01e40a9818d0045005e00880030d2600bc01c80aa8023000c26e801101e600bc260834d001a000c00b80410092009c0838e2924ea48b496780ed021d01064658002804f00bcb09938b004d00be017812f000500be00184dd002203cc2608003002e00bc02580d1060e07b4916804c805f00bc006834d021e06f437384310276481a017c01100060104017922524ce03cc26081ed009b2be408340418006004400b80f301ee48b4041830729ee009e1718030802f03cc583401189be000e1a6800300220304a558041009a0f0c00c805d002e008405583630a460e0c11c803106f23dba00bc125004e16fc194801680bb000c06086e7000603fc060815a809b01a407f80e880830044349402781f2049c517401180060044013800d0032003407980ff01f2056a01fc52913e9009e008800301e61304038401189b603cc001801509820d3401f8027002100fe0108419151e2c1a013d0df2956198c1b982bd016200fc061835b02520132008c02701420b0a001c00d01aa006405d8325001a000c06a8019008202ec006805d022e00441c881008023003402e8117002202ac1f1839d00c21b3c16483ad010a2ad454e8c8f04250186006860280bb00441e180b3005208e400280e480830354001800d003203e4006815a800702ec1a680d7001a035400c80410006063c016806101b20174579835305ae35d2001c0bb18b6035c1a68003001a035400c805d036d035e05d94e6808302ec06a834d002233ac1ef8040817731cc06a40418076035c06d80730176047c48f812b0212010408a40d581aa01a4a7380e881ab03c4034816f01a903c603480f11fd5043e087826081e305bc034834d0076198ca63805d0f9a020c672825f060e072c498842114a9035607884d30d25023ea768eb1052a017c04740bd81aa428a05acf8f03ee3e0a021c04320c500a60108031005202f48284039850e00e2058c5c30169019614380b08027004c05a4047850e011a001c0030169017605a806500b9003e11e800e80b308f402c402d805a02d202ac28700a90056143801480c70a1c031408f850e023a04ac09500b901f6143807c80e30a1c0384045808a02d2071c28701c504bea5b805c81bb0a1c06e412d850e1012095c14500b9049e143853c824b0a1c1814121850e0c4208fc9130169046e14393f6823308f40c541158cb202d2089c287164d044614386a4821f581405a410b847a1a5a084c227016903fe143946681f708f4143932881ef042c02e40ed850e523a06dc8d9016903668f5805c81af237c02e40c9aaf6017205dd40b00b90286143934681330a1c925409799ba0172041c27100b901de151805c80e7082c02e406d844602d2029c2a500b900ee104805c806742740fb90c680530084018905127b2410c25c806c803700c482881f72085006600c8033002200ec031949d0052014c2e8801a80a709742708da1012e2b2c0fa922d24ea523c95940298022137400d8077229200a4587403b806600641a094c9003500ce00c869300a600cc01c94670ba2118c042819e807301740b3929528ba14ec03980a1245a38a42b8808514fa212a019c053293a0f8c00c825d004200e40418247013200cc06c81a703b603ec0d681ab057a00eca9a8c5e813302ac11e83c309d602cc19c89f5010a01e4afc81c2810700643498053007202ac12e8083006600246469229222612ec6a04039804252741f1825d047a0f0c0a08167252a51741a1854d0a7601cc1118079122a0f0c01c83af061a1a7203cd05f00f23dc2039ce2302ce0974202824b0f06383a029c0190d2609741a0820b054a) (ReplayFast.packedGroup 5 0x3c00685bf2956053c13f4015800e0214009801b13c1003e00180070016004c042801b014e003c55f845b0506000c042800b002300040098aa3151203d4ab5400f8006001c00580850506000c00c80070002190438b8329010a002c26080130b7e2a8c05b80e10de20fa2003c419000600440038019013e003c00a802129560f8c00194ab0282003458e8b1f002e0b4c9778727222602cc08883ad0145008600180150022027c00780070032130400bc003163a2c7c03292ef14a9005634984db0023000c0038011002a201458f4011800600441b58689002e005400880ab0006006458e82c700fa2b9200bc003002a0dac008809f000e0064031800301360c742f68355163a2c7c583951925de0ccc43f8a5514c20294286811d02c10056001802100231a4c003801107562c7a008c003013e001c26f80030e564c94abe8003163e2c1c4fa8ba125de0ccc02d8010800f000c00b8015000e1af40068019013e01640a0802322264c4c2fb86028047000c00c8007002a005c35e809f00b2008c02780aa804700640318529135d005e001809f002a001c00c8017008e2c1a00ac003000e008c6c78a550ad61af400c809f00b214a400a86928047000c00c80071b1e295419594ab004653b45834023800600640038d8f14aa15ac031803e800f000c00c94ab0046001c35e809f00b2050401284c122260f8c989839d075a17dc8e7800d00322c7458a8b190c82001452b933b00850096001831d013e17b41aa80230d7a016400c800706da2c740128065262629543bf8d92804b000c58e8b1700ca031c52a86a10efe2bc2011c00306d60064a558023013e2c1c01283c505fe47b40b491c304c2110c3ff84b52c2a042c03d40258006001c0118b07013e135418e8019163a00dc58b40238006001c010c017013d001e34984db0d262c1c001836d00321a3c32f957d21be018ca55836b0d7a001c54680b901321e1200fc141003b02a400140198032007c00e8003001a0e2c00680c50d2600141d3401d803e006400e8003001a0e2c0018021013a019a010c085001a2afc14180d31579007e20c8003003a027c00f800f03de026c0a0831d0bda00641aa800d163a1c74010911326262c2457280b30caa048c0298117000a3f7c52a819707161b1c3628b1e8043000c00e8b1d013e007c0078141003202ac584802300060c7404d85ed06aa003452a8027163e01ac077401f8832000c04f801d003e005a00ec6930033000c04f801901160004338801d0042025c13f8025015e0464006827b018a10542c18a588043000c04580010ce2002c27180a72626000c000800d07460d9413d82cd0b06))) (q (ReplayFast.packedGroup 4 0x7fc00c400b8006001c005800f0982000400c8065061d008600180070002003c00c82d3058e0ce40fe845b00aa0d9200fc0070002006435e83290c8216fc00a801b84ca160c13f40158006001c000800f00320b4c163833900fa0d92008c2d3002d003e0018015000e0214008800f0116006400b814105a6022400d92ef01b9006e001808b015619c40068abf182e006c367401d8282005e01e8002802b000c00380850022005461e92ef15790056001800f0196001a008c6bd000e003c00c80850022005c320801f000619c4003808b001a006413e82d3002a0a0c0b580ab0542006e1c8802b0159005e0018011000e003c045869304410056006801905a6425a008c003013e000c00385bf0d7a003c045801d03de022400888bd263221fc0a891c525620022008c00d003202ac7d594ab1d9e0df487a400f8006003c0038085002e004400a801b25de0a0a00dc085252a084a00ac0030022005c00a92ef03f500460018017000e021400780010036008401192ef08b60042011cbfb09862afc63e8c308043000c007801b03fa005c00380850002006405582c700424bbc22d805514f100860018abf174e0434426401b8006005c0038001002600549778bfb1272290a00bc007001e000400c8641002e093c00c94ab1d61005e00c80070d7a) (q (ReplayFast.packedGroup 3 0x3143e180fa8023000400880188017000c00380010116003c00c800b0156027c00b869308ca52ac4338009073a0eb410b8a5707b9002e000801d001e006419c82c50006001c000808b001e0e9c6a183648003003c13d80030016001c00086710026003c00c8015004202ac00d833903fa00d422d811900aa0d9400f840b0236008a00fc003001e001c0098001002a002c01080ab00360ce422d80350ce204642c1841504323f4200dc4c90745005600782c9002a001c0008019065219042df801a8017000c003801900c600043388013001e007c164802100160ce40fe880508b6046402a8da102260d9420a8023800e) (ReplayFast.packedGroup 0 0xc0038001001600440458019013e003c00680050012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34790 : (runProg 6 (evenMask 217) (s34790,get4 s34790 0) p34790).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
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
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6157 := (m.poolC false [9, 51] [30] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6401 := (m.poolC false [24, 27] [30] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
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
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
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
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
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
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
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
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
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
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h6 h48 h82 h84 h86 h88 h104 h106 h110 h112 h122
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u92 := (R u88 (R u84 (R u82 Z1007 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s34790 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3645,(R (R Z7574 u92 92) u110 110),(R u1 Z4 1)⟩,⟨(R Z810 u112 112),(R (R Z4962 u48 48) u112 112),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1907,Z5790,Z1907,Z1907⟩,⟨(R u127 Z2852 127),Z6683,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u6 Z255 6),Z3827,(R Z7676 u92 92),(R u6 Z255 6)⟩,⟨(R Z1285 u81 81),Z5127,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u106 Z2116 106),(R (R Z6016 u68 68) u110 110),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3090,(R (R Z6821 u68 68) u92 92),Z3090,Z3090⟩⟩,⟨⟨Z488,(R Z4296 u86 86),(R Z7768 u122 122),Z488⟩,⟨Z1497,(R Z5373 u86 86),Z1497,Z1497⟩,⟨(R Z2345 u110 110),Z6319,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3252 127),(R Z7103 u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4767,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5582 u48 48) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2661,Z6526,Z2661,Z2661⟩,⟨Z3439,(R (R (R Z7342 u83 83) u92 92) u122 122),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3683,(R Z7602 u116 116),(R u65 Z32 65)⟩,⟨Z1048,(R (R Z4998 u48 48) u112 112),Z1048,Z1048⟩,⟨Z1941,(R (R Z5828 u48 48) u112 112),Z1941,Z1941⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R Z6707 u116 116) u122 122),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u15 Z318 15),Z3863,(R Z7694 u116 116),(R u15 Z318 15)⟩,⟨Z1320,Z5152,Z1320,Z1320⟩,⟨Z2214,(R Z6124 u92 92),Z2214,Z2214⟩,⟨(R u63 Z3128 63),(R Z6839 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4424,(R Z7817 u122 122),(R u15 Z517 15)⟩,⟨Z1514,(R Z5415 u86 86),Z1514,Z1514⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6412,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3273 63),Z7120,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u6 Z688 6),Z4823,(R u6 Z688 6),(R u6 Z688 6)⟩,⟨Z1783,(R (R Z5639 u48 48) u112 112),Z1783,Z1783⟩,⟨(R u113 Z2727 113),(R Z6560 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3506,(R (R Z7369 u83 83) u122 122),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3729,(R Z7632 u122 122),(R u1 Z92 1)⟩,⟨Z1142,(R (R Z5052 u48 48) u112 112),Z1142,Z1142⟩,⟨(R u104 Z2007 104),Z5882,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2978,(R (R (R Z6767 u68 68) u83 83) u92 92),Z2978,Z2978⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z3958 u48 48) u112 112),(R Z7722 u122 122),(R u104 (R u88 Z389 88) 104)⟩,⟨(R (R Z1392 u83 83) u92 92),Z5190,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2242,Z6163,Z2242,Z2242⟩,⟨Z3183,(R (R Z6862 u68 68) u122 122),Z3183,Z3183⟩⟩,⟨⟨Z565,Z4580,Z565,Z565⟩,⟨Z1545,Z5479,Z1545,Z1545⟩,⟨(R u113 Z2531 113),(R Z6453 u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3325,Z7150,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z731 15),Z4874,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1817,(R (R Z5703 u48 48) u112 112),Z1817,Z1817⟩,⟨Z2769,Z6596,Z2769,Z2769⟩,⟨Z3560,(R Z7420 u116 116),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3773,(R Z7650 u92 92),(R Z164 u20 20)⟩,⟨Z1236,Z5094,Z1236,Z1236⟩,⟨(R u104 Z2079 104),(R Z5979 u68 68),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u127 Z3050 127),(R (R Z6790 u68 68) u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4128 u86 86),(R Z7740 u122 122),(R u65 Z447 65)⟩,⟨Z1452,(R Z5343 u86 86),Z1452,Z1452⟩,⟨Z2288,(R Z6264 u83 83),Z2288,Z2288⟩,⟨(R Z3225 u122 122),(R (R Z7056 u83 83) u92 92),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R (R Z4720 u48 48) u112 112),(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨(R Z1627 u24 24),Z5532,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2594,(R (R Z6490 u92 92) u122 122),Z2594,Z2594⟩,⟨Z3393,(R Z7297 u83 83),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4917 u48 48) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 Z1855 104),Z5750,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R Z2804 u86 86),Z6654,(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3613,Z7448,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3652,(R Z7584 u110 110),(R u1 Z12 1)⟩,⟨(R u84 (R u82 Z904 82) 84),Z4970,(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨Z1918,Z5802,Z1918,Z1918⟩,⟨Z2870,(R Z6688 u122 122),Z2870,Z2870⟩⟩,⟨⟨(R u6 Z263 6),Z3831,(R Z7680 u92 92),(R u6 Z263 6)⟩,⟨Z1291,(R (R Z5134 u48 48) u112 112),Z1291,Z1291⟩,⟨(R u106 Z2166 106),(R Z6022 u68 68),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3094,(R (R (R Z6826 u68 68) u92 92) u116 116),Z3094,Z3094⟩⟩,⟨⟨(R u106 Z495 106),Z4316,Z7789,(R u106 Z495 106)⟩,⟨Z1502,(R Z5379 u86 86),Z1502,Z1502⟩,⟨Z2358,Z6332,Z2358,Z2358⟩,⟨(R u127 Z3256 127),(R Z7107 u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4789 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1734 u42 42),Z5597,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2670 u20 20),Z6538,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3458,(R Z7348 u83 83),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3699,(R Z7611 u122 122),(R u1 Z37 1)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z5008 u48 48) u112 112),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u104 Z1951 104),(R (R Z5853 u48 48) u112 112),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u49 Z2927 49),(R Z6712 u122 122),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3874,Z7700,(R u79 Z334 79)⟩,⟨Z1341,Z5157,Z1341,Z1341⟩,⟨Z2223,Z6136,Z2223,Z2223⟩,⟨(R u127 Z3151 127),(R (R Z6845 u68 68) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4460,(R Z7840 u116 116),(R u15 Z525 15)⟩,⟨Z1518,(R (R Z5427 u48 48) u112 112),Z1518,Z1518⟩,⟨(R u49 Z2514 49),Z6430,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3295 127),(R Z7125 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z694,Z4839,Z694,Z694⟩,⟨Z1789,Z5650,Z1789,Z1789⟩,⟨(R u113 Z2738 113),(R Z6567 u122 122),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3528,(R (R Z7388 u83 83) u110 110),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3739,(R Z7637 u92 92),(R u1 Z104 1)⟩,⟨(R u88 Z1159 88),(R Z5074 u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2029,Z5930,Z2029,Z2029⟩,⟨(R Z2989 u42 42),(R (R (R Z6775 u68 68) u83 83) u110 110),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u1 Z411 1),Z4000,(R Z7726 u122 122),(R u1 Z411 1)⟩,⟨Z1400,(R (R (R Z5323 u48 48) u86 86) u112 112),Z1400,Z1400⟩,⟨Z2262,(R Z6168 u122 122),Z2262,Z2262⟩,⟨Z3189,(R (R Z6873 u68 68) u122 122),Z3189,Z3189⟩⟩,⟨⟨Z579,Z4632,Z579,Z579⟩,⟨(R Z1551 u86 86),(R (R Z5504 u48 48) u112 112),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2537 113),(R Z6473 u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3351,(R Z7163 u110 110),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4894 u48 48) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1822,Z5715,Z1822,Z1822⟩,⟨Z2776,Z6610,Z2776,Z2776⟩,⟨Z3572,(R Z7426 u92 92),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z200 1) 6),Z3795,(R (R Z7657 u92 92) u116 116),(R u6 (R u1 Z200 1) 6)⟩,⟨Z1254,Z5103,Z1254,Z1254⟩,⟨Z2083,(R (R Z5984 u68 68) u92 92),Z2083,Z2083⟩,⟨(R u127 Z3061 127),(R Z6807 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z455,Z4152,Z7746,Z455⟩,⟨Z1470,(R Z5351 u86 86),Z1470,Z1470⟩,⟨Z2302,(R (R Z6282 u83 83) u116 116),Z2302,Z2302⟩,⟨(R (R Z3229 u110 110) u122 122),(R Z7063 u83 83),(R (R Z3229 u110 110) u122 122),(R (R Z3229 u110 110) u122 122)⟩⟩,⟨⟨(R (R Z616 u68 68) u92 92),Z4738,(R (R Z616 u68 68) u92 92),(R (R Z616 u68 68) u92 92)⟩,⟨(R Z1631 u24 24),Z5540,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2598 49),Z6495,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3399,(R (R Z7328 u83 83) u110 110),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z759 15),(R Z4937 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1874,Z5758,Z1874,Z1874⟩,⟨(R u63 Z2811 63),(R Z6663 u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3617,(R Z7480 u116 116),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3661,Z7588,(R u65 Z20 65)⟩,⟨Z937,Z4978,Z937,Z937⟩,⟨Z1923,Z5809,Z1923,Z1923⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6695 u110 110),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u6 Z270 6),Z3843,(R (R (R Z7684 u92 92) u110 110) u122 122),(R u6 Z270 6)⟩,⟨Z1298,Z5139,Z1298,Z1298⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R Z6027 u68 68) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨(R (R Z3120 u92 92) u122 122),(R Z6830 u68 68),(R (R Z3120 u92 92) u122 122),(R (R Z3120 u92 92) u122 122)⟩⟩,⟨⟨(R u106 Z501 106),Z4340,(R (R Z7795 u116 116) u122 122),(R u106 Z501 106)⟩,⟨Z1506,(R Z5388 u86 86),Z1506,Z1506⟩,⟨(R Z2373 u42 42),(R Z6340 u116 116),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u127 Z3261 127),(R Z7112 u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z671,(R Z4798 u86 86),Z671,Z671⟩,⟨(R u106 Z1749 106),Z5605,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2700,Z6547,Z2700,Z2700⟩,⟨Z3464,(R (R Z7352 u83 83) u122 122),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3706,(R Z7623 u110 110),(R u1 Z44 1)⟩,⟨(R Z1075 u81 81),(R (R Z5017 u48 48) u112 112),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R (R Z1975 u70 70) u110 110),(R (R Z5859 u48 48) u112 112),(R (R Z1975 u70 70) u110 110),(R (R Z1975 u70 70) u110 110)⟩,⟨(R u113 Z2952 113),(R Z6738 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3878,(R Z7704 u122 122),(R u79 Z343 79)⟩,⟨Z1355,Z5164,Z1355,Z1355⟩,⟨Z2230,Z6150,Z2230,Z2230⟩,⟨(R u127 Z3162 127),(R Z6850 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4492,(R (R Z7845 u110 110) u122 122),(R u79 Z544 79)⟩,⟨Z1529,(R (R Z5439 u48 48) u112 112),Z1529,Z1529⟩,⟨(R u49 Z2521 49),(R Z6440 u116 116),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3317,Z7129,Z3317,Z3317⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R (R Z4855 u48 48) u112 112),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨Z1799,Z5661,Z1799,Z1799⟩,⟨(R u113 Z2745 113),Z6579,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3538,(R (R Z7393 u83 83) u110 110),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z146,Z3746,(R Z7641 u92 92),Z146⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5078 u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u104 Z2062 104),Z5946,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u63 Z3019 63),(R Z6780 u68 68),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4028,(R Z7730 u116 116),(R u1 Z424 1)⟩,⟨Z1407,(R Z5330 u86 86),Z1407,Z1407⟩,⟨(R u106 Z2270 106),(R Z6244 u83 83),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3196,(R (R Z6877 u68 68) u122 122),Z3196,Z3196⟩⟩,⟨⟨Z585,(R (R Z4680 u48 48) u112 112),Z585,Z585⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5512,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2543 49),(R (R Z6478 u92 92) u110 110),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3357,(R (R Z7167 u110 110) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z746 79),Z4901,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1832,Z5723,Z1832,Z1832⟩,⟨Z2781,(R Z6616 u110 110),Z2781,Z2781⟩,⟨Z3585,(R (R Z7431 u92 92) u116 116),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3810,(R Z7662 u92 92),(R u1 Z213 1)⟩,⟨Z1262,(R (R Z5111 u48 48) u112 112),Z1262,Z1262⟩,⟨(R Z2104 u42 42),(R Z5992 u68 68),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3071,(R Z6812 u68 68),Z3071,Z3071⟩⟩,⟨⟨Z470,(R (R Z4175 u48 48) u112 112),(R Z7759 u110 110),Z470⟩,⟨Z1480,(R (R (R Z5359 u48 48) u86 86) u112 112),Z1480,Z1480⟩,⟨Z2313,(R (R Z6292 u83 83) u122 122),Z2313,Z2313⟩,⟨(R u63 Z3237 63),(R (R Z7067 u83 83) u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4748,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1655 u92 92),Z5550,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2632 113),Z6510,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3415,(R (R Z7333 u83 83) u92 92),Z3415,Z3415⟩⟩,⟨⟨(R u15 Z764 15),(R Z4941 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1894,(R (R Z5775 u48 48) u112 112),Z1894,Z1894⟩,⟨(R u63 Z2821 63),(R Z6671 u122 122),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3632,(R Z7486 u116 116),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3668,(R Z7594 u116 116),(R u65 Z25 65)⟩,⟨Z1025,(R (R Z4987 u48 48) u112 112),Z1025,Z1025⟩,⟨(R u6 Z1931 6),Z5814,(R u6 Z1931 6),(R u6 Z1931 6)⟩,⟨(R u88 Z2889 88),(R Z6702 u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u15 Z305 15),Z3854,Z7688,(R u15 Z305 15)⟩,⟨Z1307,Z5145,Z1307,Z1307⟩,⟨Z2189,Z6112,Z2189,Z2189⟩,⟨Z3124,(R (R Z6835 u68 68) u110 110),Z3124,Z3124⟩⟩,⟨⟨(R u106 Z505 106),Z4384,(R Z7811 u122 122),(R u106 Z505 106)⟩,⟨Z1510,(R (R (R Z5408 u48 48) u86 86) u112 112),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6401 u92 92),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3266 63),(R Z7116 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u6 Z680 6),Z4815,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u106 Z1756 106),Z5615,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2713 49),(R Z6555 u110 110),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3500,(R (R Z7359 u83 83) u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z88,Z3722,(R (R Z7627 u110 110) u116 116),Z88⟩,⟨(R u6 Z1096 6),(R (R Z5032 u48 48) u112 112),(R u6 Z1096 6),(R u6 Z1096 6)⟩,⟨(R Z2001 u40 40),(R (R Z5869 u48 48) u112 112),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2958 113),(R (R Z6745 u68 68) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z353,Z3883,(R Z7711 u122 122),Z353⟩,⟨Z1383,(R (R Z5183 u48 48) u112 112),Z1383,Z1383⟩,⟨Z2237,(R Z6157 u116 116),Z2237,Z2237⟩,⟨(R u127 Z3166 127),(R Z6854 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4560,(R (R Z7849 u110 110) u116 116),(R u79 Z555 79)⟩,⟨Z1536,(R (R Z5469 u48 48) u112 112),Z1536,Z1536⟩,⟨(R u113 Z2526 113),(R Z6446 u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3321,(R Z7142 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R (R Z723 u70 70) u110 110),Z4859,(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨Z1812,Z5671,Z1812,Z1812⟩,⟨Z2757,(R Z6588 u110 110),Z2757,Z2757⟩,⟨Z3543,(R (R Z7397 u83 83) u122 122),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z156,Z3765,(R Z7646 u92 92),Z156⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5087 u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u104 Z2069 104),(R (R Z5967 u68 68) u83 83),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u63 Z3031 63),(R Z6784 u68 68),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4040,Z7736,(R u65 Z437 65)⟩,⟨(R Z1416 u20 20),(R Z5339 u86 86),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2277,(R Z6252 u83 83),Z2277,Z2277⟩,⟨Z3201,(R (R Z6881 u68 68) u116 116),Z3201,Z3201⟩⟩,⟨⟨Z590,(R (R Z4709 u48 48) u112 112),Z590,Z590⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5521,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2549 49),(R (R Z6484 u92 92) u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3376,(R (R Z7171 u116 116) u122 122),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z750 79),Z4907,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1840 u40 40),(R (R Z5743 u48 48) u112 112),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2796,Z6623,Z2796,Z2796⟩,⟨Z3591,Z7439,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3816,(R (R Z7666 u92 92) u122 122),(R u65 Z239 65)⟩,⟨Z1268,(R (R Z5123 u48 48) u112 112),Z1268,Z1268⟩,⟨(R u106 Z2110 106),(R Z6010 u68 68),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3085,(R (R Z6817 u68 68) u122 122),Z3085,Z3085⟩⟩,⟨⟨(R Z482 u42 42),(R Z4264 u86 86),(R (R Z7763 u110 110) u116 116),(R Z482 u42 42)⟩,⟨Z1491,(R Z5364 u86 86),Z1491,Z1491⟩,⟨Z2341,Z6311,Z2341,Z2341⟩,⟨(R u127 Z3248 127),(R Z7081 u122 122),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4757,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5562 u48 48) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2653,(R Z6519 u110 110),Z2653,Z2653⟩,⟨Z3432,(R (R Z7338 u83 83) u92 92),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z787 79),(R Z4950 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1900,(R (R Z5784 u48 48) u112 112),Z1900,Z1900⟩,⟨(R u127 Z2846 127),(R Z6676 u110 110),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3639,(R Z7568 u92 92),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,(R (R Z7575 u92 92) u116 116),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4966,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1911,Z5791,Z1911,Z1911⟩,⟨Z2855,Z6684,Z2855,Z2855⟩⟩,⟨⟨(R u6 Z259 6),Z3828,(R (R Z7677 u92 92) u122 122),(R u6 Z259 6)⟩,⟨(R Z1286 u81 81),Z5128,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2125,(R (R Z6018 u68 68) u116 116),Z2125,Z2125⟩,⟨Z3091,(R (R Z6823 u68 68) u92 92),Z3091,Z3091⟩⟩,⟨⟨(R u106 Z489 106),(R (R (R Z4297 u48 48) u86 86) u112 112),(R Z7773 u116 116),(R u106 Z489 106)⟩,⟨Z1499,(R Z5376 u86 86),Z1499,Z1499⟩,⟨Z2347,Z6328,Z2347,Z2347⟩,⟨(R u127 Z3253 127),(R Z7104 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4785 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5583 u48 48) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2664,(R Z6530 u122 122),Z2664,Z2664⟩,⟨Z3441,(R Z7343 u83 83),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3686,(R Z7604 u122 122),(R (R u65 Z34 65) u81 81)⟩,⟨Z1063,Z5001,Z1063,Z1063⟩,⟨(R u6 Z1942 6),(R (R Z5832 u48 48) u112 112),(R u6 Z1942 6),(R u6 Z1942 6)⟩,⟨Z2912,(R (R Z6708 u116 116) u122 122),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z320 15),Z3864,Z7695,(R u15 Z320 15)⟩,⟨(R u82 Z1322 82),(R (R Z5153 u48 48) u112 112),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2217,Z6130,Z2217,Z2217⟩,⟨(R u63 Z3136 63),(R Z6840 u68 68),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4432,(R Z7834 u116 116),(R u15 Z518 15)⟩,⟨Z1515,(R Z5417 u86 86),Z1515,Z1515⟩,⟨(R u49 Z2509 49),Z6419,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3291 127),Z7122,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u6 Z689 6),Z4827,(R u6 Z689 6),(R u6 Z689 6)⟩,⟨Z1786,(R (R Z5647 u48 48) u112 112),Z1786,Z1786⟩,⟨(R u113 Z2731 113),Z6563,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3517,(R (R Z7376 u83 83) u122 122),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3730,(R Z7633 u92 92),(R u1 Z100 1)⟩,⟨(R Z1153 u24 24),(R (R Z5053 u48 48) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 Z2009 104),(R Z5890 u83 83),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2986 u42 42),(R (R Z6768 u68 68) u83 83),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3980,(R Z7723 u110 110),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1395,Z5191,Z1395,Z1395⟩,⟨Z2250,Z6164,Z2250,Z2250⟩,⟨Z3185,(R (R Z6870 u68 68) u110 110),Z3185,Z3185⟩⟩,⟨⟨Z567,(R (R Z4608 u48 48) u112 112),Z567,Z567⟩,⟨(R Z1547 u86 86),(R (R Z5484 u48 48) u112 112),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u113 Z2532 113),(R Z6454 u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3326,(R Z7151 u122 122),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4879 u48 48) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1818,(R (R Z5704 u48 48) u112 112),Z1818,Z1818⟩,⟨Z2771,(R Z6599 u122 122),Z2771,Z2771⟩,⟨Z3561,(R Z7422 u122 122),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3774,(R (R Z7651 u92 92) u122 122),(R Z165 u20 20)⟩,⟨Z1238,Z5096,Z1238,Z1238⟩,⟨(R (R u104 Z2080 104) u112 112),(R Z5980 u68 68),(R (R u104 Z2080 104) u112 112),(R (R u104 Z2080 104) u112 112)⟩,⟨(R u127 Z3051 127),(R Z6791 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4132,Z7743,(R u65 Z449 65)⟩,⟨Z1464,(R Z5346 u86 86),Z1464,Z1464⟩,⟨(R Z2293 u112 112),(R Z6272 u83 83),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R (R Z3226 u110 110) u122 122),(R Z7057 u83 83),(R (R Z3226 u110 110) u122 122),(R (R Z3226 u110 110) u122 122)⟩⟩,⟨⟨(R Z613 u68 68),Z4728,(R Z613 u68 68),(R Z613 u68 68)⟩,⟨(R Z1628 u24 24),Z5533,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2595 49),(R (R Z6491 u92 92) u122 122),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3394,(R Z7298 u83 83),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z755 79),Z4918,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1868 u68 68) u116 116),Z5752,(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R Z2805 u86 86),Z6656,(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3614,(R Z7450 u116 116),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3653,(R Z7585 u116 116),(R u1 Z15 1)⟩,⟨(R u84 (R u82 Z905 82) 84),(R (R Z4975 u48 48) u112 112),(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨Z1919,(R (R Z5803 u48 48) u112 112),Z1919,Z1919⟩,⟨(R Z2880 u40 40),(R (R Z6690 u110 110) u116 116),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u6 Z267 6),Z3832,(R (R Z7681 u92 92) u122 122),(R u6 Z267 6)⟩,⟨Z1292,Z5136,Z1292,Z1292⟩,⟨(R u106 Z2171 106),(R Z6023 u68 68),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3096,(R (R Z6827 u68 68) u92 92),Z3096,Z3096⟩⟩,⟨⟨Z497,Z4320,(R (R Z7791 u110 110) u116 116),Z497⟩,⟨Z1503,(R Z5380 u86 86),Z1503,Z1503⟩,⟨Z2368,(R Z6336 u110 110),Z2368,Z2368⟩,⟨(R u127 Z3257 127),(R Z7108 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4791 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1735,Z5598,Z1735,Z1735⟩,⟨(R Z2671 u20 20),Z6539,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3460,(R (R Z7349 u83 83) u110 110),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3701,(R Z7619 u110 110),(R u1 Z39 1)⟩,⟨(R (R Z1071 u81 81) u86 86),Z5009,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u104 Z1953 104),Z5855,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u49 Z2930 49),(R Z6735 u68 68),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3875,(R Z7701 u110 110),(R u79 Z335 79)⟩,⟨Z1343,Z5159,Z1343,Z1343⟩,⟨Z2224,Z6139,Z2224,Z2224⟩,⟨(R u127 Z3152 127),(R Z6846 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4468,(R Z7842 u122 122),(R u15 Z531 15)⟩,⟨Z1519,Z5430,Z1519,Z1519⟩,⟨(R u49 Z2515 49),Z6432,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3297 127),Z7126,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z703,Z4843,Z703,Z703⟩,⟨Z1791,Z5652,Z1791,Z1791⟩,⟨(R u113 Z2739 113),(R Z6568 u122 122),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3530,(R Z7390 u83 83),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3741,(R Z7638 u92 92),(R u65 Z127 65)⟩,⟨(R Z1181 u83 83),(R Z5075 u86 86),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R u104 Z2057 104),Z5934,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R Z2990 u42 42),(R (R (R Z6776 u68 68) u83 83) u116 116),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u1 Z414 1),Z4004,(R (R Z7727 u110 110) u116 116),(R u1 Z414 1)⟩,⟨Z1401,(R Z5327 u86 86),Z1401,Z1401⟩,⟨(R (R Z2263 u42 42) u48 48),(R Z6234 u83 83),(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨Z3191,(R (R Z6874 u68 68) u110 110),Z3191,Z3191⟩⟩,⟨⟨Z580,(R (R Z4636 u48 48) u112 112),Z580,Z580⟩,⟨(R Z1552 u86 86),(R (R Z5505 u48 48) u112 112),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6474 u92 92),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3352,(R Z7164 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4898 u48 48) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1826,Z5716,Z1826,Z1826⟩,⟨Z2777,Z6611,Z2777,Z2777⟩,⟨Z3575,(R Z7428 u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z201 1) 6),Z3797,(R Z7658 u92 92),(R u6 (R u1 Z201 1) 6)⟩,⟨Z1257,Z5104,Z1257,Z1257⟩,⟨Z2096,(R Z5986 u68 68),Z2096,Z2096⟩,⟨(R u127 Z3062 127),(R Z6808 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z459,Z4160,(R Z7747 u122 122),Z459⟩,⟨Z1471,(R Z5352 u86 86),Z1471,Z1471⟩,⟨Z2303,(R Z6286 u83 83),Z2303,Z2303⟩,⟨(R u63 Z3232 63),(R (R Z7064 u83 83) u110 110),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z617 u68 68) u92 92),Z4740,(R (R Z617 u68 68) u92 92),(R (R Z617 u68 68) u92 92)⟩,⟨(R u88 Z1646 88),Z5541,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2607 49),Z6496,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3403,(R Z7330 u83 83),Z3403,Z3403⟩⟩,⟨⟨(R u15 Z760 15),(R Z4938 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1885,Z5760,Z1885,Z1885⟩,⟨(R u63 Z2814 63),(R Z6664 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3618,Z7481,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,Z7589,(R u65 Z21 65)⟩,⟨(R Z940 u20 20),Z4980,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1924,(R (R Z5811 u48 48) u112 112),Z1924,Z1924⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6696 u110 110),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u6 Z271 6),Z3845,(R (R Z7685 u92 92) u116 116),(R u6 Z271 6)⟩,⟨Z1300,Z5140,Z1300,Z1300⟩,⟨(R (R u106 Z2186 106) u122 122),(R (R Z6028 u68 68) u122 122),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R (R (R Z3121 u92 92) u116 116) u122 122),(R Z6831 u68 68),(R (R (R Z3121 u92 92) u116 116) u122 122),(R (R (R Z3121 u92 92) u116 116) u122 122)⟩⟩,⟨⟨Z502,(R (R Z4356 u48 48) u112 112),(R Z7808 u110 110),Z502⟩,⟨Z1507,(R Z5389 u86 86),Z1507,Z1507⟩,⟨(R (R Z2374 u42 42) u48 48),Z6342,(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,⟨(R u127 Z3263 127),(R Z7113 u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u6 Z676 6),Z4807,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨(R u106 Z1752 106),Z5606,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2706 49),Z6548,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3465,(R Z7354 u83 83),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3716,(R Z7624 u116 116),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u6 Z1084 6),Z5019,(R u6 Z1084 6),(R u6 Z1084 6)⟩,⟨Z1977,(R (R Z5863 u48 48) u112 112),Z1977,Z1977⟩,⟨(R u113 Z2953 113),(R Z6739 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3879,(R Z7708 u110 110),(R u79 Z344 79)⟩,⟨Z1356,(R (R Z5168 u48 48) u112 112),Z1356,Z1356⟩,⟨Z2231,Z6152,Z2231,Z2231⟩,⟨(R u127 Z3163 127),(R Z6851 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4500 u48 48) u112 112),(R Z7846 u116 116),(R u79 Z545 79)⟩,⟨Z1530,Z5443,Z1530,Z1530⟩,⟨(R u49 Z2522 49),Z6442,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3318,(R Z7134 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R Z720 u110 110),Z4856,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1800,Z5662,Z1800,Z1800⟩,⟨Z2750,Z6580,Z2750,Z2750⟩,⟨Z3539,(R (R (R Z7394 u83 83) u110 110) u122 122),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z148,Z3747,(R (R Z7642 u92 92) u122 122),Z148⟩,⟨(R u88 Z1218 88),(R Z5079 u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u104 Z2063 104),(R Z5958 u68 68),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u63 Z3024 63),(R (R Z6781 u68 68) u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4032,(R (R Z7731 u116 116) u122 122),(R u1 Z426 1)⟩,⟨Z1410,(R Z5331 u86 86),Z1410,Z1410⟩,⟨(R u106 Z2271 106),(R (R Z6246 u83 83) u92 92),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3197,(R (R (R Z6878 u68 68) u110 110) u116 116),Z3197,Z3197⟩⟩,⟨⟨Z587,Z4684,Z587,Z587⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5517 u48 48) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2544 49),(R (R Z6479 u92 92) u110 110),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3359,(R Z7168 u110 110),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z747 79),Z4902,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1833,Z5724,Z1833,Z1833⟩,⟨Z2787,(R Z6619 u116 116),Z2787,Z2787⟩,⟨Z3586,(R Z7432 u92 92),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3811,(R (R Z7663 u92 92) u110 110),(R u65 Z232 65)⟩,⟨Z1264,Z5112,Z1264,Z1264⟩,⟨(R Z2105 u42 42),(R Z5996 u68 68),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3073,(R (R Z6814 u68 68) u110 110),Z3073,Z3073⟩⟩,⟨⟨Z471,(R (R Z4176 u48 48) u112 112),(R Z7760 u116 116),Z471⟩,⟨Z1481,(R Z5361 u86 86),Z1481,Z1481⟩,⟨Z2315,(R Z6302 u92 92),Z2315,Z2315⟩,⟨(R u63 Z3238 63),Z7069,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4749,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1659,(R (R Z5555 u48 48) u112 112),Z1659,Z1659⟩,⟨(R u113 Z2634 113),Z6512,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3417,(R (R Z7334 u83 83) u92 92),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z766 15),(R Z4942 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1896,Z5777,Z1896,Z1896⟩,⟨(R u63 Z2826 63),(R Z6672 u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3633,(R (R Z7487 u116 116) u122 122),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3670,Z7595,(R u65 Z27 65)⟩,⟨Z1027,Z4988,Z1027,Z1027⟩,⟨Z1932,Z5816,Z1932,Z1932⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6703 u116 116),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u15 Z308 15),Z3858,Z7689,(R u15 Z308 15)⟩,⟨(R Z1310 u18 18),Z5146,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2191,Z6120,Z2191,Z2191⟩,⟨(R u63 Z3125 63),(R (R Z6836 u68 68) u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z506,(R (R Z4405 u48 48) u112 112),(R (R Z7812 u110 110) u116 116),Z506⟩,⟨Z1511,(R (R (R Z5412 u48 48) u86 86) u112 112),Z1511,Z1511⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6404 u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3268 63),(R (R Z7117 u92 92) u122 122),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u6 Z682 6),Z4816,(R u6 Z682 6),(R u6 Z682 6)⟩,⟨Z1761,(R (R Z5621 u48 48) u112 112),Z1761,Z1761⟩,⟨(R u49 Z2717 49),(R Z6556 u110 110),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3501,(R Z7360 u83 83),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3724,(R (R Z7629 u110 110) u122 122),(R u1 Z89 1)⟩,⟨(R (R Z1098 u18 18) u24 24),(R (R Z5043 u48 48) u112 112),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R Z2002 u40 40),(R (R Z5870 u48 48) u112 112),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2961 u122 122),(R Z6746 u68 68),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u6 Z354 6),Z3884,(R Z7719 u110 110),(R u6 Z354 6)⟩,⟨(R (R Z1388 u83 83) u92 92),(R (R Z5187 u48 48) u112 112),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2238,(R Z6158 u116 116),Z2238,Z2238⟩,⟨Z3175,(R (R Z6855 u68 68) u122 122),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z556 79),Z4568,(R (R (R Z7850 u110 110) u116 116) u122 122),(R u79 Z556 79)⟩,⟨Z1538,Z5473,Z1538,Z1538⟩,⟨(R u113 Z2527 113),(R Z6447 u122 122),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3322,Z7143,Z3322,Z3322⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4864 u48 48) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1813,(R (R Z5676 u48 48) u112 112),Z1813,Z1813⟩,⟨Z2764,(R Z6591 u116 116),Z2764,Z2764⟩,⟨Z3553,(R Z7411 u92 92),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z159,Z3767,(R Z7647 u92 92),Z159⟩,⟨(R u88 Z1228 88),Z5088,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u104 Z2072 104),(R (R Z5968 u68 68) u83 83),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u63 Z3037 63),(R Z6787 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4059 u86 86),(R Z7737 u110 110),(R u65 Z440 65)⟩,⟨(R Z1418 u20 20),(R Z5340 u86 86),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u106 Z2282 106),(R Z6255 u83 83),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3212,(R (R (R Z6882 u68 68) u116 116) u122 122),Z3212,Z3212⟩⟩,⟨⟨Z591,(R (R Z4711 u48 48) u112 112),Z591,Z591⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5522,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2573 113),(R Z6486 u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3378,(R Z7172 u122 122),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z751 79),Z4908,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z1845 104),(R (R Z5747 u48 48) u112 112),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2801 u86 86),Z6624,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3593,(R Z7441 u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z244 u70 70),Z3817,(R Z7673 u92 92),(R Z244 u70 70)⟩,⟨Z1274,Z5124,Z1274,Z1274⟩,⟨(R u106 Z2112 106),(R Z6011 u68 68),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3086,(R (R Z6818 u68 68) u92 92),Z3086,Z3086⟩⟩,⟨⟨(R Z483 u42 42),(R Z4268 u86 86),(R Z7764 u110 110),(R Z483 u42 42)⟩,⟨Z1494,(R (R (R Z5369 u48 48) u86 86) u112 112),Z1494,Z1494⟩,⟨(R Z2342 u110 110),Z6312,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3249 127),(R Z7095 u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z643,Z4758,Z643,Z643⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5573 u48 48) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2655,(R Z6521 u116 116),Z2655,Z2655⟩,⟨Z3434,(R (R (R Z7339 u83 83) u92 92) u110 110),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z789 79),(R Z4951 u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1901,(R (R Z5785 u48 48) u112 112),Z1901,Z1901⟩,⟨(R u127 Z2847 127),(R Z6678 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3641,(R Z7570 u92 92),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3649,(R Z7576 u92 92),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4968,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1912,(R (R Z5792 u48 48) u112 112),Z1912,Z1912⟩,⟨Z2859,(R Z6686 u122 122),Z2859,Z2859⟩⟩,⟨⟨(R u6 Z261 6),Z3829,(R (R Z7678 u92 92) u110 110),(R u6 Z261 6)⟩,⟨(R Z1287 u81 81),Z5129,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2135,(R (R Z6019 u68 68) u116 116),Z2135,Z2135⟩,⟨Z3092,(R (R Z6824 u68 68) u92 92),Z3092,Z3092⟩⟩,⟨⟨Z491,(R (R (R Z4299 u48 48) u86 86) u112 112),(R Z7787 u110 110),Z491⟩,⟨Z1500,(R Z5377 u86 86),Z1500,Z1500⟩,⟨Z2356,Z6330,Z2356,Z2356⟩,⟨(R u127 Z3254 127),Z7105,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4786 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1712,Z5585,Z1712,Z1712⟩,⟨Z2668,(R Z6531 u122 122),Z2668,Z2668⟩,⟨Z3455,(R Z7344 u83 83),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z35,Z3688,(R Z7608 u110 110),Z35⟩,⟨Z1064,Z5002,Z1064,Z1064⟩,⟨(R u6 Z1943 6),(R (R Z5833 u48 48) u112 112),(R u6 Z1943 6),(R u6 Z1943 6)⟩,⟨(R u49 Z2920 49),(R Z6710 u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3866,(R Z7696 u122 122),(R u79 Z328 79)⟩,⟨(R u82 Z1331 82),Z5155,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨Z2218,Z6131,Z2218,Z2218⟩,⟨(R u63 Z3138 63),(R Z6843 u68 68),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4448,(R Z7836 u122 122),(R u15 Z519 15)⟩,⟨Z1516,Z5421,Z1516,Z1516⟩,⟨(R u49 Z2510 49),Z6420,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3292 127),Z7123,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z690,(R (R Z4834 u48 48) u112 112),Z690,Z690⟩,⟨Z1787,(R (R Z5648 u48 48) u112 112),Z1787,Z1787⟩,⟨(R u113 Z2732 113),Z6564,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3521,(R (R Z7384 u83 83) u110 110),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3735,(R Z7634 u92 92),(R u1 Z101 1)⟩,⟨(R Z1154 u24 24),Z5054,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 Z2010 104),Z5914,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2987,(R (R Z6769 u68 68) u83 83),Z2987,Z2987⟩⟩,⟨⟨Z406,(R Z3988 u86 86),(R Z7724 u116 116),Z406⟩,⟨Z1397,Z5192,Z1397,Z1397⟩,⟨Z2251,(R Z6165 u122 122),Z2251,Z2251⟩,⟨Z3186,(R (R Z6871 u68 68) u116 116),Z3186,Z3186⟩⟩,⟨⟨Z573,Z4617,Z573,Z573⟩,⟨(R Z1548 u86 86),(R (R Z5495 u48 48) u112 112),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u113 Z2534 113),(R Z6455 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3327,(R Z7160 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z735 15),Z4881,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1820,Z5707,Z1820,Z1820⟩,⟨Z2773,Z6607,Z2773,Z2773⟩,⟨Z3563,(R Z7423 u92 92),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z194,Z3793,(R Z7655 u92 92),Z194⟩,⟨Z1241,(R (R Z5098 u48 48) u112 112),Z1241,Z1241⟩,⟨(R (R u104 Z2081 104) u112 112),(R (R Z5981 u68 68) u92 92),(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R u127 Z3056 127),(R (R Z6792 u68 68) u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4140,(R Z7744 u110 110),(R u65 Z450 65)⟩,⟨Z1465,(R (R (R Z5348 u48 48) u86 86) u112 112),Z1465,Z1465⟩,⟨Z2295,(R Z6276 u83 83),Z2295,Z2295⟩,⟨(R Z3227 u110 110),(R Z7058 u83 83),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R Z614 u92 92),Z4731,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1629,(R (R Z5538 u48 48) u112 112),Z1629,Z1629⟩,⟨(R u49 Z2596 49),(R (R Z6492 u92 92) u122 122),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3395,(R (R Z7306 u83 83) u122 122),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z757 79),Z4919,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1871,Z5756,Z1871,Z1871⟩,⟨Z2806,(R Z6659 u110 110),Z2806,Z2806⟩,⟨Z3615,(R Z7452 u122 122),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3654,Z7586,(R u1 Z18 1)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),Z4976,(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨Z1920,Z5805,Z1920,Z1920⟩,⟨(R Z2881 u24 24),(R (R Z6691 u110 110) u116 116),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u6 Z268 6),Z3837,(R (R (R Z7682 u92 92) u110 110) u116 116),(R u6 Z268 6)⟩,⟨Z1294,Z5137,Z1294,Z1294⟩,⟨(R u106 Z2177 106),(R Z6024 u68 68),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R Z3118 u116 116) u122 122),(R (R (R Z6828 u68 68) u92 92) u122 122),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u106 Z498 106),Z4324,(R Z7792 u110 110),(R u106 Z498 106)⟩,⟨Z1504,(R Z5381 u86 86),Z1504,Z1504⟩,⟨(R (R Z2369 u42 42) u48 48),(R Z6338 u116 116),(R (R Z2369 u42 42) u48 48),(R (R Z2369 u42 42) u48 48)⟩,⟨(R u127 Z3258 127),(R Z7109 u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4795 u48 48) u86 86) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1736 u42 42),Z5599,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2672 u20 20),Z6540,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3462,(R (R Z7350 u83 83) u116 116),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3703,(R Z7620 u116 116),(R u6 (R u1 Z40 1) 6)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5010,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z1956,(R (R Z5857 u48 48) u112 112),Z1956,Z1956⟩,⟨(R u49 Z2932 49),(R (R Z6736 u68 68) u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3876,(R Z7702 u116 116),(R u79 Z340 79)⟩,⟨Z1349,(R (R Z5161 u48 48) u112 112),Z1349,Z1349⟩,⟨Z2225,Z6140,Z2225,Z2225⟩,⟨(R u127 Z3153 127),(R (R Z6847 u68 68) u122 122),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4476,(R (R Z7843 u110 110) u116 116),(R u79 Z539 79)⟩,⟨Z1520,Z5431,Z1520,Z1520⟩,⟨(R u49 Z2518 49),(R Z6435 u110 110),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3299 127),(R Z7127 u122 122),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z709,(R (R Z4845 u48 48) u112 112),Z709,Z709⟩,⟨Z1796,Z5654,Z1796,Z1796⟩,⟨(R u113 Z2743 113),Z6571,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3531,(R (R Z7391 u83 83) u122 122),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3742,(R (R Z7639 u92 92) u110 110),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5076 u86 86),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u104 Z2059 104),Z5935,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R Z2991 u42 42),(R (R Z6777 u68 68) u83 83),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u1 Z415 1),Z4012,(R Z7728 u110 110),(R u1 Z415 1)⟩,⟨Z1404,(R Z5328 u86 86),Z1404,Z1404⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6236 u83 83),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3194,(R (R Z6875 u68 68) u116 116),Z3194,Z3194⟩⟩,⟨⟨Z581,Z4640,Z581,Z581⟩,⟨Z1553,Z5510,Z1553,Z1553⟩,⟨Z2541,(R Z6475 u92 92),Z2541,Z2541⟩,⟨Z3353,Z7165,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4899 u48 48) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1827,(R (R Z5721 u48 48) u112 112),Z1827,Z1827⟩,⟨Z2778,Z6612,Z2778,Z2778⟩,⟨Z3579,(R Z7429 u92 92),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3799,(R (R Z7659 u92 92) u122 122),(R u1 Z206 1)⟩,⟨Z1259,Z5105,Z1259,Z1259⟩,⟨Z2099,(R Z5990 u68 68),Z2099,Z2099⟩,⟨(R u127 Z3063 127),(R Z6809 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z460,Z4169,(R Z7755 u110 110),Z460⟩,⟨Z1478,(R Z5353 u86 86),Z1478,Z1478⟩,⟨Z2304,(R Z6288 u83 83),Z2304,Z2304⟩,⟨(R u63 Z3233 63),(R (R Z7065 u83 83) u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z618,Z4741,Z618,Z618⟩,⟨(R u88 Z1647 88),(R (R Z5547 u48 48) u112 112),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2609 49),Z6502,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3412,(R (R Z7331 u83 83) u122 122),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z761 15),(R Z4939 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1892,Z5763,Z1892,Z1892⟩,⟨(R u63 Z2815 63),Z6667,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3619,(R Z7482 u122 122),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3665,Z7592,(R u65 Z23 65)⟩,⟨(R Z941 u20 20),Z4981,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1929,(R (R Z5812 u48 48) u112 112),Z1929,Z1929⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6699 u110 110) u122 122),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u6 Z272 6),Z3847,(R (R (R Z7686 u92 92) u116 116) u122 122),(R u6 Z272 6)⟩,⟨Z1301,Z5142,Z1301,Z1301⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z6106 u83 83),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z6833 u68 68),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u106 Z503 106),Z4360,(R Z7809 u116 116),(R u106 Z503 106)⟩,⟨Z1508,(R (R (R Z5393 u48 48) u86 86) u112 112),Z1508,Z1508⟩,⟨Z2401,Z6344,Z2401,Z2401⟩,⟨Z3264,(R (R Z7114 u92 92) u110 110),Z3264,Z3264⟩⟩,⟨⟨Z678,(R (R Z4809 u48 48) u112 112),Z678,Z678⟩,⟨(R u106 Z1753 106),Z5607,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2707 49),Z6551,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3467,(R Z7357 u83 83),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3718,Z7625,(R u65 Z70 65)⟩,⟨Z1085,(R (R Z5025 u48 48) u112 112),Z1085,Z1085⟩,⟨Z1989,(R (R Z5864 u48 48) u112 112),Z1989,Z1989⟩,⟨(R u113 Z2955 113),(R Z6742 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3880,(R Z7709 u116 116),(R u79 Z346 79)⟩,⟨Z1364,Z5171,Z1364,Z1364⟩,⟨Z2235,(R Z6155 u110 110),Z2235,Z2235⟩,⟨(R u127 Z3164 127),(R (R Z6852 u68 68) u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4504,(R (R Z7847 u116 116) u122 122),(R u79 Z550 79)⟩,⟨Z1532,(R (R Z5450 u48 48) u112 112),Z1532,Z1532⟩,⟨(R u49 Z2524 49),Z6444,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3319,Z7135,Z3319,Z3319⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),Z4857,(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨Z1808,Z5666,Z1808,Z1808⟩,⟨Z2753,Z6583,Z2753,Z2753⟩,⟨Z3540,(R (R Z7395 u83 83) u116 116),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z150,Z3756,(R Z7643 u92 92),Z150⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R (R Z5084 u48 48) u86 86) u112 112),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u104 Z2066 104),(R Z5960 u68 68),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u63 Z3025 63),(R Z6782 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z429,(R (R Z4033 u48 48) u112 112),(R Z7732 u122 122),Z429⟩,⟨Z1413,(R (R (R Z5336 u48 48) u86 86) u112 112),Z1413,Z1413⟩,⟨(R u106 Z2272 106),(R (R Z6248 u83 83) u92 92),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3199,(R (R Z6879 u68 68) u110 110),Z3199,Z3199⟩⟩,⟨⟨Z588,(R (R Z4696 u48 48) u112 112),Z588,Z588⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5519,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2546 49),(R (R Z6480 u92 92) u110 110),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3372,(R (R Z7169 u110 110) u122 122),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z748 79),Z4903,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1834,(R (R Z5728 u48 48) u112 112),Z1834,Z1834⟩,⟨Z2790,(R Z6620 u116 116),Z2790,Z2790⟩,⟨Z3587,(R (R Z7433 u92 92) u122 122),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3813,(R (R Z7664 u92 92) u116 116),(R u65 Z237 65)⟩,⟨Z1265,Z5114,Z1265,Z1265⟩,⟨(R Z2107 u42 42),(R Z6000 u68 68),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3082,(R (R Z6815 u68 68) u116 116),Z3082,Z3082⟩⟩,⟨⟨Z480,(R Z4256 u86 86),Z7761,Z480⟩,⟨Z1482,(R Z5362 u86 86),Z1482,Z1482⟩,⟨Z2318,(R Z6304 u92 92),Z2318,Z2318⟩,⟨(R u63 Z3241 63),(R Z7070 u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4750,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5556,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2645 u83 83) u116 116),Z6514,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3418,(R (R Z7335 u83 83) u92 92),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z785 79),(R (R (R Z4948 u48 48) u86 86) u112 112),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1897,(R (R Z5779 u48 48) u112 112),Z1897,Z1897⟩,⟨(R u127 Z2834 127),(R Z6674 u110 110),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3635,(R Z7488 u122 122),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3680,(R Z7596 u122 122),(R u65 Z28 65)⟩,⟨Z1038,Z4989,Z1038,Z1038⟩,⟨(R u6 Z1933 6),(R (R Z5824 u48 48) u112 112),(R u6 Z1933 6),(R u6 Z1933 6)⟩,⟨(R u88 Z2900 88),(R Z6704 u116 116),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z309 15),Z3860,Z7692,(R u15 Z309 15)⟩,⟨(R Z1314 u18 18),Z5147,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2210,(R Z6121 u92 92),Z2210,Z2210⟩,⟨(R u63 Z3126 63),(R Z6837 u68 68),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z512,(R (R Z4407 u48 48) u112 112),(R Z7813 u110 110),Z512⟩,⟨Z1512,(R (R (R Z5413 u48 48) u86 86) u112 112),Z1512,Z1512⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6406,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3269 63),Z7118,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z684,Z4817,Z684,Z684⟩,⟨Z1765,Z5623,Z1765,Z1765⟩,⟨(R u49 Z2718 49),(R Z6558 u116 116),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3503,(R (R Z7361 u83 83) u122 122),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3725,(R Z7630 u116 116),(R u1 Z90 1)⟩,⟨Z1129,(R (R Z5047 u48 48) u112 112),Z1129,Z1129⟩,⟨(R u104 Z2004 104),(R (R Z5871 u48 48) u112 112),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2966,(R (R Z6747 u68 68) u122 122),Z2966,Z2966⟩⟩,⟨⟨(R u6 Z364 6),Z3885,(R Z7720 u116 116),(R u6 Z364 6)⟩,⟨(R (R Z1389 u83 83) u92 92),(R (R Z5188 u48 48) u112 112),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2240,(R Z6160 u116 116),Z2240,Z2240⟩,⟨Z3177,(R Z6857 u68 68),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z557 79),Z4572,(R (R Z7851 u110 110) u122 122),(R u79 Z557 79)⟩,⟨Z1539,(R (R Z5477 u48 48) u112 112),Z1539,Z1539⟩,⟨(R u113 Z2528 113),(R Z6448 u122 122),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3323,(R Z7144 u122 122),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z727 15),Z4866,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1814,Z5679,Z1814,Z1814⟩,⟨Z2767,(R Z6592 u116 116),Z2767,Z2767⟩,⟨Z3557,Z7413,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3769,(R (R Z7648 u92 92) u110 110),(R Z162 u20 20)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5089,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R (R u104 Z2077 104) u112 112),(R Z5970 u68 68),(R (R u104 Z2077 104) u112 112),(R (R u104 Z2077 104) u112 112)⟩,⟨(R u127 Z3045 127),(R Z6788 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4084,(R Z7738 u116 116),(R u65 Z441 65)⟩,⟨(R Z1420 u20 20),(R Z5341 u86 86),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u106 Z2283 106),(R Z6256 u83 83),(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3218,(R (R Z6883 u68 68) u122 122),Z3218,Z3218⟩⟩,⟨⟨Z595,(R (R Z4712 u48 48) u112 112),Z595,Z595⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5528 u48 48) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z6488 u92 92),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3380,(R (R Z7295 u83 83) u92 92),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z752 79),Z4910,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1846,(R (R Z5748 u48 48) u112 112),Z1846,Z1846⟩,⟨(R Z2802 u86 86),(R Z6627 u122 122),(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3595,(R Z7443 u122 122),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u6 Z249 6),Z3823,(R (R Z7674 u92 92) u110 110),(R u6 Z249 6)⟩,⟨(R Z1282 u81 81),Z5125,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u106 Z2113 106),(R Z6012 u68 68),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3087,(R (R Z6819 u68 68) u92 92),Z3087,Z3087⟩⟩,⟨⟨(R Z484 u42 42),(R Z4276 u86 86),(R Z7766 u116 116),(R Z484 u42 42)⟩,⟨Z1495,(R Z5371 u86 86),Z1495,Z1495⟩,⟨(R Z2343 u110 110),Z6315,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3250 127),Z7096,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4764 u48 48) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5577 u48 48) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2658,(R Z6522 u116 116),Z2658,Z2658⟩,⟨Z3436,(R (R (R Z7340 u83 83) u92 92) u116 116),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z790 79),Z4953,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1905,Z5786,Z1905,Z1905⟩,⟨(R u127 Z2849 127),(R Z6680 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3642,(R Z7572 u92 92),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3651,(R (R Z7577 u92 92) u122 122),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4969,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1917,Z5793,Z1917,Z1917⟩,⟨Z2860,(R Z6687 u122 122),Z2860,Z2860⟩⟩,⟨⟨(R u6 Z262 6),Z3830,(R (R Z7679 u92 92) u116 116),(R u6 Z262 6)⟩,⟨Z1288,Z5132,Z1288,Z1288⟩,⟨(R u106 Z2164 106),(R (R Z6020 u68 68) u116 116),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3093,(R (R (R Z6825 u68 68) u92 92) u110 110),Z3093,Z3093⟩⟩,⟨⟨(R u106 Z492 106),(R (R (R Z4300 u48 48) u86 86) u112 112),(R Z7788 u116 116),(R u106 Z492 106)⟩,⟨Z1501,(R (R (R Z5378 u48 48) u86 86) u112 112),Z1501,Z1501⟩,⟨Z2357,Z6331,Z2357,Z2357⟩,⟨(R u127 Z3255 127),(R Z7106 u122 122),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4788 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1733 u42 42),Z5587,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R Z2669 u20 20),Z6535,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3456,(R Z7347 u83 83),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3697,(R Z7609 u116 116),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1065,Z5003,Z1065,Z1065⟩,⟨(R u6 Z1944 6),(R (R Z5834 u48 48) u112 112),(R u6 Z1944 6),(R u6 Z1944 6)⟩,⟨(R u49 Z2921 49),(R Z6711 u122 122),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3868,Z7697,(R u79 Z331 79)⟩,⟨(R (R Z1337 u92 92) u122 122),Z5156,(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨Z2219,Z6132,Z2219,Z2219⟩,⟨(R u63 Z3140 63),(R (R Z6844 u68 68) u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4456 u48 48) u112 112),(R (R Z7837 u110 110) u116 116),(R u15 Z524 15)⟩,⟨Z1517,Z5422,Z1517,Z1517⟩,⟨(R u49 Z2511 49),Z6428,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3294 127),(R Z7124 u110 110),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u6 Z691 6),Z4836,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨Z1788,(R (R Z5649 u48 48) u112 112),Z1788,Z1788⟩,⟨(R u113 Z2733 113),(R Z6566 u122 122),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3524,(R (R Z7387 u83 83) u122 122),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3737,(R Z7635 u92 92),(R u1 Z103 1)⟩,⟨(R u88 Z1158 88),Z5056,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 Z2013 104),Z5922,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R Z2988 u42 42),(R (R Z6771 u68 68) u83 83),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u1 Z408 1),Z3992,Z7725,(R u1 Z408 1)⟩,⟨Z1398,(R Z5314 u86 86),Z1398,Z1398⟩,⟨Z2252,(R Z6167 u122 122),Z2252,Z2252⟩,⟨Z3188,(R Z6872 u68 68),Z3188,Z3188⟩⟩,⟨⟨Z576,Z4628,Z576,Z576⟩,⟨(R Z1550 u86 86),(R (R Z5503 u48 48) u112 112),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2535 113),(R Z6456 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3328,(R Z7162 u122 122),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4890 u48 48) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1821,(R (R Z5713 u48 48) u112 112),Z1821,Z1821⟩,⟨Z2774,Z6608,Z2774,Z2774⟩,⟨Z3566,(R Z7424 u92 92),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z199 1) 6),Z3794,(R (R Z7656 u92 92) u110 110),(R u6 (R u1 Z199 1) 6)⟩,⟨Z1251,Z5102,Z1251,Z1251⟩,⟨(R (R u104 Z2082 104) u112 112),(R (R Z5982 u68 68) u92 92),(R (R u104 Z2082 104) u112 112),(R (R u104 Z2082 104) u112 112)⟩,⟨(R u127 Z3057 127),(R (R Z6806 u68 68) u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4144,(R Z7745 u116 116),(R u65 Z452 65)⟩,⟨Z1468,(R Z5350 u86 86),Z1468,Z1468⟩,⟨Z2300,(R (R Z6280 u83 83) u110 110),Z2300,Z2300⟩,⟨(R (R Z3228 u110 110) u122 122),(R Z7059 u83 83),(R (R Z3228 u110 110) u122 122),(R (R Z3228 u110 110) u122 122)⟩⟩,⟨⟨(R (R Z615 u68 68) u92 92),Z4737,(R (R Z615 u68 68) u92 92),(R (R Z615 u68 68) u92 92)⟩,⟨(R Z1630 u24 24),Z5539,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2597 49),Z6494,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3397,(R (R Z7320 u83 83) u92 92),Z3397,Z3397⟩⟩,⟨⟨Z758,Z4920,Z758,Z758⟩,⟨Z1873,(R (R Z5757 u48 48) u112 112),Z1873,Z1873⟩,⟨(R u63 Z2808 63),(R Z6660 u110 110),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3616,(R Z7458 u116 116),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3660,(R Z7587 u122 122),(R u65 Z19 65)⟩,⟨Z936,Z4977,Z936,Z936⟩,⟨Z1922,(R (R Z5807 u48 48) u112 112),Z1922,Z1922⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6692 u110 110) u116 116),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u6 Z269 6),Z3842,(R (R Z7683 u92 92) u110 110),(R u6 Z269 6)⟩,⟨Z1295,Z5138,Z1295,Z1295⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R Z6026 u68 68) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨(R (R (R Z3119 u92 92) u116 116) u122 122),(R Z6829 u68 68),(R (R (R Z3119 u92 92) u116 116) u122 122),(R (R (R Z3119 u92 92) u116 116) u122 122)⟩⟩,⟨⟨(R u106 Z500 106),Z4332,(R Z7794 u116 116),(R u106 Z500 106)⟩,⟨Z1505,(R (R (R Z5386 u48 48) u86 86) u112 112),Z1505,Z1505⟩,⟨(R (R Z2370 u42 42) u48 48),(R Z6339 u116 116),(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨(R u127 Z3259 127),(R Z7110 u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z669,(R Z4797 u86 86),Z669,Z669⟩,⟨(R Z1737 u42 42),(R (R Z5604 u48 48) u112 112),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2673 u20 20),Z6546,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3463,(R Z7351 u83 83),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3704,(R Z7622 u122 122),(R u6 (R u1 Z42 1) 6)⟩,⟨(R (R Z1074 u81 81) u86 86),Z5011,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u104 Z1962 104),(R (R Z5858 u48 48) u112 112),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2935,(R Z6737 u68 68),Z2935,Z2935⟩⟩,⟨⟨(R u79 Z341 79),Z3877,Z7703,(R u79 Z341 79)⟩,⟨Z1350,Z5162,Z1350,Z1350⟩,⟨Z2229,Z6148,Z2229,Z2229⟩,⟨(R u127 Z3154 127),(R Z6848 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4484,(R Z7844 u110 110),(R u79 Z543 79)⟩,⟨Z1527,Z5432,Z1527,Z1527⟩,⟨(R u49 Z2520 49),(R Z6436 u110 110),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R Z3316 u112 112),Z7128,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R Z718 u70 70),Z4849,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1798,(R (R Z5659 u48 48) u112 112),Z1798,Z1798⟩,⟨(R u113 Z2744 113),Z6572,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3536,(R (R (R Z7392 u83 83) u110 110) u116 116),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3745,(R (R Z7640 u92 92) u116 116),(R (R Z139 u68 68) u83 83)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5077 u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u104 Z2060 104),(R Z5942 u116 116),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨Z3018,(R (R (R Z6778 u68 68) u83 83) u122 122),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z421 1),Z4020,(R (R Z7729 u110 110) u122 122),(R u1 Z421 1)⟩,⟨Z1406,(R Z5329 u86 86),Z1406,Z1406⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z6242 u83 83),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3195,(R Z6876 u68 68),Z3195,Z3195⟩⟩,⟨⟨Z582,Z4648,Z582,Z582⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5511,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2542 49),(R Z6476 u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3355,(R Z7166 u122 122),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4900 u48 48) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1828,Z5722,Z1828,Z1828⟩,⟨Z2779,(R Z6615 u110 110),Z2779,Z2779⟩,⟨Z3581,(R (R Z7430 u92 92) u110 110),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3800,(R Z7661 u92 92),(R u1 Z211 1)⟩,⟨Z1260,Z5106,Z1260,Z1260⟩,⟨Z2102,(R Z5991 u68 68),Z2102,Z2102⟩,⟨Z3068,(R Z6810 u68 68),Z3068,Z3068⟩⟩,⟨⟨Z462,(R (R Z4173 u48 48) u112 112),Z7757,Z462⟩,⟨Z1479,(R Z5354 u86 86),Z1479,Z1479⟩,⟨Z2312,(R (R Z6290 u83 83) u122 122),Z2312,Z2312⟩,⟨(R u63 Z3234 63),(R Z7066 u83 83),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4747 u48 48) u112 112),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u88 Z1652 88),Z5548,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u49 Z2610 49),Z6503,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3413,(R (R Z7332 u83 83) u92 92),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z763 15),(R Z4940 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1893,(R (R Z5764 u48 48) u112 112),Z1893,Z1893⟩,⟨(R u63 Z2820 63),Z6668,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3620,(R (R Z7483 u110 110) u116 116),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3666,(R Z7593 u110 110),(R u65 Z24 65)⟩,⟨Z1023,Z4982,Z1023,Z1023⟩,⟨Z1930,(R (R Z5813 u48 48) u112 112),Z1930,Z1930⟩,⟨(R u104 Z2888 104),(R (R Z6700 u110 110) u122 122),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u6 Z273 6),Z3848,(R (R Z7687 u92 92) u122 122),(R u6 Z273 6)⟩,⟨Z1304,(R (R Z5144 u48 48) u112 112),Z1304,Z1304⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z6108 u83 83),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨(R (R (R Z3123 u92 92) u116 116) u122 122),(R Z6834 u68 68),(R (R (R Z3123 u92 92) u116 116) u122 122),(R (R (R Z3123 u92 92) u116 116) u122 122)⟩⟩,⟨⟨(R u106 Z504 106),Z4376,Z7810,(R u106 Z504 106)⟩,⟨Z1509,(R (R (R Z5404 u48 48) u86 86) u112 112),Z1509,Z1509⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6348 u122 122),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3265 63),(R (R Z7115 u92 92) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u6 Z679 6),Z4813,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R u106 Z1755 106),(R (R Z5613 u48 48) u112 112),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2712 49),Z6552,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3498,(R (R Z7358 u83 83) u110 110),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3719,(R Z7626 u122 122),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u6 Z1086 6),Z5027,(R u6 Z1086 6),(R u6 Z1086 6)⟩,⟨Z1990,(R (R Z5865 u48 48) u112 112),Z1990,Z1990⟩,⟨(R u113 Z2956 113),(R (R Z6744 u68 68) u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z349,Z3881,Z7710,Z349⟩,⟨Z1366,(R (R Z5179 u48 48) u112 112),Z1366,Z1366⟩,⟨Z2236,(R Z6156 u110 110),Z2236,Z2236⟩,⟨(R u127 Z3165 127),(R (R Z6853 u68 68) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4540 u48 48) u112 112),(R Z7848 u122 122),(R u79 Z551 79)⟩,⟨Z1533,(R (R Z5460 u48 48) u112 112),Z1533,Z1533⟩,⟨(R u113 Z2525 113),(R Z6445 u122 122),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3320,(R Z7136 u122 122),Z3320,Z3320⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),Z4858,(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨Z1809,(R (R Z5668 u48 48) u112 112),Z1809,Z1809⟩,⟨Z2755,(R Z6587 u110 110),Z2755,Z2755⟩,⟨Z3542,(R (R (R Z7396 u83 83) u116 116) u122 122),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z152,Z3763,(R Z7644 u92 92),Z152⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5086 u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u104 Z2068 104),(R (R Z5966 u68 68) u83 83),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u63 Z3030 63),(R Z6783 u68 68),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4036 u48 48) u112 112),Z7733,(R u65 Z434 65)⟩,⟨(R Z1415 u20 20),(R Z5337 u86 86),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2276,(R Z6250 u83 83),Z2276,Z2276⟩,⟨Z3200,(R (R (R Z6880 u68 68) u110 110) u122 122),Z3200,Z3200⟩⟩,⟨⟨Z589,Z4701,Z589,Z589⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5520,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2547 49),(R (R Z6482 u92 92) u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3375,(R Z7170 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z749 79),(R Z4905 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1838,(R (R Z5739 u48 48) u112 112),Z1838,Z1838⟩,⟨Z2793,Z6622,Z2793,Z2793⟩,⟨Z3589,Z7434,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3814,(R Z7665 u92 92),(R u65 Z238 65)⟩,⟨Z1267,Z5116,Z1267,Z1267⟩,⟨(R Z2108 u42 42),(R Z6008 u68 68),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3083,(R Z6816 u68 68),Z3083,Z3083⟩⟩,⟨⟨(R Z481 u42 42),(R Z4260 u86 86),(R Z7762 u122 122),(R Z481 u42 42)⟩,⟨Z1490,(R Z5363 u86 86),Z1490,Z1490⟩,⟨Z2319,Z6310,Z2319,Z2319⟩,⟨(R u63 Z3247 63),(R Z7079 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4754,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5558,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2652,(R Z6518 u110 110),Z2652,Z2652⟩,⟨Z3420,(R (R Z7337 u83 83) u92 92),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z786 79),(R Z4949 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1899,(R (R Z5783 u48 48) u112 112),Z1899,Z1899⟩,⟨(R u127 Z2840 127),(R Z6675 u110 110),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3637,(R Z7567 u92 92),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3682,(R Z7601 u110 110),(R u65 Z30 65)⟩,⟨Z1046,Z4990,Z1046,Z1046⟩,⟨(R u6 Z1934 6),Z5826,(R u6 Z1934 6),(R u6 Z1934 6)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R (R Z6706 u116 116) u122 122),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u15 Z315 15),Z3861,(R Z7693 u110 110),(R u15 Z315 15)⟩,⟨(R u82 Z1319 82),Z5148,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z2212,(R Z6122 u92 92),Z2212,Z2212⟩,⟨(R u63 Z3127 63),(R (R Z6838 u68 68) u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4408 u48 48) u112 112),(R Z7815 u116 116),(R u15 Z513 15)⟩,⟨Z1513,(R (R (R Z5414 u48 48) u86 86) u112 112),Z1513,Z1513⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6410,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3271 63),Z7119,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u6 Z686 6),(R (R Z4822 u48 48) u112 112),(R u6 Z686 6),(R u6 Z686 6)⟩,⟨Z1770,(R (R Z5628 u48 48) u112 112),Z1770,Z1770⟩,⟨(R u49 Z2719 49),(R Z6559 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3505,(R Z7364 u83 83),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3726,(R (R Z7631 u116 116) u122 122),(R u1 Z91 1)⟩,⟨Z1141,(R (R Z5051 u48 48) u112 112),Z1141,Z1141⟩,⟨(R u104 Z2006 104),Z5872,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2976,(R (R Z6764 u68 68) u83 83),Z2976,Z2976⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3886,Z7721,(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1390 u92 92),(R (R Z5189 u48 48) u112 112),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2241,Z6162,Z2241,Z2241⟩,⟨Z3182,(R Z6861 u68 68),Z3182,Z3182⟩⟩,⟨⟨Z562,(R (R Z4576 u48 48) u112 112),(R (R Z7852 u116 116) u122 122),Z562⟩,⟨Z1542,Z5478,Z1542,Z1542⟩,⟨(R u113 Z2530 113),(R Z6450 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3324,(R Z7149 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4872 u48 48) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1815,(R (R Z5702 u48 48) u112 112),Z1815,Z1815⟩,⟨Z2768,Z6595,Z2768,Z2768⟩,⟨Z3559,Z7414,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z163,Z3771,(R (R Z7649 u92 92) u116 116),Z163⟩,⟨Z1235,Z5091,Z1235,Z1235⟩,⟨(R (R u104 Z2078 104) u112 112),(R Z5978 u68 68),(R (R u104 Z2078 104) u112 112),(R (R u104 Z2078 104) u112 112)⟩,⟨(R u127 Z3049 127),(R (R Z6789 u68 68) u110 110),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4108 u48 48) u112 112),Z7739,(R u65 Z446 65)⟩,⟨Z1447,(R Z5342 u86 86),Z1447,Z1447⟩,⟨(R u106 Z2284 106),(R Z6260 u83 83),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R (R Z3224 u110 110) u122 122),(R Z7055 u83 83),(R (R Z3224 u110 110) u122 122),(R (R Z3224 u110 110) u122 122)⟩⟩,⟨⟨Z604,(R (R Z4716 u48 48) u112 112),Z604,Z604⟩,⟨Z1606,Z5531,Z1606,Z1606⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z6489 u92 92) u122 122),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3392,(R Z7296 u83 83),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z753 79),Z4911,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z1849 104),(R (R Z5749 u48 48) u112 112),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R Z2803 u86 86),(R Z6628 u122 122),(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3596,Z7444,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u6 Z250 6),Z3826,(R (R Z7675 u92 92) u116 116),(R u6 Z250 6)⟩,⟨(R Z1283 u81 81),Z5126,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u106 Z2115 106),(R (R Z6015 u68 68) u110 110),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3089,(R (R Z6820 u68 68) u92 92),Z3089,Z3089⟩⟩,⟨⟨(R Z485 u42 42),(R Z4292 u86 86),(R (R Z7767 u116 116) u122 122),(R Z485 u42 42)⟩,⟨Z1496,(R Z5372 u86 86),Z1496,Z1496⟩,⟨(R Z2344 u110 110),Z6316,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3251 127),Z7097,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4766,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5581 u48 48) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2659,(R Z6524 u116 116),Z2659,Z2659⟩,⟨Z3437,(R (R Z7341 u83 83) u92 92),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z792 79),Z4954,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1906,Z5787,Z1906,Z1906⟩,⟨(R u127 Z2850 127),Z6682,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3644,(R Z7573 u92 92),Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34790 ok34790)
