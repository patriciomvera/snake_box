import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s36023 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3326211) (lf 8560118003799113007142) (lf 155653)) (node (lf 778263) (lf 1080971125838446656) (lf 778263) (lf 778263)) (node (lf 1053962173196812426) (lf 8855392020763685584954) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15638257831) (lf 630578719991365640) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731907719) (lf 3211591) (lf 882806687403638840) (lf 9731907719)) (node (lf 3825508361) (lf 954842291477250064) (lf 3825508361) (lf 3825508361)) (node (lf 133605361361107) (lf 8855446081551400173658) (lf 133605361361107) (lf 133605361361107)) (node (lf 1974385) (lf 8117513223126915891208) (lf 1974385) (lf 1974385))) (node (node (lf 82209907429036952849072140) (lf 3424633) (lf 1099005860212703312) (lf 82209907429036952849072140)) (node (lf 1515685) (lf 7822257240352062128152) (lf 1515685) (lf 1515685)) (node (lf 1745049) (lf 1004418175557320724) (lf 1745049) (lf 1745049)) (node (lf 8121147507) (lf 8707773006888699510796) (lf 8121147507) (lf 8121147507))) (node (node (lf 1253401) (lf 878304192388087836) (lf 1253401) (lf 1253401)) (node (lf 16980074653) (lf 8855401011470265925660) (lf 16980074653) (lf 16980074653)) (node (lf 778327) (lf 909834883244310596) (lf 778327) (lf 778327)) (node (lf 14020102025498824900700) (lf 6789149506826970382372) (lf 14020102025498824900700) (lf 14020102025498824900700)))) (node (node (node (lf 1335443) (lf 3375389) (lf 1044928579018293290) (lf 1335443)) (node (lf 4362346525) (lf 1008922877850550356) (lf 4362346525) (lf 4362346525)) (node (lf 6241787917) (lf 8265105220901695832128) (lf 6241787917) (lf 6241787917)) (node (lf 16712016101) (lf 6789140484234552836104) (lf 16712016101) (lf 16712016101))) (node (node (lf 11476787339) (lf 3178833) (lf 8707854095871248138296) (lf 11476787339)) (node (lf 26941055131661) (lf 8043645186436697161744) (lf 26941055131661) (lf 26941055131661)) (node (lf 64327672045637) (lf 1004410478170505224) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303419347177) (lf 6125057699778824273932) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5570453523) (lf 3506559) (lf 5570453523) (lf 5570453523)) (node (lf 101717107957927) (lf 8265096191712208519192) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733373595) (lf 1004411579561197604) (lf 121510733373595) (lf 121510733373595)) (node (lf 9150697582724241866934) (lf 6789140490831622602772) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10805780617) (lf 105557613084716) (lf 10805780617) (lf 10805780617)) (node (lf 140750441873568) (lf 1080966172666970156) (lf 140750441873568) (lf 140750441873568)) (node (lf 942183) (lf 122608834707526) (lf 942183) (lf 942183)) (node (lf 1056879) (lf 90165322580004) (lf 1056879) (lf 1056879)))) (node (node (node (lf 11074084997) (lf 3326251) (lf 107757508788272) (lf 11074084997)) (node (lf 15100813457) (lf 1080987066810892384) (lf 15100813457) (lf 15100813457)) (node (lf 100949364644900102929465414) (lf 8043744299713359953998) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15772246187) (lf 801715503818473480) (lf 15772246187) (lf 15772246187))) (node (node (lf 3020136461) (lf 3440987) (lf 1098986069003206724) (lf 3020136461)) (node (lf 11409866894) (lf 8265105194513416765456) (lf 11409866894) (lf 11409866894)) (node (lf 16443416773) (lf 1004392886252634124) (lf 16443416773) (lf 16443416773)) (node (lf 16443662515) (lf 765688905688498188) (lf 16443662515) (lf 16443662515))) (node (node (lf 83418980732527781374738436) (lf 927820693310300176) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737953558553) (lf 837755296490553372) (lf 35737953558553) (lf 35737953558553)) (node (lf 8389369947) (lf 93464864358442) (lf 8389369947) (lf 8389369947)) (node (lf 16712114409) (lf 1062930883168043028) (lf 16712114409) (lf 16712114409))) (node (node (lf 14698111115) (lf 138549404860460) (lf 14698111115) (lf 14698111115)) (node (lf 56630687948871) (lf 1008922871206674476) (lf 56630687948871) (lf 56630687948871)) (node (lf 1990819) (lf 122609640030288) (lf 1990819) (lf 1990819)) (node (lf 2023647) (lf 882795692287361060) (lf 2023647) (lf 2023647)))) (node (node (node (lf 10134560903) (lf 3506491) (lf 990907372917112880) (lf 10134560903)) (node (lf 12282290311) (lf 8264825971336519286800) (lf 12282290311) (lf 12282290311)) (node (lf 6510223377) (lf 8855446078252865290324) (lf 6510223377) (lf 6510223377)) (node (lf 138554573168868) (lf 8707691939896383438856) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 9731956871) (lf 3342691) (lf 1062960569982255178) (lf 9731956871)) (node (lf 11289920813158002606098) (lf 9150287705672744402968) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 14430036119) (lf 1044957718492545036) (lf 14430036119) (lf 14430036119)) (node (lf 13724936103172250566740) (lf 8117396131735627300876) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1677910035) (lf 878301993096364056) (lf 1677910035) (lf 1677910035)) (node (lf 16711622809) (lf 7896071240443822080028) (lf 16711622809) (lf 16711622809)) (node (lf 139103053766869) (lf 882803389875388466) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980599019) (lf 7748542319452104507412) (lf 16980599019) (lf 16980599019))) (node (node (lf 14832378013) (lf 981891933633462330) (lf 14832378013) (lf 14832378013)) (node (lf 1613961) (lf 7600923349557583544374) (lf 1613961) (lf 1613961)) (node (lf 15638241477) (lf 1062970465587028060) (lf 15638241477) (lf 15638241477)) (node (lf 17249050849) (lf 8707854084876131860516) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457297) (lf 1044926379995037734) (lf 77978150488493595035746308)) (node (lf 1319063) (lf 954876383787122766) (lf 1319063) (lf 1319063)) (node (lf 7315529803) (lf 7896134310629814681664) (lf 7315529803) (lf 7315529803)) (node (lf 16577781927) (lf 6051198663690790535176) (lf 16577781927) (lf 16577781927))) (node (node (lf 10268778629) (lf 3162443) (lf 8707746009480191049784) (lf 10268778629)) (node (lf 7046897713) (lf 1116971880478507024) (lf 7046897713) (lf 7046897713)) (node (lf 8929206034056162730178) (lf 9298276037806919712880) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 62129722695761) (lf 9003001974662858768392) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 88520417976457) (lf 3187075) (lf 9003074072938827055186) (lf 88520417976457)) (node (lf 16443187365) (lf 7896071238244798824472) (lf 16443187365) (lf 16443187365)) (node (lf 2039961) (lf 1062930883168428052) (lf 2039961) (lf 2039961)) (node (lf 7986896983) (lf 1044912086343876620) (lf 7986896983) (lf 7986896983))) (node (node (lf 10330428900450345598996) (lf 927848736091652124) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 2072733) (lf 9298140883638609985564) (lf 2072733) (lf 2072733)) (node (lf 1827031) (lf 945863680263340100) (lf 1827031) (lf 1827031)) (node (lf 16980599005) (lf 765702099828031524) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 872488965) (lf 3522845) (lf 990889780730806320) (lf 872488965)) (node (lf 6509830169) (lf 1117009268907638868) (lf 6509830169) (lf 6509830169)) (node (lf 7315431437) (lf 8855419045659984740416) (lf 7315431437) (lf 7315431437)) (node (lf 7449976939) (lf 8117306057544056471560) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624500363) (lf 3162451) (lf 7453376426261984362564) (lf 13624500363)) (node (lf 59926403964941) (lf 9298023783451228373008) (lf 59926403964941) (lf 59926403964941)) (node (lf 14832804051) (lf 122604673957896) (lf 14832804051) (lf 14832804051)) (node (lf 140753663541484) (lf 6789140486433576091660) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 12013723795) (lf 107212852977692) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669463) (lf 8043744270026546003992) (lf 135802102669463) (lf 135802102669463)) (node (lf 8191345281055680184474) (lf 122606553006116) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 66528306077753) (lf 8560027921910960783380) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1269787) (lf 116553870237740) (lf 1269787) (lf 1269787)) (node (lf 614467) (lf 963875879145439276) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 1098987168514957382) (lf 1925349) (lf 1925349)) (node (lf 1007711) (lf 1062939679261065252) (lf 1007711) (lf 1007711)))) (node (node (node (lf 13221601413) (lf 3506477) (lf 1062957271447273520) (lf 13221601413)) (node (lf 319523) (lf 1135030262339436640) (lf 319523) (lf 319523)) (node (lf 131405532717199) (lf 8265123242996786741326) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584194661) (lf 74772159791112) (lf 7584194661) (lf 7584194661))) (node (node (lf 702640716170477700) (lf 3318163) (lf 8560280149878373056580) (lf 702640716170477700)) (node (lf 130853293572238) (lf 8265123208911926280208) (lf 130853293572238) (lf 130853293572238)) (node (lf 134705007206549) (lf 882782499154460684) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846315699) (lf 801717702841729036) (lf 16846315699) (lf 16846315699))) (node (node (lf 10182981046451145187332) (lf 963877532305375248) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 66524279136281) (lf 963856087935975452) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057749) (lf 122608700391472) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249018041) (lf 828743700665794580) (lf 17249018041) (lf 17249018041))) (node (node (lf 51129237020685) (lf 927848737836482614) (lf 51129237020685) (lf 51129237020685)) (node (lf 12027736550504384708614) (lf 1008923970718318636) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315726437) (lf 127558314950736) (lf 7315726437) (lf 7315726437)) (node (lf 8658067577) (lf 9002893903664964468772) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13355835527) (lf 3408193) (lf 1062970465587003440) (lf 13355835527)) (node (lf 3825524773) (lf 7084252365015470014480) (lf 3825524773) (lf 3825524773)) (node (lf 1728595) (lf 9298239993616737894484) (lf 1728595) (lf 1728595)) (node (lf 7584211023) (lf 7748515291257270468616) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892706443) (lf 3375473) (lf 8560280153176907939914) (lf 13892706443)) (node (lf 16308953267) (lf 864774695634173976) (lf 16308953267) (lf 16308953267)) (node (lf 16711868629) (lf 1099000914021089292) (lf 16711868629) (lf 16711868629)) (node (lf 139104664576213) (lf 7305793435686459179020) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5838659603) (lf 878307490654584856) (lf 5838659603) (lf 5838659603)) (node (lf 67623924949035) (lf 9150449837458353291292) (lf 67623924949035) (lf 67623924949035)) (node (lf 123709890928797) (lf 1004418177570586674) (lf 123709890928797) (lf 123709890928797)) (node (lf 16846315707) (lf 1044916484390387732) (lf 16846315707) (lf 16846315707))) (node (node (lf 14832345229) (lf 1135014320964337722) (lf 14832345229) (lf 14832345229)) (node (lf 1663051) (lf 8265069186607118663734) (lf 1663051) (lf 1663051)) (node (lf 15906676901) (lf 1062977070374420584) (lf 15906676901) (lf 15906676901)) (node (lf 17249018049) (lf 9003074047650059616292) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 1335429) (lf 3277077) (lf 882798990016774186) (lf 1335429)) (node (lf 1269903) (lf 1008919579315667022) (lf 1269903) (lf 1269903)) (node (lf 5033730061) (lf 9150512907644345892928) (lf 5033730061) (lf 5033730061)) (node (lf 8121032805) (lf 666607517010395144) (lf 8121032805) (lf 8121032805))) (node (node (lf 2885787659) (lf 3342667) (lf 7748542339243313807416) (lf 2885787659)) (node (lf 32438613270539) (lf 8264961079325340647440) (lf 32438613270539) (lf 32438613270539)) (node (lf 8929206034056095482002) (lf 1004379691844468744) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 62129454063665) (lf 6272559594774731063308) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 87970662170764) (lf 3416479) (lf 87970662170764) (lf 87970662170764)) (node (lf 2007189) (lf 9150449835259330035736) (lf 2007189) (lf 2007189)) (node (lf 51133398278171) (lf 1004396186398179364) (lf 51133398278171) (lf 51133398278171)) (node (lf 16712130791) (lf 9002956940865608237068) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268893333) (lf 963877533110681628) (lf 10268893333) (lf 10268893333)) (node (lf 516151) (lf 864791188308672556) (lf 516151) (lf 516151)) (node (lf 12986944728738600452128) (lf 1044942872669577284) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 17249050861) (lf 765702101975515172) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 1409392645) (lf 3473695) (lf 909828284765110320) (lf 1409392645)) (node (lf 10805813401) (lf 1008923977362178134) (lf 10805813401) (lf 10805813401)) (node (lf 12249124504285802479628) (lf 9298167925027583557696) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 7181262891) (lf 747672308155727880) (lf 7181262891) (lf 7181262891))) (node (node (lf 24740957888523) (lf 3342675) (lf 8117477227315245695044) (lf 24740957888523)) (node (lf 59926403915789) (lf 9150512881256066826256) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510330785989) (lf 1044909887320743944) (lf 121510330785989) (lf 121510330785989)) (node (lf 7986913395) (lf 8117306059743079727116) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161436819) (lf 878285499884830736) (lf 14161436819) (lf 14161436819)) (node (lf 135801968320663) (lf 9298122867041077215256) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810525) (lf 1004423674189283364) (lf 1810525) (lf 1810525)) (node (lf 13872496543863466164280) (lf 8707628896098669903892) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3959644171) (lf 123156241842220) (lf 3959644171) (lf 3959644171)) (node (lf 1663171) (lf 1116998268757737516) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 990902975072010314) (lf 1925351) (lf 1925351)) (node (lf 115457138689183988937637950) (lf 7231952429390097743908) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 7231862348606289805445) (lf 3326259) (lf 990902974870536240) (lf 7231862348606289805445)) (node (lf 1368227) (lf 1135043458626453624) (lf 1368227) (lf 1368227)) (node (lf 8781650092016033906830) (lf 8043744303011894837332) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389500973) (lf 1098953083654111240) (lf 8389500973) (lf 8389500973))) (node (node (lf 85771571798148) (lf 3473761) (lf 9003056050843736145988) (lf 85771571798148)) (node (lf 35737416605713) (lf 9150666003643397701648) (lf 35737416605713) (lf 35737416605713)) (node (lf 65426781003847) (lf 1004413776973873164) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727597867123) (lf 76971183046668) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10537345173) (lf 1080953530431176720) (lf 10537345173) (lf 10537345173)) (node (lf 8120639513) (lf 1116978477548273692) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057693) (lf 5369225264) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615731) (lf 8707691946493453205524) (lf 8389615731) (lf 8389615731))) (node (node (lf 10478164980977407000588) (lf 1080963977066709046) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15503909063) (lf 1008926169741606956) (lf 15503909063) (lf 15503909063)) (node (lf 7852630117) (lf 134155384815696) (lf 7852630117) (lf 7852630117)) (node (lf 8658034801) (lf 8707773020082839044132) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1122313) (lf 3522881) (lf 1099008059235991600) (lf 1122313)) (node (lf 3288653833) (lf 8264843985735028801552) (lf 3288653833) (lf 3288653833)) (node (lf 50033618214931) (lf 9150566962934502342742) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175194343) (lf 9002893888271801679880) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187857) (lf 3482023) (lf 9003074068540780544074) (lf 1187857)) (node (lf 8929061901273685835922) (lf 1080947480969183256) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101255833) (lf 1004403881905946644) (lf 15101255833) (lf 15101255833)) (node (lf 136905641205973) (lf 8117450174931155845132) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12282175639) (lf 981891931351760920) (lf 12282175639) (lf 12282175639)) (node (lf 12550758555) (lf 8265069172313467502620) (lf 12550758555) (lf 12550758555)) (node (lf 1008927827197329564) (lf 101161445752888) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 9298289549712696230074) (lf 8707809040083765051412) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 270351) (lf 954868679756505152) (lf 270351) (lf 270351)) (node (lf 7181262859) (lf 9150539923744552026166) (lf 7181262859) (lf 7181262859)) (node (lf 9003074085041038983332) (lf 5460866824533992112136) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 9482761497348356702400) (lf 91264834207782) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 1597575) (lf 3408153) (lf 1062942977795948586) (lf 1597575)) (node (lf 999887088542466190) (lf 1135020368882270286) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 6241787973) (lf 8855392024062220468288) (lf 6241787973) (lf 6241787973)) (node (lf 16175145191) (lf 9002677715489687502856) (lf 16175145191) (lf 16175145191))) (node (node (lf 9597722763) (lf 3490125) (lf 1062950674377605176) (lf 9597722763)) (node (lf 12550758539) (lf 8855274904083629555728) (lf 12550758539) (lf 12550758539)) (node (lf 51132995624981) (lf 1004392885984198664) (lf 51132995624981) (lf 51132995624981)) (node (lf 111225898279995991998988336) (lf 7748299120674179547148) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1543675923) (lf 3359103) (lf 1543675923) (lf 1543675923)) (node (lf 31339772796967) (lf 8265069170114444247064) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357895706) (lf 1004403882979688484) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577880247) (lf 8707908114877520871436) (lf 16577880247) (lf 16577880247))) (node (node (lf 10805780629) (lf 1080971123422527516) (lf 10805780629) (lf 10805780629)) (node (lf 11806492703664705503264) (lf 1080963973643681836) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 17248821469) (lf 1098986069003329604) (lf 17248821469) (lf 17248821469)) (node (lf 16980549853) (lf 801730896981262372) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 4630683653) (lf 3260709) (lf 1044936275599491120) (lf 4630683653)) (node (lf 10805780625) (lf 1008926176385433690) (lf 10805780625) (lf 10805780625)) (node (lf 61028331806791) (lf 7896161339924160348238) (lf 61028331806791) (lf 61028331806791)) (node (lf 15906726059) (lf 8560036922513145774088) (lf 15906726059) (lf 15906726059))) (node (node (lf 24740957921293) (lf 3490135) (lf 945863679390908484) (lf 24740957921293)) (node (lf 11068532859376786243596) (lf 8855391997673941401616) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 134704470319253) (lf 1099000913752653832) (lf 134704470319253) (lf 134704470319253)) (node (lf 7718199347) (lf 6789149493632830849036) (lf 7718199347) (lf 7718199347))) (node (node (lf 46731190509587) (lf 107212047745040) (lf 46731190509587) (lf 46731190509587)) (node (lf 1107986675685179542) (lf 9150593950447406153752) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 53332555816989) (lf 1098968476817285156) (lf 53332555816989) (lf 53332555816989)) (node (lf 16712130793) (lf 81369229557780) (lf 16712130793) (lf 16712130793))) (node (node (lf 12550643867) (lf 131948912074796) (lf 12550643867) (lf 12550643867)) (node (lf 15369674949) (lf 1080977167783411756) (lf 15369674949) (lf 15369674949)) (node (lf 1990891) (lf 1062960569982378058) (lf 1990891) (lf 1990891)) (node (lf 2105567) (lf 8560118002699601379364) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4764803079) (lf 3522871) (lf 120952453726256) (lf 4764803079)) (node (lf 10773348923200854310916) (lf 7084234350616960499728) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 62128917192783) (lf 9298122900026426048596) (lf 62128917192783) (lf 62128917192783)) (node (lf 1135039063399416036) (lf 7453313342881852227592) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5301739535) (lf 3162467) (lf 8707908146763358076998) (lf 5301739535)) (node (lf 7583834161) (lf 7822122132363240767512) (lf 7583834161) (lf 7583834161)) (node (lf 12618104422856248573974) (lf 1004418175020449804) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 66528306045013) (lf 1098955282677366796) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 117108525670533) (lf 878287699444989976) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115288719513) (lf 9150404801462079504412) (lf 106115288719513) (lf 106115288719513)) (node (lf 8389369885) (lf 122610311200816) (lf 8389369885) (lf 8389369885)) (node (lf 8255332443) (lf 8117450179329202356244) (lf 8255332443) (lf 8255332443))) (node (node (lf 88521223348365) (lf 878307492936286266) (lf 88521223348365) (lf 88521223348365)) (node (lf 1908935) (lf 1135030259721961516) (lf 1908935) (lf 1908935)) (node (lf 7852564517) (lf 1062972121699680338) (lf 7852564517) (lf 7852564517)) (node (lf 8657969217) (lf 1098968476817162276) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1677795333) (lf 3260741) (lf 990889780731052082) (lf 1677795333)) (node (lf 7046750217) (lf 819734300642869264) (lf 7046750217) (lf 7046750217)) (node (lf 102158438020455122562727954) (lf 9298167937122211463254) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1958123) (lf 990866690986868744) (lf 1958123) (lf 1958123))) (node (node (lf 44533509398537) (lf 3277173) (lf 1044956066809086032) (lf 44533509398537)) (node (lf 1466517) (lf 7600878297068635340824) (lf 1466517) (lf 1466517)) (node (lf 1843413) (lf 1004413777510744084) (lf 1843413) (lf 1843413)) (node (lf 16980549845) (lf 909804095912099852) (lf 16980549845) (lf 16980549845))) (node (node (lf 12282159239) (lf 1135014318682636312) (lf 12282159239) (lf 12282159239)) (node (lf 12953542813) (lf 8855392004271011168284) (lf 12953542813) (lf 12953542813)) (node (lf 1135030266232471708) (lf 1099000916973879352) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 68727329366109) (lf 8707908119275567382548) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 516123) (lf 981891934036115520) (lf 516123) (lf 516123)) (node (lf 120410416439435) (lf 8855401025763917086774) (lf 120410416439435) (lf 120410416439435)) (node (lf 6912794663) (lf 630578717843881992) (lf 6912794663) (lf 6912794663)) (node (lf 3227907) (lf 1098969576328527910) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 286725) (lf 3326217) (lf 8707691956389057855526) (lf 286725)) (node (lf 778255) (lf 1116998271643877440) (lf 778255) (lf 778255)) (node (lf 8634058124478159274122) (lf 8265105217603160948794) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911047) (lf 8117197971152999383048) (lf 16040911047) (lf 16040911047))) (node (node (lf 10268778631) (lf 3227975) (lf 7748515317645549535288) (lf 10268778631)) (node (lf 7046897701) (lf 963849490866208784) (lf 7046897701) (lf 7046897701)) (node (lf 120410819158163) (lf 9150593986731289870426) (lf 120410819158163) (lf 120410819158163)) (node (lf 62129856946281) (lf 9002956938666584981512) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 82209907429036952849072136) (lf 3449251) (lf 1099008059235991632) (lf 82209907429036952849072136)) (node (lf 1515669) (lf 9150422813661565763608) (lf 1515669) (lf 1515669)) (node (lf 16711852185) (lf 990873288258060308) (lf 16711852185) (lf 16711852185)) (node (lf 8121147495) (lf 9002920912068589207564) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143619751945) (lf 864776894657355804) (lf 18143619751945) (lf 18143619751945)) (node (lf 1581213) (lf 9150548916650155622428) (lf 1581213) (lf 1581213)) (node (lf 778319) (lf 1004413780731969604) (lf 778319) (lf 778319)) (node (lf 139105067245805) (lf 7231871364596804927524) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1597587) (lf 3391773) (lf 1062942977796210730) (lf 1597587)) (node (lf 6509830173) (lf 1080980466318344227) (lf 6509830173) (lf 6509830173)) (node (lf 7315529741) (lf 8855401031261475225664) (lf 7315529741) (lf 7315529741)) (node (lf 16712081641) (lf 7231862342004387381256) (lf 16712081641) (lf 16712081641))) (node (node (lf 13624270987) (lf 3211601) (lf 8707908139066776682552) (lf 13624270987)) (node (lf 59926672416811) (lf 8265006115321614434320) (lf 59926672416811) (lf 59926672416811)) (node (lf 51132995510293) (lf 891787499385962504) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153054011731837160) (lf 6272631652368769122316) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10134659219) (lf 3539327) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669491) (lf 8855392002071987912728) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407855819) (lf 909817291058266148) (lf 138003407855819) (lf 138003407855819)) (node (lf 2039929) (lf 738671708118220820) (lf 2039929) (lf 2039929))) (node (node (lf 12416458905) (lf 107215269134380) (lf 12416458905) (lf 12416458905)) (node (lf 1597507) (lf 1116994970222805036) (lf 1597507) (lf 1597507)) (node (lf 942187) (lf 990900776048754758) (lf 942187) (lf 942187)) (node (lf 1056863) (lf 945846087204601892) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13221568645) (lf 3391789) (lf 945863679390810160) (lf 13221568645)) (node (lf 15101075617) (lf 1080987068958376032) (lf 15101075617) (lf 15101075617)) (node (lf 100949364644900102929465358) (lf 8265105228598277226574) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941613) (lf 828737101985349640) (lf 1941613) (lf 1941613))) (node (node (lf 86321394720907) (lf 3473755) (lf 8117513256112264724548) (lf 86321394720907)) (node (lf 15973302438) (lf 8855401004873196158992) (lf 15973302438) (lf 15973302438)) (node (lf 14295802005) (lf 122604942131212) (lf 14295802005) (lf 14295802005)) (node (lf 16577880275) (lf 6789167508031340363788) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182981046451145187346) (lf 927831143100301328) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 66524816023607) (lf 864776894657429532) (lf 66524816023607) (lf 66524816023607)) (node (lf 6241869853) (lf 1062972119015325738) (lf 6241869853) (lf 6241869853)) (node (lf 16712114361) (lf 1098959680723877908) (lf 16712114361) (lf 16712114361))) (node (node (lf 14698373275) (lf 138551552344108) (lf 14698373275) (lf 14698373275)) (node (lf 12027736550504854511682) (lf 1080980466318344236) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1597603) (lf 120952655151184) (lf 1597603) (lf 1597603)) (node (lf 1958111) (lf 8117450188125295378468) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11208302727) (lf 3522875) (lf 1062964968028782640) (lf 11208302727)) (node (lf 15503646887) (lf 8855121781696298680336) (lf 15503646887) (lf 15503646887)) (node (lf 7583965201) (lf 9150593983432754987092) (lf 7583965201) (lf 7583965201)) (node (lf 1957999) (lf 9002839845076273135624) (lf 1957999) (lf 1957999))) (node (node (lf 1187983) (lf 3178857) (lf 1098989367538090058) (lf 1187983)) (node (lf 11289920815357025861650) (lf 9297861658262689251352) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9076798001593970114710) (lf 1062926485121916940) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104933028083) (lf 8560117989505461846028) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1677910023) (lf 878304192119652376) (lf 1677910023) (lf 1677910023)) (node (lf 136902151184537) (lf 8043645193033766928412) (lf 136902151184537) (lf 136902151184537)) (node (lf 121510733455517) (lf 1004410480989077554) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980599003) (lf 8117477200926966628372) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537312397) (lf 1008913531397734458) (lf 10537312397) (lf 10537312397)) (node (lf 15637979273) (lf 7822284278442500816950) (lf 15637979273) (lf 15637979273)) (node (lf 15638241445) (lf 1062972122370768988) (lf 15638241445) (lf 15638241445)) (node (lf 17249050817) (lf 9003001990056021557284) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1106053) (lf 3490065) (lf 1062940778772955174) (lf 1106053)) (node (lf 1319055) (lf 963883583041880142) (lf 1319055) (lf 1319055)) (node (lf 5436432397) (lf 8043708263219759530048) (lf 5436432397) (lf 5436432397)) (node (lf 15503777959) (lf 666607514862911496) (lf 15503777959) (lf 15503777959))) (node (node (lf 10268844169) (lf 3195211) (lf 9002893914660080746552) (lf 10268844169)) (node (lf 7046832137) (lf 1134986279256424464) (lf 7046832137) (lf 7046832137)) (node (lf 8043744303020015894674) (lf 122606552866852) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129722695729) (lf 8707908112678497615880) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 720655664502898824) (lf 3219847) (lf 8707908158857985982556) (lf 720655664502898824)) (node (lf 16443187349) (lf 8043645190834743672856) (lf 16443187349) (lf 16443187349)) (node (lf 1117015867253227672) (lf 1062972117538930708) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 7986798679) (lf 1062926485121794060) (lf 7986798679) (lf 7986798679))) (node (node (lf 10330428896601853558792) (lf 954848888546943004) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138551351525532) (lf 8855446047466539712540) (lf 138551351525532) (lf 138551351525532)) (node (lf 1827023) (lf 1004418178778546244) (lf 1827023) (lf 1827023)) (node (lf 141304224719085) (lf 6567806592340562624548) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1409359877) (lf 3359007) (lf 1044932977064558640) (lf 1409359877)) (node (lf 4362346513) (lf 1135023667417153620) (lf 4362346513) (lf 4362346513)) (node (lf 7315628045) (lf 9298140903429819285568) (lf 7315628045) (lf 7315628045)) (node (lf 7315742763) (lf 8560027915313891016712) (lf 7315742763) (lf 7315742763))) (node (node (lf 1155085) (lf 3195219) (lf 9002902928456405270596) (lf 1155085)) (node (lf 26941055082509) (lf 7822347307946563190800) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916741) (lf 945830694914506760) (lf 14295916741) (lf 14295916741)) (node (lf 140753663541480) (lf 7231862344203410636812) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 14161207443) (lf 107214597963811) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 8265105198911463276568) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675162) (lf 945846088077295652) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 13872528070710259515496) (lf 8707601874500905631764) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 3959660571) (lf 116561319460908) (lf 3959660571) (lf 3959660571)) (node (lf 680003) (lf 981890277923356716) (lf 680003) (lf 680003)) (node (lf 1990885) (lf 111057050402890) (lf 1990885) (lf 1990885)) (node (lf 974959) (lf 1098968476816900132) (lf 974959) (lf 974959)))) (node (node (node (lf 11074183301) (lf 3162419) (lf 1098986069003108400) (lf 11074183301)) (node (lf 352291) (lf 1135030264486920288) (lf 352291) (lf 352291)) (node (lf 1071978770998051014) (lf 8855446074954330406990) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8389533805) (lf 990866690986606600) (lf 8389533805) (lf 8389533805))) (node (node (lf 79174300680324) (lf 3375457) (lf 8707854102468317904964) (lf 79174300680324)) (node (lf 4362477613) (lf 9298140877041540218896) (lf 4362477613) (lf 4362477613)) (node (lf 134704470204565) (lf 1004410478438940684) (lf 134704470204565) (lf 134704470204565)) (node (lf 16309182643) (lf 828739301008605196) (lf 16309182643) (lf 16309182643))) (node (node (lf 10268876947) (lf 981891930814890000) (lf 10268876947) (lf 10268876947)) (node (lf 4362543129) (lf 981870486713892892) (lf 4362543129) (lf 4362543129)) (node (lf 53332555767837) (lf 122608834625584) (lf 53332555767837) (lf 53332555767837)) (node (lf 16712016057) (lf 7748461254658811691028) (lf 16712016057) (lf 16712016057))) (node (node (lf 85837127537679366701088780) (lf 963877534855512118) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 14430101703) (lf 1080981565829988396) (lf 14430101703) (lf 14430101703)) (node (lf 7852597349) (lf 129749620613200) (lf 7852597349) (lf 7852597349)) (node (lf 8658067569) (lf 909817290051633188) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11208417415) (lf 3440961) (lf 1098999263142838320) (lf 11208417415)) (node (lf 2617548809) (lf 7822122127965194256400) (lf 2617548809) (lf 2617548809)) (node (lf 50033618231379) (lf 9298276022413756923988) (lf 50033618231379) (lf 50033618231379)) (node (lf 7449960527) (lf 8117450172732132589576) (lf 7449960527) (lf 7449960527))) (node (node (lf 1171591) (lf 3408241) (lf 8707854105766852788298) (lf 1171591)) (node (lf 16308986035) (lf 927825091356885016) (lf 16308986035) (lf 16308986035)) (node (lf 14430150809) (lf 738671709124853780) (lf 14430150809) (lf 14430150809)) (node (lf 16980549875) (lf 7453367388276404027404) (lf 16980549875) (lf 16980549875))) (node (node (lf 5838921751) (lf 927848735823216664) (lf 5838921751) (lf 5838921751)) (node (lf 11585104751532957909018) (lf 9298023790048298139676) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 139103322218653) (lf 1062947375842844722) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846250203) (lf 1062930883168305172) (lf 16846250203) (lf 16846250203))) (node (node (lf 8117288054694580748428) (lf 927847087293972544) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 6107553867) (lf 9150512902146787754038) (lf 6107553867) (lf 6107553867)) (node (lf 16443547845) (lf 1099005860212703327) (lf 16443547845) (lf 16443547845)) (node (lf 17248952545) (lf 801731996492890150) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1597573) (lf 3293461) (lf 909820588183650346) (lf 1597573)) (node (lf 1237135) (lf 1080977171206242382) (lf 1237135) (lf 1237135)) (node (lf 7315628107) (lf 9298086860234290741312) (lf 7315628107) (lf 7315628107)) (node (lf 8121098345) (lf 7748299118475156291592) (lf 8121098345) (lf 8121098345))) (node (node (lf 5033271307) (lf 3375437) (lf 8707773031077955321912) (lf 5033271307)) (node (lf 58827831877675) (lf 8855256889685120040976) (lf 58827831877675) (lf 58827831877675)) (node (lf 1744981) (lf 666607518017028104) (lf 1744981) (lf 1744981)) (node (lf 111225898279995991999184976) (lf 666609713886167052) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 87970662170760) (lf 3441021) (lf 87970662170760) (lf 87970662170760)) (node (lf 16443023509) (lf 9298023787849274884120) (lf 16443023509) (lf 16443023509)) (node (lf 104576584825608357357961290) (lf 90166329212964) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16712130775) (lf 8560280119092047478796) (lf 16712130775) (lf 16712130775))) (node (node (lf 101715094462601) (lf 981891931620196380) (lf 101715094462601) (lf 101715094462601)) (node (lf 1581121) (lf 954863182198259756) (lf 1581121) (lf 1581121)) (node (lf 12987084341976450695200) (lf 1044957722250641476) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050845) (lf 8560054952304818077732) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 2483134469) (lf 3490079) (lf 101160438923312) (lf 2483134469)) (node (lf 10805813393) (lf 1080981571400237142) (lf 10805813393) (lf 10805813393)) (node (lf 12249124504285399777292) (lf 9150666030031676768320) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 16040960235) (lf 6789149491433807593480) (lf 16040960235) (lf 16040960235))) (node (node (lf 1946263563) (lf 3359063) (lf 8560199085085080240196) (lf 1946263563)) (node (lf 11068532859376786292772) (lf 7896161305839299887120) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 134705007206611) (lf 1062924286098661384) (lf 134705007206611) (lf 134705007206611)) (node (lf 7852679251) (lf 8560027917512914272268) (lf 7852679251) (lf 7852679251))) (node (node (lf 7748434236364146507923) (lf 878287698908119056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 828762948696850582) (lf 8265123213309972791320) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 53332555817045) (lf 1044925280483532836) (lf 53332555817045) (lf 53332555817045)) (node (lf 13872528070710259417144) (lf 828743699055116308) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 6107389979) (lf 123158389325868) (lf 6107389979) (lf 6107389979)) (node (lf 1728707) (lf 1135012667535654956) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 1004423676739420234) (lf 1990887) (lf 1990887)) (node (lf 2105595) (lf 7453313358275015016484) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1105927) (lf 3359031) (lf 1044946171204288560) (lf 1105927)) (node (lf 1400995) (lf 5756068777307456864272) (lf 1400995) (lf 1400995)) (node (lf 6510223439) (lf 8265105231896812109908) (lf 6510223439) (lf 6510223439)) (node (lf 139104396091627) (lf 801715505831755784) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1171471) (lf 3490145) (lf 9003074065242245660740) (lf 1171471)) (node (lf 62126769446957) (lf 9298239956233342550032) (lf 62126769446957) (lf 62126769446957)) (node (lf 47834326425623) (lf 76972189941772) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528306159701) (lf 990868890009862156) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10268876933) (lf 1080971122617221136) (lf 10268876933) (lf 10268876933)) (node (lf 12953526455) (lf 1134992876326191132) (lf 12953526455) (lf 12953526455)) (node (lf 8389369941) (lf 6375997488) (lf 8389369941) (lf 8389369941)) (node (lf 8389615723) (lf 9002839851673342902292) (lf 8389615723) (lf 8389615723))) (node (node (lf 10478164982626875768844) (lf 1080971125167358006) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 127008023109831) (lf 1080983764853276716) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315693637) (lf 990907373118521426) (lf 7315693637) (lf 7315693637)) (node (lf 8658034785) (lf 990882084149657636) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1140924423) (lf 3547567) (lf 8560118010396182773810) (lf 1140924423)) (node (lf 7046832167) (lf 8855139796094808195088) (lf 7046832167) (lf 7046832167)) (node (lf 102158438020456222141603906) (lf 9298140915524447191126) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194319) (lf 909801896888844296) (lf 16175194319) (lf 16175194319))) (node (node (lf 26939175837705) (lf 3506545) (lf 1044950569250865232) (lf 26939175837705)) (node (lf 1515699) (lf 1116976278525018136) (lf 1515699) (lf 1515699)) (node (lf 2040023) (lf 882786897200971796) (lf 2040023) (lf 2040023)) (node (lf 16712114405) (lf 8560172032700990390284) (lf 16712114405) (lf 16712114405))) (node (node (lf 14429659287) (lf 1008913529116033048) (lf 14429659287) (lf 14429659287)) (node (lf 16845856939) (lf 7896161312436369653788) (lf 16845856939) (lf 16845856939)) (node (lf 9298167940976811344028) (lf 122607895183416) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2072701) (lf 9002956945263654748180) (lf 2072701) (lf 2072701))) (node (node (lf 778273) (lf 954870336271843392) (lf 778273) (lf 778273)) (node (lf 50033081278475) (lf 9298113876334496874550) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449944167) (lf 6051162634893771505672) (lf 7449944167) (lf 7449944167)) (node (lf 3162371) (lf 945847186716229670) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204363) (lf 3424537) (lf 828755795293700138) (lf 1204363)) (node (lf 1318945) (lf 963886879429279828) (lf 1318945) (lf 1318945)) (node (lf 7315529797) (lf 9150539929242110165056) (lf 7315529797) (lf 7315529797)) (node (lf 16712016103) (lf 6125057697579801018376) (lf 16712016103) (lf 16712016103))) (node (node (lf 10403029131) (lf 3359055) (lf 8707809059874974351416) (lf 10403029131)) (node (lf 15772115115) (lf 7600923328666862616592) (lf 15772115115) (lf 15772115115)) (node (lf 64327135158341) (lf 74773166424072) (lf 64327135158341) (lf 64327135158341)) (node (lf 111225898279995991730552880) (lf 8117234002149041668108) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1812111379) (lf 3383707) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407855654) (lf 8855364980474223640600) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733439179) (lf 882795693293994020) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577781975) (lf 9003074034455920082956) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268876937) (lf 1116999920441557020) (lf 10268876937) (lf 10268876937)) (node (lf 96718788228421268019740704) (lf 1116992771199516716) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15101304993) (lf 1099000917779185732) (lf 15101304993) (lf 15101304993)) (node (lf 16980484317) (lf 828752495148138532) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 4630814725) (lf 3326245) (lf 1062950674377408560) (lf 4630814725)) (node (lf 12953329817) (lf 1080983770423492698) (lf 12953329817) (lf 12953329817)) (node (lf 44535523106831) (lf 8265096221399022469198) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040943819) (lf 8707610875103090622472) (lf 16040943819) (lf 16040943819))) (node (node (lf 1946296333) (lf 3539287) (lf 990899676335702084) (lf 1946296333)) (node (lf 11476983951) (lf 9150539902853831098384) (lf 11476983951) (lf 11476983951)) (node (lf 14832804037) (lf 666609717040283660) (lf 14832804037) (lf 14832804037)) (node (lf 16577896691) (lf 7231871351402665394188) (lf 16577896691) (lf 16577896691))) (node (node (lf 15944596496389) (lf 878304191582781456) (lf 15944596496389) (lf 15944596496389)) (node (lf 1107986125593821334) (lf 9150666008041444212760) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6241869909) (lf 1099000915631702052) (lf 6241869909) (lf 6241869909)) (node (lf 136905775456441) (lf 945837291111579668) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14698127515) (lf 131954482479148) (lf 14698127515) (lf 14698127515)) (node (lf 14295801989) (lf 1117005965339246636) (lf 14295801989) (lf 14295801989)) (node (lf 1925315) (lf 1062972121162809418) (lf 1925315) (lf 1925315)) (node (lf 2056439) (lf 8707691955289546227748) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4764852231) (lf 3359035) (lf 127550328799280) (lf 4764852231)) (node (lf 15369281669) (lf 7600743184681767469072) (lf 15369281669) (lf 15369281669)) (node (lf 53331750412305) (lf 8265123246295321624660) (lf 53331750412305) (lf 53331750412305)) (node (lf 131957302051044) (lf 828737103596027912) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 5301723147) (lf 3195235) (lf 945866977925791818) (lf 5301723147)) (node (lf 7583703057) (lf 7895909108658213191704) (lf 7583703057) (lf 7583703057)) (node (lf 14430134471) (lf 990868890211549196) (lf 14430134471) (lf 14430134471)) (node (lf 112434676557187077582389332) (lf 7231952416195958210572) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14295474325) (lf 89620398571544) (lf 14295474325) (lf 14295474325)) (node (lf 136902151184567) (lf 7822257242551085383708) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709890978005) (lf 127550328922160) (lf 123709890978005) (lf 123709890978005)) (node (lf 8255266907) (lf 8560172037099036901396) (lf 8255266907) (lf 8255266907))) (node (node (lf 10805813397) (lf 927848738104918074) (lf 10805813397) (lf 10805813397)) (node (lf 1630345) (lf 1117024657037197356) (lf 1630345) (lf 1630345)) (node (lf 6778560549) (lf 1098993765584724050) (lf 6778560549) (lf 6778560549)) (node (lf 8657838145) (lf 8117513238520078680100) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1677860873) (lf 3293509) (lf 1044932977064804402) (lf 1677860873)) (node (lf 3825606693) (lf 837748699420786704) (lf 3825606693) (lf 3825606693)) (node (lf 102158438020456222074355730) (lf 9150666042126304673878) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16040911055) (lf 1044909887320621064) (lf 16040911055) (lf 16040911055))) (node (node (lf 82208726765350394861289480) (lf 3309941) (lf 1062970465587003472) (lf 82208726765350394861289480)) (node (lf 2007219) (lf 8855256894083166552088) (lf 2007219) (lf 2007219)) (node (lf 16711950549) (lf 81370236452884) (lf 16711950549) (lf 16711950549)) (node (lf 16443547861) (lf 7748542315054057996300) (lf 16443547861) (lf 16443547861))) (node (node (lf 14429642887) (lf 89620667007004) (lf 14429642887) (lf 14429642887)) (node (lf 16980123835) (lf 9298113862040845713436) (lf 16980123835) (lf 16980123835)) (node (lf 1826911) (lf 891820484734795844) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658419804) (lf 9003056024455457079316) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 778267) (lf 1008911880586788928) (lf 778267) (lf 778267)) (node (lf 1053962173398212802) (lf 8265123229802647207990) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040927463) (lf 6789032397843495747592) (lf 16040927463) (lf 16040927463)) (node (lf 3260675) (lf 7231952430489609371686) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 155655) (lf 3375377) (lf 7453367402570055188518) (lf 155655)) (node (lf 86441664369572614215221262) (lf 1116999922857476160) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 5436432453) (lf 8855446063959214129210) (lf 5436432453) (lf 5436432453)) (node (lf 16040911015) (lf 8559919828922833928200) (lf 16040911015) (lf 16040911015))) (node (node (lf 84122371432581) (lf 3260743) (lf 8117450199120411656248) (lf 84122371432581)) (node (lf 7046733833) (lf 1008885487811002384) (lf 7046733833) (lf 7046733833)) (node (lf 133605361377491) (lf 9298167939321234718810) (lf 133605361377491) (lf 133605361377491)) (node (lf 62129856946225) (lf 8560280116893024223240) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 82209907429036952849055752) (lf 3506553) (lf 8707854110164899299410) (lf 82209907429036952849055752)) (node (lf 2007225) (lf 7600923333064909127704) (lf 2007225) (lf 2007225)) (node (lf 2040033) (lf 1004423673115541524) (lf 2040033) (lf 2040033)) (node (lf 8121147479) (lf 945832893065330700) (lf 8121147479) (lf 8121147479))) (node (node (lf 31337759285257) (lf 864776894858919964) (lf 31337759285257) (lf 31337759285257)) (node (lf 2072769) (lf 9298122869240100470812) (lf 2072769) (lf 2072769)) (node (lf 1843423) (lf 107758515519556) (lf 1843423) (lf 1843423)) (node (lf 139105067180253) (lf 747687703466000420) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 7158066364012550996100) (lf 3440925) (lf 828760191729549360) (lf 7158066364012550996100)) (node (lf 2214797329) (lf 1080980466318344259) (lf 2214797329) (lf 2214797329)) (node (lf 7315628101) (lf 9298122889031309770816) (lf 7315628101) (lf 7315628101)) (node (lf 1117024664621465828) (lf 7453223270889304653832) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 11476885643) (lf 3244369) (lf 9003056044246666379320) (lf 11476885643)) (node (lf 24741897609229) (lf 8855301925681393827856) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327672045589) (lf 1004413776705437704) (lf 64327672045589) (lf 64327672045589)) (node (lf 1153054011731837160) (lf 738667307924226060) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10403094675) (lf 107212047671312) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 9150539907251877609496) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410684874907) (lf 1004413778584485924) (lf 120410684874907) (lf 120410684874907)) (node (lf 66528440393833) (lf 7748371182666264117268) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12416393353) (lf 113262784528428) (lf 12416393353) (lf 12416393353)) (node (lf 565315) (lf 927847081589604396) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 1062958370959122502) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1007735) (lf 990882084149395492) (lf 1007735) (lf 1007735)))) (node (node (node (lf 10000375941) (lf 3440941) (lf 990899676335603760) (lf 10000375941)) (node (lf 8265006124671490523280) (lf 1117015863829921888) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 131405532717255) (lf 9150548944137946316878) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584194667) (lf 882780298319101960) (lf 7584194667) (lf 7584194667))) (node (node (lf 86321394720901) (lf 3490139) (lf 8707809066472044118084) (lf 86321394720901)) (node (lf 15973302414) (lf 9150548910053085855760) (lf 15973302414) (lf 15973302414)) (node (lf 134705007206597) (lf 1004400582834143244) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880243) (lf 765688907835981836) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182981044251920580612) (lf 927848735286345744) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 3825655833) (lf 927827290380140572) (lf 3825655833) (lf 3825655833)) (node (lf 68725718605853) (lf 122607894986800) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249018089) (lf 7231952420594004721684) (lf 17249018089) (lf 17249018089))) (node (node (lf 8043618171440365453450) (lf 878304194132918326) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12027664488512300269574) (lf 1117009263874179116) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8929278100447367282850) (lf 122610311200848) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1153058960071049438) (lf 8560172045895129923620) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 13355786375) (lf 3350935) (lf 1098993765584617520) (lf 13355786375)) (node (lf 1035927981061849222) (lf 9150269686876188377104) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 62128917192721) (lf 9298167936022699835476) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584211051) (lf 7453367386077380771848) (lf 7584211051) (lf 7584211051))) (node (node (lf 13892722831) (lf 3211631) (lf 8117513259410799607882) (lf 13892722831)) (node (lf 12550856883) (lf 819738698689380376) (lf 12550856883) (lf 12550856883)) (node (lf 15101255893) (lf 1062972117002059788) (lf 15101255893) (lf 15101255893)) (node (lf 136905641320661) (lf 8707691942095406694412) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 3691192343) (lf 864774695634100248) (lf 3691192343) (lf 3691192343)) (node (lf 1116998273120780440) (lf 8265006121918684200988) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 139103053766813) (lf 97862910869554) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980598971) (lf 9002920916466635718676) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506572181645) (lf 1080971125435793466) (lf 121506572181645) (lf 121506572181645)) (node (lf 1908873) (lf 8855301946572114755638) (lf 1908873) (lf 1908873)) (node (lf 16443613413) (lf 1098999263142862940) (lf 16443613413) (lf 16443613413)) (node (lf 17249018097) (lf 8707908128071660404772) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1138821) (lf 3522833) (lf 8707908129171172032550) (lf 1138821)) (node (lf 1826977) (lf 981897981551394894) (lf 1826977) (lf 1826977)) (node (lf 6241738821) (lf 8265069192104676802624) (lf 6241738821) (lf 6241738821)) (node (lf 1908841) (lf 6789068426640514777096) (lf 1908841) (lf 1908841))) (node (node (lf 684626317392527492) (lf 3244363) (lf 8707755016679445807160) (lf 684626317392527492)) (node (lf 7046897673) (lf 7084369458605781860368) (lf 7046897673) (lf 7046897673)) (node (lf 8929188018558074372242) (lf 14965932095) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 70926084186161) (lf 9003056017858387312648) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 720655664502898824) (lf 3375485) (lf 9003074078436385194076) (lf 720655664502898824)) (node (lf 1351829) (lf 8265006119719660945432) (lf 1351829) (lf 1351829)) (node (lf 1794139) (lf 1098959680724262932) (lf 1794139) (lf 1794139)) (node (lf 7986667575) (lf 1098955282677628940) (lf 7986667575) (lf 7986667575))) (node (node (lf 10330428900450345598984) (lf 954848888547205148) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 532543) (lf 9150593952646429409308) (lf 532543) (lf 532543)) (node (lf 1843297) (lf 990899676537126980) (lf 1843297) (lf 1843297)) (node (lf 141304224719069) (lf 6789167521225479897124) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 2483101701) (lf 3408159) (lf 1062947375842476080) (lf 2483101701)) (node (lf 6509830161) (lf 981902379597906006) (lf 6509830161) (lf 6509830161)) (node (lf 12249124504285802479684) (lf 8855446067257749012544) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 7449960491) (lf 8707601867903835865096) (lf 7449960491) (lf 7449960491))) (node (node (lf 15944059559947) (lf 3227987) (lf 909834882237677636) (lf 15944059559947)) (node (lf 59926672416805) (lf 8265069165716397735952) (lf 59926672416805) (lf 59926672416805)) (node (lf 16443416787) (lf 1004418174752014344) (lf 16443416787) (lf 16443416787)) (node (lf 140753663525096) (lf 7453223273088327909388) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 12013756563) (lf 117660831105059) (lf 12013756563) (lf 12013756563)) (node (lf 135801968418983) (lf 8855401009271242670104) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029609626) (lf 1004418176631062564) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 113643749955258445950943288) (lf 9002749779680795328532) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6107144219) (lf 117660831105068) (lf 6107144219) (lf 6107144219)) (node (lf 1614019) (lf 1008911876090232876) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 122609103142986) (lf 1876163) (lf 1876163)) (node (lf 974943) (lf 801730898994544676) (lf 974943) (lf 974943)))) (node (node (node (lf 13221666949) (lf 3277107) (lf 108857020432432) (lf 13221666949)) (node (lf 417827) (lf 1117024662070427760) (lf 417827) (lf 417827)) (node (lf 1071978770998050958) (lf 9150593980134220103758) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 68727060930605) (lf 1044909887320358920) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 85771571798154) (lf 3408225) (lf 9003002007648207601732) (lf 85771571798154)) (node (lf 3288702993) (lf 8855446040869469945872) (lf 3288702993) (lf 3288702993)) (node (lf 9003002017000365523092) (lf 891789698409218060) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9224480056519836713138) (lf 882782497342357516) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537312403) (lf 1008895936393117712) (lf 10537312403) (lf 10537312403)) (node (lf 8120705081) (lf 1008892084880769052) (lf 8120705081) (lf 8120705081)) (node (lf 8389402717) (lf 111057050353712) (lf 8389402717) (lf 8389402717)) (node (lf 9445854497302812360888) (lf 8117396136133673811988) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10478164982626875818004) (lf 981891933365026870) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 15503843527) (lf 1117010363385823276) (lf 15503843527) (lf 15503843527)) (node (lf 7047258181) (lf 129757338239056) (lf 7047258181) (lf 7047258181)) (node (lf 8658067553) (lf 8117477209723059650596) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13355901063) (lf 3473729) (lf 1062977062656868400) (lf 13355901063)) (node (lf 7046750245) (lf 7895909104260166680592) (lf 7046750245) (lf 7046750245)) (node (lf 47834460741651) (lf 8265123247394833252438) (lf 47834460741651) (lf 47834460741651)) (node (lf 13503521126143666995278) (lf 8560172030501967134728) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 13892706439) (lf 3441009) (lf 9003002010946742485066) (lf 13892706439)) (node (lf 102816619585683) (lf 954846689523761176) (lf 102816619585683) (lf 102816619585683)) (node (lf 1843415) (lf 1004392886789505044) (lf 1843415) (lf 1843415)) (node (lf 16443662549) (lf 882782498147827724) (lf 16443662549) (lf 16443662549))) (node (node (lf 10268893331) (lf 963859940656201752) (lf 10268893331) (lf 10268893331)) (node (lf 11585104751532957843482) (lf 7822347314543632957468) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 139103053717661) (lf 1062972119552196658) (lf 139103053717661) (lf 139103053717661)) (node (lf 16846250171) (lf 1098959680724140052) (lf 16846250171) (lf 16846250171))) (node (node (lf 270363) (lf 927848738507571264) (lf 270363) (lf 270363)) (node (lf 7181295691) (lf 8265096208204882935862) (lf 7181295691) (lf 7181295691)) (node (lf 16443547813) (lf 1099008059235991647) (lf 16443547813) (lf 16443547813)) (node (lf 17248952513) (lf 828753594659766310) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1138823) (lf 3326229) (lf 93463857463338) (lf 1138823)) (node (lf 1826967) (lf 1080977173353726030) (lf 1826967) (lf 1826967)) (node (lf 6241738765) (lf 7896161332227578953792) (lf 6241738765) (lf 6241738765)) (node (lf 13282196226605860044900) (lf 8117233999950018412552) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 2885804043) (lf 3391821) (lf 990893079265935416) (lf 2885804043)) (node (lf 10994736873683535806474) (lf 9150404794865009737744) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 51132995625029) (lf 1004384089891045384) (lf 51132995625029) (lf 51132995625029)) (node (lf 111225898279995991999184944) (lf 6789068428839538032652) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 87970662154376) (lf 3506557) (lf 87970662154376) (lf 87970662154376)) (node (lf 1098979476094877844) (lf 7822347312344609701912) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 104575551798932480008470554) (lf 122606552743972) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16712130743) (lf 8707854071681992327180) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268893321) (lf 1008895937198424092) (lf 10268893321) (lf 10268893321)) (node (lf 11806208975238511067168) (lf 963870381587218476) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 106390194929471084095471648) (lf 1062957271447494724) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 139104664527069) (lf 8707628904894762926116) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4630618117) (lf 3522847) (lf 945857082320945200) (lf 4630618117)) (node (lf 12953329821) (lf 1117010368419266646) (lf 12953329821) (lf 12953329821)) (node (lf 1695823) (lf 9298239982621621616704) (lf 1695823) (lf 1695823)) (node (lf 16846266603) (lf 7231871349203642138632) (lf 16846266603) (lf 16846266603))) (node (node (lf 24740152582149) (lf 3408215) (lf 8707773037675025088580) (lf 24740152582149)) (node (lf 11068532859376786292748) (lf 8043735258429244735504) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 121510330785941) (lf 1062972116733624328) (lf 121510330785941) (lf 121510330785941)) (node (lf 7852679219) (lf 8707601870102859120652) (lf 7852679219) (lf 7852679219))) (node (node (lf 1220629) (lf 89619861700624) (lf 1220629) (lf 1220629)) (node (lf 1107986675685277862) (lf 8855419023669752184856) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 6510321755) (lf 1062939679261450276) (lf 6510321755) (lf 6510321755)) (node (lf 13872528070710125199416) (lf 882786895388868628) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10537361555) (lf 131948911886371) (lf 10537361555) (lf 10537361555)) (node (lf 1613893) (lf 954876376337989676) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 1044946171204460618) (lf 1892547) (lf 1892547)) (node (lf 2105591) (lf 828752496758816804) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1006706695) (lf 3424567) (lf 1062960569982206000) (lf 1006706695)) (node (lf 1466531) (lf 684626311150501904) (lf 1466531) (lf 1466531)) (node (lf 7583965263) (lf 8855401042256591503444) (lf 7583965263) (lf 7583965263)) (node (lf 139104396091621) (lf 8560090965708674318344) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1140973579) (lf 3514795) (lf 909835981749305414) (lf 1140973579)) (node (lf 62125695672337) (lf 702645107706527768) (lf 62125695672337) (lf 62125695672337)) (node (lf 12617996332616565440534) (lf 122604942393356) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 68727597867109) (lf 1044912086343614476) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14295441557) (lf 1116999919636250640) (lf 14295441557) (lf 14295441557)) (node (lf 12416639129) (lf 7084369465202851627036) (lf 12416639129) (lf 12416639129)) (node (lf 6241820701) (lf 122609640030256) (lf 6241820701) (lf 6241820701)) (node (lf 8389615707) (lf 7453367392674450538516) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537361549) (lf 1116999922186387510) (lf 10537361549) (lf 10537361549)) (node (lf 8486466157489704943750) (lf 1080987063388209196) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315693605) (lf 1044950569250971730) (lf 7315693605) (lf 7315693605)) (node (lf 8658034753) (lf 1044925280483409956) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1677795335) (lf 3178821) (lf 8707691962986127622194) (lf 1677795335)) (node (lf 3825524745) (lf 9150287701274697891856) (lf 3825524745) (lf 3825524745)) (node (lf 102157552558725185994768402) (lf 8855446079352376918102) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1974511) (lf 8560199052099731406856) (lf 1974511) (lf 1974511))) (node (node (lf 44531361882121) (lf 3539313) (lf 1062964968028782672) (lf 44531361882121)) (node (lf 16443187379) (lf 1134990677302935576) (lf 16443187379) (lf 16443187379)) (node (lf 1761433) (lf 1004410478975811604) (lf 1761433) (lf 1761433)) (node (lf 139104664461525) (lf 8707745985290935238668) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12282159251) (lf 1080971123154092056) (lf 12282159251) (lf 12282159251)) (node (lf 1126002723126591642) (lf 8043735265026314502172) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1135030266232520860) (lf 1004418177973239864) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 68727732084845) (lf 8707854076080038838292) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 221207) (lf 963875884313002048) (lf 221207) (lf 221207)) (node (lf 99740291233317385788735498) (lf 8043744286519220420662) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7047274567) (lf 6124949611188743929864) (lf 7047274567) (lf 7047274567)) (node (lf 3187075) (lf 1044926379994775590) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335435) (lf 3490073) (lf 8707691958588081111082) (lf 1335435)) (node (lf 2214830105) (lf 981901280086278228) (lf 2214830105) (lf 2214830105)) (node (lf 5436383245) (lf 9298113881832055013440) (lf 5436383245) (lf 5436383245)) (node (lf 136905372803301) (lf 6272631650169745866760) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11476770955) (lf 3457359) (lf 9002956965054864048184) (lf 11476770955)) (node (lf 1053944578863022218) (lf 7822284257551779889168) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 46734814781461) (lf 1004403881100640264) (lf 46734814781461) (lf 46734814781461)) (node (lf 111225898279994892218925104) (lf 8707529812508821061644) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 3422724115) (lf 3408255) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407855638) (lf 9150512885654113337368) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439131) (lf 1004410480049553444) (lf 121510733439131) (lf 121510733439131)) (node (lf 16577781943) (lf 6272631656766815633428) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416393365) (lf 1135014318951071772) (lf 12416393365) (lf 12416393365)) (node (lf 12953526433) (lf 864793387331960876) (lf 12953526433) (lf 12953526433)) (node (lf 1153045214564941984) (lf 909835982755938374) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445872513900345131228) (lf 882795691481890852) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 9463472261) (lf 3162411) (lf 1098979471933243440) (lf 9463472261)) (node (lf 15100813465) (lf 1117012567442522202) (lf 15100813465) (lf 15100813465)) (node (lf 61028197556295) (lf 8855392031758801862734) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846250187) (lf 765686706665242632) (lf 16846250187) (lf 16846250187))) (node (node (lf 3020038157) (lf 3359067) (lf 1044942872669454404) (lf 3020038157)) (node (lf 16040419495) (lf 9298113855443775946768) (lf 16040419495) (lf 16040419495)) (node (lf 16443482325) (lf 1004384090159480844) (lf 16443482325) (lf 16443482325)) (node (lf 16846332147) (lf 8560036924712169029644) (lf 16846332147) (lf 16846332147))) (node (node (lf 46731190542357) (lf 864780748316999696) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515577) (lf 9298239960631389061144) (lf 1515577) (lf 1515577)) (node (lf 68725718605909) (lf 1062972118746890278) (lf 68725718605909) (lf 68725718605909)) (node (lf 16712130745) (lf 990873288056373268) (lf 16712130745) (lf 16712130745))) (node (node (lf 12550627475) (lf 136350381572140) (lf 12550627475) (lf 12550627475)) (node (lf 1026937276495052932) (lf 1135020364117164076) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925283) (lf 1098989367538212938) (lf 1925283) (lf 1925283)) (node (lf 2056431) (lf 9002839860469435924516) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4765048839) (lf 3391803) (lf 129749620490288) (lf 4765048839)) (node (lf 125355399856260) (lf 7822104113566684741648) (lf 125355399856260) (lf 125355399856260)) (node (lf 62127843434513) (lf 8855419056655101018196) (lf 62127843434513) (lf 62127843434513)) (node (lf 138554573168874) (lf 8117396129536604045320) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 5301723143) (lf 3260771) (lf 990902974870585418) (lf 5301723143)) (node (lf 62126769446929) (lf 8264843990133075312664) (lf 62126769446929) (lf 62126769446929)) (node (lf 16577650899) (lf 1004423672578670604) (lf 16577650899) (lf 16577650899)) (node (lf 13724918087124272316500) (lf 7453313345080875483148) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 7822122132367603810436) (lf 107212584615960) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953526425) (lf 7600923335263932383260) (lf 12953526425) (lf 12953526425)) (node (lf 139103322218715) (lf 129749620613168) (lf 139103322218715) (lf 139103322218715)) (node (lf 8255135803) (lf 9002893894868871446548) (lf 8255135803) (lf 8255135803))) (node (node (lf 10805813389) (lf 954870335869190202) (lf 10805813389) (lf 10805813389)) (node (lf 15637995657) (lf 1135039055815114796) (lf 15637995657) (lf 15637995657)) (node (lf 15906709733) (lf 1044956066809110620) (lf 15906709733) (lf 15906709733)) (node (lf 17249050873) (lf 9002956954059747770404) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 9739988966106397196292) (lf 3342661) (lf 8707908135768241799218) (lf 9739988966106397196292)) (node (lf 3288637449) (lf 864770297587662864) (lf 3288637449) (lf 3288637449)) (node (lf 120410953392339) (lf 9298239994716249522262) (lf 120410953392339) (lf 120410953392339)) (node (lf 1958119) (lf 1062924286098538504) (lf 1958119) (lf 1958119))) (node (node (lf 82209907356971112272592904) (lf 3252619) (lf 1098999263142838352) (lf 82209907356971112272592904)) (node (lf 16443138213) (lf 9150404799263056248856) (lf 16443138213) (lf 16443138213)) (node (lf 15101239449) (lf 122605479264276) (lf 15101239449) (lf 15101239449)) (node (lf 9298276040563618513108) (lf 8117477196528920117260) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14429905047) (lf 107212853051420) (lf 14429905047) (lf 14429905047)) (node (lf 1532061) (lf 8043744272225569259548) (lf 1532061) (lf 1532061)) (node (lf 794719) (lf 1004411581708681284) (lf 794719) (lf 794719)) (node (lf 14020102025499227619420) (lf 9003074038853966594068) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 188431) (lf 1008913531800387648) (lf 188431) (lf 188431)) (node (lf 981897982089117834) (lf 8855301948771138011194) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577798375) (lf 7231754255613330292744) (lf 16577798375) (lf 16577798375)) (node (lf 3285391) (lf 828753596270444582) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 286739) (lf 3440913) (lf 8560172046994641551398) (lf 286739)) (node (lf 1319067) (lf 1135014321366990912) (lf 1319067) (lf 1319067)) (node (lf 6241787979) (lf 7822347334334842257472) (lf 6241787979) (lf 6241787979)) (node (lf 16577781959) (lf 8707493781512778776584) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731907717) (lf 3293511) (lf 8560172056890246201400) (lf 9731907717)) (node (lf 3825606665) (lf 1080943082922672144) (lf 3825606665) (lf 3825606665)) (node (lf 120410953375891) (lf 9150666047623862812768) (lf 120410953375891) (lf 120410953375891)) (node (lf 62129856913457) (lf 8707854069482969071624) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 79724190736521) (lf 3539321) (lf 9003002015344788996178) (lf 79724190736521)) (node (lf 12416491669) (lf 7822284261949826400280) (lf 12416491669) (lf 12416491669)) (node (lf 1843353) (lf 1044916484390510612) (lf 1843353) (lf 1843353)) (node (lf 8121147447) (lf 990868890010124300) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330320810210796666888) (lf 878307490923020316) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16980123805) (lf 8265123215508996046876) (lf 16980123805) (lf 16980123805)) (node (lf 1827035) (lf 122608700489796) (lf 1827035) (lf 1827035)) (node (lf 16980599021) (lf 8560036937906308562980) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 1089541) (lf 3490077) (lf 97861903990832) (lf 1089541)) (node (lf 4362346521) (lf 1080980471888609364) (lf 4362346521) (lf 4362346521)) (node (lf 6241689613) (lf 8265123235300205346880) (lf 6241689613) (lf 6241689613)) (node (lf 1925227) (lf 738665111048454152) (lf 1925227) (lf 1925227))) (node (node (lf 13624369291) (lf 3342673) (lf 9003074058645175894072) (lf 13624369291)) (node (lf 59926403964965) (lf 9150449830861283524624) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327135043605) (lf 74773166686216) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507124990184) (lf 6567779557548658819084) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 14161191059) (lf 107212584542232) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669479) (lf 9298113859841822457880) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675210) (lf 90166329475108) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 66528440393785) (lf 8117306064141126238228) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 6789122479188201341064) (lf 116553870049315) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 581699) (lf 954868679756480556) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 1062972120894373958) (lf 1892581) (lf 1892581)) (node (lf 1007727) (lf 1044925280483147812) (lf 1007727) (lf 1007727)))) (node (node (node (lf 11074117765) (lf 3457325) (lf 1044942872669356080) (lf 11074117765)) (node (lf 303139) (lf 1117015865977405536) (lf 303139) (lf 303139)) (node (lf 113813078204559) (lf 9298122896727891165262) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389501035) (lf 909801896485978120) (lf 8389501035) (lf 8389501035))) (node (node (lf 702640716170477700) (lf 3539291) (lf 9002956971651933814852) (lf 702640716170477700)) (node (lf 15973269646) (lf 9298122862643030704144) (lf 15973269646) (lf 15973269646)) (node (lf 121510330671253) (lf 1004403881369075724) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846315731) (lf 8707628891700623392780) (lf 16846315731) (lf 16846315731))) (node (node (lf 10182981046450943836164) (lf 954870333050617872) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 8120639543) (lf 954848888547016732) (lf 8120639543) (lf 8120639543)) (node (lf 6510321749) (lf 107758515421232) (lf 6510321749) (lf 6510321749)) (node (lf 141303956185273) (lf 7453313349478921994260) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1286173) (lf 878307492667850806) (lf 1286173) (lf 1286173)) (node (lf 12027736546106338197510) (lf 1135023662652096556) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1876069) (lf 127550328922192) (lf 1876069) (lf 1876069)) (node (lf 2105473) (lf 8707745998485074772004) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11208351879) (lf 3375425) (lf 1044956066809086000) (lf 11208351879)) (node (lf 3288653861) (lf 702640709660016656) (lf 3288653861) (lf 3288653861)) (node (lf 12396716473473078771728) (lf 9150666041026793046100) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7584211047) (lf 882780299124572168) (lf 7584211047) (lf 7584211047))) (node (node (lf 1171595) (lf 3285391) (lf 9002956974950468698186) (lf 1171595)) (node (lf 12282388627) (lf 837753097467297816) (lf 12282388627) (lf 12282388627)) (node (lf 1761493) (lf 1098955282677751820) (lf 1761493) (lf 1761493)) (node (lf 16712114419) (lf 9002839847275296391180) (lf 16712114419) (lf 16712114419))) (node (node (lf 5838675991) (lf 864774695835664408) (lf 5838675991) (lf 5838675991)) (node (lf 1531963) (lf 8855301932278463594524) (lf 1531963) (lf 1531963)) (node (lf 139103322218709) (lf 122607492530226) (lf 139103322218709) (lf 139103322218709)) (node (lf 16846315739) (lf 990873288056635412) (lf 16846315739) (lf 16846315739))) (node (node (lf 14832345237) (lf 1116999922454822970) (lf 14832345237) (lf 14832345237)) (node (lf 127556637982856) (lf 9150449851752004452406) (lf 127556637982856) (lf 127556637982856)) (node (lf 15906676933) (lf 1062977062656868447) (lf 15906676933) (lf 15906676933)) (node (lf 17249018081) (lf 9003056033251550101540) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1204357) (lf 3178773) (lf 828755793683021866) (lf 1204357)) (node (lf 1269911) (lf 1008919577168183374) (lf 1269911) (lf 1269911)) (node (lf 7315480645) (lf 8855365002464456196160) (lf 7315480645) (lf 7315480645)) (node (lf 8121032807) (lf 7231790284410349322248) (lf 8121032807) (lf 8121032807))) (node (node (lf 1138699) (lf 3260747) (lf 909828285167910968) (lf 1138699)) (node (lf 1400875) (lf 7822239221555506102288) (lf 1400875) (lf 1400875)) (node (lf 8929206032956583854226) (lf 630578720997998600) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 62129722499121) (lf 6051198665889813790732) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 79724123619464) (lf 3391869) (lf 9003074085033454960744) (lf 79724123619464)) (node (lf 2007205) (lf 8855301930079440338968) (lf 2007205) (lf 2007205)) (node (lf 51133398278219) (lf 1099000914557960212) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130803) (lf 8117513225325939146764) (lf 16712130803) (lf 16712130803))) (node (node (lf 10330428900450345582600) (lf 954870333855924252) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 516155) (lf 9298167905236374257692) (lf 516155) (lf 516155)) (node (lf 12987084341976450695248) (lf 1004423676336767044) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 141304224653533) (lf 7231889378995314442276) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 4630585349) (lf 3440927) (lf 882806686598234160) (lf 4630585349)) (node (lf 6510092321) (lf 1008923975214694486) (lf 6510092321) (lf 6510092321)) (node (lf 12249052440094292082700) (lf 9150593972437638709312) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 8255266859) (lf 9002749773083725561864) (lf 8255266859) (lf 8255266859))) (node (node (lf 1140957195) (lf 3277139) (lf 7748542345840383574084) (lf 1140957195)) (node (lf 59926672416781) (lf 8855364976076177129488) (lf 59926672416781) (lf 59926672416781)) (node (lf 14295916693) (lf 1004423672310235144) (lf 14295916693) (lf 14295916693)) (node (lf 1990771) (lf 738667310071709708) (lf 1990771) (lf 1990771))) (node (node (lf 14161240211) (lf 119859854393379) (lf 14161240211) (lf 14161240211)) (node (lf 135801968418967) (lf 9150548914451132366872) (lf 135801968418967) (lf 135801968418967)) (node (lf 9224371956382669815962) (lf 990882084351082532) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 13872528070710259515448) (lf 747678905225494548) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 6107127827) (lf 119859854393388) (lf 6107127827) (lf 6107127827)) (node (lf 1630403) (lf 1080969471201902636) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 945866978798223434) (lf 1876131) (lf 1876131)) (node (lf 909407) (lf 8707664933691781955620) (lf 909407) (lf 909407)))) (node (node (node (lf 13221798021) (lf 3309875) (lf 111056043720752) (lf 13221798021)) (node (lf 1351843) (lf 1135039060579942512) (lf 1351843) (lf 1351843)) (node (lf 1071978770998018190) (lf 9298167932724164952142) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7584194605) (lf 1062924286098276360) (lf 7584194605) (lf 7584194605))) (node (node (lf 85771370446980) (lf 3440993) (lf 8707908145663846449220) (lf 85771370446980)) (node (lf 7583703085) (lf 9150593946049359642640) (lf 7583703085) (lf 7583703085)) (node (lf 1761367) (lf 909804096918732812) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 909804095509233676) (lf 2007157) (lf 2007157))) (node (node (lf 117108525670547) (lf 1008913528579162128) (lf 117108525670547) (lf 117108525670547)) (node (lf 66524816023577) (lf 1080949679992438812) (lf 66524816023577) (lf 66524816023577)) (node (lf 6510321693) (lf 122609103093808) (lf 6510321693) (lf 6510321693)) (node (lf 2056315) (lf 8560117993903508357140) (lf 2056315) (lf 2056315))) (node (node (lf 10478164982626875817996) (lf 1008913531129298998) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 13893165191) (lf 1135024762163740716) (lf 13893165191) (lf 13893165191)) (node (lf 7047258149) (lf 134148203995216) (lf 7047258149) (lf 7047258149)) (node (lf 8658067521) (lf 8560199067492894195748) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13356032135) (lf 3506497) (lf 1099005860212703280) (lf 13356032135)) (node (lf 3825606695) (lf 8043483056850111528976) (lf 3825606695) (lf 3825606695)) (node (lf 63228026216531) (lf 8855419057754612645974) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175194347) (lf 8707745983091911983112) (lf 16175194347) (lf 16175194347))) (node (node (lf 1695887) (lf 3457393) (lf 8707908148962381332554) (lf 1695887)) (node (lf 133603213598867) (lf 1008889885857513496) (lf 133603213598867) (lf 133603213598867)) (node (lf 16711950551) (lf 122605479002132) (lf 16711950551) (lf 16711950551)) (node (lf 16980582645) (lf 7748515293456293724172) (lf 16980582645) (lf 16980582645))) (node (node (lf 10268893319) (lf 963877532842246168) (lf 10268893319) (lf 10268893319)) (node (lf 12550824107) (lf 7896134290838605381660) (lf 12550824107) (lf 12550824107)) (node (lf 1135030266232520916) (lf 1004410481391730744) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16846119099) (lf 8117513229723985657876) (lf 16846119099) (lf 16846119099))) (node (node (lf 270359) (lf 954868679756480547) (lf 270359) (lf 270359)) (node (lf 7181393995) (lf 8855392018564662329398) (lf 7181393995) (lf 7181393995)) (node (lf 15369543845) (lf 1099008066416705644) (lf 15369543845) (lf 15369543845)) (node (lf 17248821441) (lf 882796790993518630) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1204359) (lf 3375385) (lf 1044928579018031146) (lf 1204359)) (node (lf 1826959) (lf 1117005970372755534) (lf 1826959) (lf 1826959)) (node (lf 7315480589) (lf 8265096213702441074752) (lf 7315480589) (lf 7315480589)) (node (lf 136905372803303) (lf 8707529810309797806088) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5033517067) (lf 3457357) (lf 1044936275599687736) (lf 5033517067)) (node (lf 90068884532266470469812234) (lf 7084387473004291375120) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327672045651) (lf 738665112055087112) (lf 64327672045651) (lf 64327672045651)) (node (lf 111225344864161882050265136) (lf 7231790286609372577804) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1204243) (lf 3539325) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 7896134288639582126104) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 1004400584444756004) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577880279) (lf 9003001976861882023948) (lf 16577880279) (lf 16577880279))) (node (node (lf 12416393367) (lf 1008913529384468508) (lf 12416393367) (lf 12416393367)) (node (lf 11806492703664705568800) (lf 1008906378532012076) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 12987084341976450596896) (lf 1062972120760156228) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 16980549869) (lf 9002776810074652622884) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 2483200005) (lf 3178789) (lf 990893079265738800) (lf 2483200005)) (node (lf 15100813469) (lf 1135024766928781398) (lf 15100813469) (lf 15100813469)) (node (lf 44535523139655) (lf 9298276011418640646208) (lf 44535523139655) (lf 44535523139655)) (node (lf 15906726091) (lf 747672310303211528) (lf 15906726091) (lf 15906726091))) (node (node (lf 1140957189) (lf 3424599) (lf 9002920942854914785348) (lf 1140957189)) (node (lf 11068532857727317475340) (lf 8265096187314162008080) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 134704470319301) (lf 1098953083654496264) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986896979) (lf 9002749775282748817420) (lf 7986896979) (lf 7986896979))) (node (node (lf 15944596496403) (lf 79169333854224) (lf 15944596496403) (lf 15944596496403)) (node (lf 1107986675685277846) (lf 8855446045267516456984) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 68725987057755) (lf 1062972118612672548) (lf 68725987057755) (lf 68725987057755)) (node (lf 16712130805) (lf 909808493555744788) (lf 16712130805) (lf 16712130805))) (node (node (lf 10537361547) (lf 131952334995500) (lf 10537361547) (lf 10537361547)) (node (lf 11953940565910645915652) (lf 1008919572671741996) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892515) (lf 1044957722653294666) (lf 1892515) (lf 1892515)) (node (lf 2105583) (lf 8117396144929766834212) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2617319431) (lf 3506487) (lf 115454224498736) (lf 2617319431)) (node (lf 1351717) (lf 6715299469142098378768) (lf 1351717) (lf 1351717)) (node (lf 5436465169) (lf 9150548947436481200212) (lf 5436465169) (lf 5436465169)) (node (lf 1135039063399416036) (lf 7231952413996934955016) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1140973575) (lf 3539297) (lf 1044943972181082182) (lf 1140973575)) (node (lf 4362477585) (lf 7084252369413516525592) (lf 4362477585) (lf 4362477585)) (node (lf 12618104422856248672278) (lf 945832893937762316) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727597867093) (lf 1062926485121531916) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10537312389) (lf 1135014318145765392) (lf 10537312389) (lf 10537312389)) (node (lf 16711622839) (lf 7822239228152575868956) (lf 16711622839) (lf 16711622839)) (node (lf 68725718556701) (lf 120952655151152) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389615675) (lf 7748515297854340235284) (lf 8389615675) (lf 8389615675))) (node (node (lf 14832345243) (lf 1135014320695902262) (lf 14832345243) (lf 14832345243)) (node (lf 1630405) (lf 1117015860944044076) (lf 1630405) (lf 1630405)) (node (lf 7852564549) (lf 1062964968028889170) (lf 7852564549) (lf 7852564549)) (node (lf 8657969249) (lf 1062939679261327396) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1140924421) (lf 3195205) (lf 7453367409167124955186) (lf 1140924421)) (node (lf 7046897703) (lf 9297861653864642740240) (lf 7046897703) (lf 7046897703)) (node (lf 102158438002440724053245970) (lf 9150593984532266614870) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040943823) (lf 8707773004689676255240) (lf 16040943823) (lf 16040943823))) (node (node (lf 44533509398541) (lf 3178869) (lf 1098993765584617552) (lf 44533509398541)) (node (lf 1466533) (lf 7084369463003828371480) (lf 1466533) (lf 1466533)) (node (lf 16711868569) (lf 909808494965243924) (lf 16711868569) (lf 16711868569)) (node (lf 16980549861) (lf 9002893890470824935436) (lf 16980549861) (lf 16980549861))) (node (node (lf 14429642899) (lf 1116999920173121560) (lf 14429642899) (lf 14429642899)) (node (lf 1581243) (lf 8265096193911231774748) (lf 1581243) (lf 1581243)) (node (lf 1135028616763703452) (lf 1062950674377728056) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 70926889558125) (lf 9003001981259928535060) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 221199) (lf 963877535526600768) (lf 221199) (lf 221199)) (node (lf 129207314800843) (lf 8265105215404137693238) (lf 129207314800843) (lf 129207314800843)) (node (lf 7047274535) (lf 6272523563778688778248) (lf 7047274535) (lf 7047274535)) (node (lf 3219847) (lf 1062940778772693030) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597579) (lf 3522841) (lf 8560172049193664806954) (lf 1597579)) (node (lf 2214830097) (lf 1008922875703066708) (lf 2214830097) (lf 2214830097)) (node (lf 7315628113) (lf 8043744292016778559552) (lf 7315628113) (lf 7315628113)) (node (lf 16175145189) (lf 738665108900970504) (lf 16175145189) (lf 16175145189))) (node (node (lf 13624254603) (lf 3490127) (lf 8560280143281303289912) (lf 13624254603)) (node (lf 26941055131685) (lf 7896071233846752313360) (lf 26941055131685) (lf 26941055131685)) (node (lf 64327135158293) (lf 882780300131205128) (lf 64327135158293) (lf 64327135158293)) (node (lf 132507192107241) (lf 9002677717688710758412) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5570207763) (lf 3441023) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407757334) (lf 7896161310237346398232) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139083) (lf 891802892548751396) (lf 138003542139083) (lf 138003542139083)) (node (lf 16577650871) (lf 738671705970737172) (lf 16577650871) (lf 16577650871))) (node (node (lf 101715631349897) (lf 107214866432044) (lf 101715631349897) (lf 101715631349897)) (node (lf 17248559289) (lf 954865381221548076) (lf 17248559289) (lf 17248559289)) (node (lf 942181) (lf 108858027147334) (lf 942181) (lf 942181)) (node (lf 1056887) (lf 909817289648767012) (lf 1056887) (lf 1056887)))) (node (node (node (lf 10000343173) (lf 3244331) (lf 909834881834975280) (lf 10000343173)) (node (lf 12953329809) (lf 1135026965952036954) (lf 12953329809) (lf 12953329809)) (node (lf 43435743043599) (lf 9150539936938691559502) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846250155) (lf 8707628889501600137224) (lf 16846250155) (lf 16846250155))) (node (node (lf 1946263557) (lf 3391835) (lf 1062957271447371844) (lf 1946263557)) (node (lf 16040386703) (lf 8043744265628499492880) (lf 16040386703) (lf 16040386703)) (node (lf 14832803989) (lf 738667311078342668) (lf 14832803989) (lf 14832803989)) (node (lf 16443662547) (lf 8707610877302113878028) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182728842672787832836) (lf 878307490117713936) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4362543159) (lf 819740897712635932) (lf 4362543159) (lf 4362543159)) (node (lf 51133398294557) (lf 882798991828877354) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249018101) (lf 1044916484390125588) (lf 17249018101) (lf 17249018101))) (node (node (lf 14698111123) (lf 136352529055788) (lf 14698111123) (lf 14698111123)) (node (lf 1630279) (lf 963886874261880876) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 115455096930384) (lf 1990851) (lf 1990851)) (node (lf 2023663) (lf 7453367401470543560740) (lf 2023663) (lf 2023663)))) (node (node (node (lf 9597689991) (lf 3440955) (lf 134148203872304) (lf 9597689991)) (node (lf 1368103) (lf 7895891089861657165840) (lf 1368103) (lf 1368103)) (node (lf 7584096337) (lf 9298140914424935563348) (lf 7584096337) (lf 7584096337)) (node (lf 138554371817700) (lf 8560117987306438590472) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 9731956875) (lf 3309923) (lf 1044946171204337738) (lf 9731956875)) (node (lf 1466419) (lf 8855139800492854706200) (lf 1466419) (lf 1466419)) (node (lf 16577650887) (lf 1044912086343999500) (lf 16577650887) (lf 16577650887)) (node (lf 13724936101522781798484) (lf 828739302619283468) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1237015) (lf 819744752580083736) (lf 1237015) (lf 1237015)) (node (lf 16711688377) (lf 7822284264148849655836) (lf 16711688377) (lf 16711688377)) (node (lf 123709890977949) (lf 134155384815664) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980599027) (lf 909808493958610964) (lf 16980599027) (lf 16980599027))) (node (node (lf 121506840682637) (lf 963877535123947578) (lf 121506840682637) (lf 121506840682637)) (node (lf 1908933) (lf 1135043453861691436) (lf 1908933) (lf 1908933)) (node (lf 16443580645) (lf 1044957723861254236) (lf 16443580645) (lf 16443580645)) (node (lf 17249050865) (lf 8560280132286187012132) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 84122371432583) (lf 3162439) (lf 7453367412465659838520) (lf 84122371432583)) (node (lf 7046832165) (lf 927820693310373904) (lf 7046832165) (lf 7046832165)) (node (lf 133605092925651) (lf 9298276023513268551766) (lf 133605092925651) (lf 133605092925651)) (node (lf 1958095) (lf 1098953083654373384) (lf 1958095) (lf 1958095))) (node (node (lf 82209907429028706310520840) (lf 3375481) (lf 1062977062656868432) (lf 82209907429028706310520840)) (node (lf 16443138197) (lf 7084387477402337886232) (lf 16443138197) (lf 16443138197)) (node (lf 2040021) (lf 945837291984273428) (lf 2040021) (lf 2040021)) (node (lf 2023543) (lf 8560199054298754662412) (lf 2023543) (lf 2023543))) (node (node (lf 7896026202252887867526) (lf 878301993364799516) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2072763) (lf 8265105201110486532124) (lf 2072763) (lf 2072763)) (node (lf 778331) (lf 909834881834975295) (lf 778331) (lf 778331)) (node (lf 14020102025499227553884) (lf 747687701318516772) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 516119) (lf 1080969474624847936) (lf 516119) (lf 516119)) (node (lf 1053955576127045770) (lf 9150449853951027707962) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15638257863) (lf 7453115184498247565320) (lf 15638257863) (lf 15638257863)) (node (lf 3293443) (lf 8117396146029278461990) (lf 3293443) (lf 3293443)))))))
set_option maxRecDepth 524288 in
private def p36023 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x206e481881aa4db099430282c4a4d70b0407580e3011920b64168204a4d300e41db5267a3aa0eda932c11f17cd22e646a88b890ab240c42a526380ce0862930c6750d49497e03d8e42a4bb038c92dc2390225496636e9257876e21ec47d5255823a2f9a929c81311f5494630486010e99493e2f383bca49b194c32a85c4a497070489f42bf8f8a0afc10c524980de182c1ea524781d6039c01243b7874a0eda922c0130b5a0342921c57d0fb6164a920c2cd059e2a9291fc7db0a9604f491091a3246d12361d9848ca47b038c8a2523b849e01048fb85a701a148e61278601236a002c1325237844248d60d581cca467127c86148b58fa61604916846b117a22fc48d8911119622d42c981ef09ad48c63e9854b244248be11188d7039a20a64398828a41f08bc907522d83661d742358516a457022c914c239034d165e2be8596a44f19c433785c4a44b15f43e985930e56488e467890192062402910c57d0446152c2c94af786a20d1c1a68af6a43f0d441a68968a43b3064611846b1851486e3008624a433018c90bc03f01193a262f78e88a20f3ddc866849d220d2f9e1d28039028a47541db448d8d96123257ecbe715f948568258f43093a4192246c13109192e362aa85471719484e3ef917723e61712908ca05069625da907c57d0fb6164c8c18398a41b0ec432085c4a41716d400c8264a413081c10781a6a40f0104031808ca40b18ac04885a5052a2384420c86510812f9e1a5834517cd480e1068215034d480602783bc95fb2bf419f8b10a3ff049c24751fd8026006404651fba3e647da8fcc5890b0a142a8fbc06304c947d62c38589091147ce30486050f890b8612682e0a3e308c40d351ef8766049c24651778fbe45da8f6c3b3091947ae85590b7086e43028f4c64101520a728f3c67d0cf217128f1c7ef074147868f091e31de2103c78a51e3a3c2478c2068ef4a3cb17341db51e3882647867808efd084a3baa8efc421083a102c85851dda3ba390c07a8ecaa3bb03dc07c8dfaa3b738ec72782731d15476620a8411219521ee464887a9027232440951d786a21b728eac87d102b219440a4e89809e0342740ce81094a12647414e819d02127c74451178c16445a226c58501ca11328e9c7cb0eaa192c2a0877f0d32243c48888eaa3a3038c08851cf8f9e0e5a8e6c57d0fae11942ca51cb8baa18ac125809122ca0a548e4c83d106d471e7ce868f1f81471608a880ea387467c3ee87c48e8f09048cd473b8e761d1c3e2484b812e0a5208ac9091095043e08a820b021d470611c91bf81ca04328ded1bd0bb2175486951bd9f8e17447e44f8384fa09c47c151bb9f3a09ac7f751b9a37242fc2eb9102a37317442e990c0a36f04c4248431d87220c728dac5e301a145fe1c6917ea3670ebc03480ef07a946c62f191af808e03428d6c09f07f946ae2c48177235300940da8218a34f3c7c1358f2ea34b15f42ca81cb234723348d0c91110452226444889aa33f1d843af85c4a33b08fc8cdc0e3022509767d08ff104d63922068c24f04b90336066800d01a1466604f83fea22f094488b5197a0ba103c82751918fd20d6c1d050e1a1c242fc8c890aca1c34384208840f1e15438687084291df146567338e7d081e39ca8c9c1ad0a31464620b840f1dd944ce2c580ef2265463e04f8400a31b1d9c240852aa317462c85f84271e15462e212842b1dd9462678390fb085242ea8c3c5dd0c6e196a8c2c57d045e45fc2ca918390de234e46a88d2a3030e4419f917f845e0e6a8bec045024a00928bdc75d03660daa8bcc76d22ef19bc3e2517581c608fc08545f9894e04740a3405d8bf201741e451738cea1aa28b8c7650f8945be0f480cea2db22cc48d8816a2d71fd443a51698f3619728b3c779094a1b7a8b2c24700660ac412c516383ba458608480c68ffb1ff447c86dea2bf1c7c0be8336a2bb16fc2d583bca2b71a8434f87c4a2b3127c08f8146a2af176412c5155844608142c9882b1236232a8a9c14722a320e4408c8e71021453e0b38705229b0634399914b903a235448251498ce61aa28a3c20b04120b1c3df8338a28b19d4163514387220594383831f0e664506429891b11fd44fe3b1852aa27b44f415682ab1c0d44f66f982af1c5944ee04e80c6a2731ce43a287c4a26f0ec489b46ad8c020c9403582648d4f1a9c3db86aca26f190405483fea25f000c000912e824b04940918218a26b17842f38fe4a26719fc22651318b1619fc228512f8d6a0b82896c17106aa069a895c58b089944a688f821891d30c3479c48879192221a444c91b11d121fe48488888feb1fd443f489791e2225a265c3ad099520f6484883ca24f104c822512582e60862457c7fd115d22062fa83c6909b1ff442647f78fee2202891c5e30bde17a486744cb8bd6132c1de483f91fa20fa890c10510132344330c8f1101105de0bb817b0049197633085a90cb905e60bc81750049447e0b7816d004944763b181bb0a55446e32880bd0861446635485dd0d55445e037826487330e341cc5019817203ea760cec71d820ac480c4ec7855a0aac14f8ec69f133a947d482a91f113ade7f48fab055e3ada88ac6910d1e428a889c1b703761002704c7b900ce01ac10c4df180920ef2018c0311be200a40168e8e9be300c470480331be100c60158031006e37ca888c22f072d) (ReplayFast.packedGroup 6 0x19e414e4807831a206c403532f8356073c996d1a1119a1642995c83b10f94ca64048596a64f084c0d353258eba0fac28c5323872e4c86957818ca63f1dbc297531d827a062298dc52f0a5a11f42bc53198e1a05ac26c53178356154411188cd234202ec0e753158472042a989c171066d4c467578ec5053e3b42987c04501914c361cc92d1020106f63b481bc85df038408941bd837a0bbc1ba52e58c961f2c2ac81ad0eaa0fac3bf92e50a314c2e412881b03114c263bf88299052245a983c0e502254c161588ec4a60706cc3ae836ca60305c419c52ff8116496a97ec3cd0b890f76072844f0d560f7408952fb8f9a153432892f9a532165297bd2d107314bd60b3818ca5e708dc2b5859c903320640c352f1837614b2977c66908854bb6108810ca5d706b42a292e98eaa1462973c3db02254b964328914a383022c8e052e3845a19a4970d2b10d314b7e0e1876f0a594b761e59130a5b704f40e6469d86da0a3c16246978d3a1e8434b52d984424b4a96bd2cd25ab21bc4698596a5a71f641cc52d1901621ba967c0e305894b363ed8398a597468c0e752c981c64a92963c7db0732460c2ca52c5802a0a72961c8ef0d354b060d581cea5571f6c95552bf807a4af604f80cea577106c76652b9839e468c2ca52b78ec614b295ac87111e94ace120859c8573030432782b89033468440c52b1a54e165a957c81d10dd4ab60c88218a5570d2c43952a98cd21a6a953c8d311e54a9633a82c4a54719fc16252a1902a20d2406c103101a1a6a94fc8af10f1145e3aa8516a53b10447e0529ba4fa4a663bf929791f2233294ac80902054a4e13c8fa6a303059c8c0529190de234c921528f90f620ca946c80111954a2e03d80b90209017e02f806104314a263ff8832a50f1774312528584760e82890c46522424732941c20511c14a0605d864b0f96087c936c1010d32203640688f4a48319cc227522d802a023290fc5d724b1484e47385a4a423177490d52058ce61a8a8fdc75511e1479606c8102a3b319cc35551cf9f3a175c7d551cb8f9a46962a8927ca327126c79a518b9bf2393c1548e3ca31323bc34c51858cea0b0a431c36d10c6235a8c0c81b031945de3be85d10efd208e1118822a2cf09449095163849648128aac57d22a9455e128926c916b1c1445a514384a247ea888c2232349406612892469f073e0c8dd45938fa6164a57ec5d122cd2bde1c6918492470d248a14921a316462248fc21f203124761659240923715fc9164919882e4762488c02f23c91d863b09176921f487c90843bd87620ef2485caf715f924261c691ce92070ac48e5484b8c62212a47ec7ed0d5123c62bf919291030e9c44048d5806e455a464c7db2301231601e91628bf300e42fc439b871a0e6a14bc24b052d0a56125829487eb0ea41fa45958afa16521e1c3a707850f261d383c8863f0e4418f431b87220c6a12cc24704b10b8e12682e290e70e348884397871a0e5a1cac38d072911de1d58476878b0e9c1e243c7874e0f1a239c3ab08e511ee1d5847a88eb0eac23a45158afe145228cc57f0a31110e2c184428a2715fc289482f90e620ba438c87310e1218e439886290b321cc42c481f90e6207a406c8731019081646a8204904f2354413489991aa226244fc8d5113d219646a88c490172354405481d91aa2072004c865001120ee432883a90072194401485190ca21423ffc8c90ffd23be47888ee913b23c444e484791e2211a45bc903116d23e6488890e917f244445f48959222225242ec91110b9210e488884291bb246c46e48019236200245ec91b117922ce48d88b29137246c44d485b9236216a429c91b10a5239e47388f8914b23f4452488d91fa2232336c90b0cd9228e48588a291b3242446c47f392121fca454c90911511ec649187b091cb24743d848e192421ec246fc91f0f61237648c87b08cdb239433645a591ba169246dc8db0b49236646c85a4906b23842d2483391be1692102c833040920c64188204905f20d4102482b905e0812400c82b0409002640080088fff1ffc00447fb8ff600223fcc7f900111fce3f98008a4ff0134263927686d70e3c1b5436d871e0db228bc57f0a2d135e2c084d689ab160426a44d98b021362220c583088111e61d58478a4fb15f42c9458f8afa163a2c8c57d0b21493e1d6924ea497161c9255243845e490a89fc587227d478e12191e2a3ef09448fb4df1875a37c2900c3ad24014836129920ca3ff0ecc8ff51cd845a47328bfc7db22fd49ee11f91d0a35b0ec48d651b78d9646da8c7c3b1231d45962ea9164a2f70e3c8bd51998762466202ec3a700b94576024915ca31b161c8c651358bde44d288ec565223911462c58450a4f30ec46f845278b0e149a93bc3ad0779100e1d8840287fb0ec41fe43fb87620fea225c58b0895113e2c5844e89130ecc244426584a2099214ec253053912461d9849089170ecc24544e38b12138a178c25505e10f561d783d487ff0ec41ff440187621002247c3b3091d14be2c3852e8a57161c29545298b0e14a2296c5870a59444e1d891128b3b16142ce5249875e4922905c5e9235d47d61d991f4a3d3094c8f445c38b86482a356c2510d59132e02684caa4eb19d43555273823a0b848e28146904715f42c988cd1222208c1c781ab22aa073c06980ab021549c60c4926f919e)) (q (ReplayFast.packedGroup 6 0x4d92149c1cf26c62422148c29105264a22a52c7972949529e2ed803b04b152962f294a38c6e197aa50c871120d527e171885110695276438839aa9371f541cd5499a4ae1b7aa4bc5a90b721bf2a35c2e128d6213aa4ac57709f215d2a49c7f3101d52460c28be6a91f0054065548d801e006c064548b8f36197a936c64b24d91b7639486dca9131afc8f6548783c6033aa33c5df0e821afca334887910e20caa42c7fd1109520e1a4834f172152062d8865ea8ff002c068547d8b62195aa3dc5e50dfa16e432b54798b4e16c432d5477a2960622a3ac7970cad2fc619f8bf0a8e718dc8cc54718bca1e5437e546f8a361222a36c4a724a912e635f8127097247b2323c64711b151ae43d83b6a8d3003c93b54678f321bf2a32c8af1109518e52b834314b151865668453155d517e31b918ea8bb0054064545b808a079495e43c38bea0f0aa2cc51b231d513e2f5944ea8af215c40e8188a8ab12ec927545387122d0aa28c6bf0df9513e2628df0a89b1f24491544b8c6e195aa24c5d723ad511e19f8b9aa88b0d1c5c8544397620d045cd54418d6a0474a2082e1109e045440988f7028a0d3c36e544186860d0492951d78d6a0474a2082e1109e045440988f723ae0512a20c345068e494e0a292530db950fe2fa83c980b20f22a1ec4db23dd50ee2f584c12873010c93b54378d6a1b72a1ac38f0eae2372a19c85310cd50c6129825105851b2623583eb0a764392362c6c90d891dfe3ab877ea85f02ec10f81cea85b1fac959542b8c861aa2a14c8af0b494bf61fb92fca84f1ed43df86a4a84b1c140b384d8a847234c432859503da14629d2c22d01b24e942cb54218e0a059c3e982290312205c40e88b3120a136439983bf283f18341f3541d83861dbc29553a18f9a4e82a0dc0df01c2009203fc08500fe0092968d2d1073550660d5875706d54e461219390a82f14d41f5845321b938263db8e09058d4d86116845b26c15056386816b063d4fe61bc9330a79b08fc071927b27f20b1416087b707420e0c9e648238aa21f340b28822a82715440e7541182ce1c1426b540f86ee0a72a06d06d1d1609f47f2540b85023e9aa04c5db076d501e1af87e907415016a02828904f63f92a02cfa9050641b2a01d3ff28063ee413e9038a8070a2ca00c2851f354ffe7218e5f04fe38829fcc38327f121662cb93f510b2235a9fcc23f01c649ec04e93fb057a094c9fc8353276e0e843da8377053a16ec9fe803d23394ff60bc802505ce0cda9fdc37726614fe693d809d01c60ddc998829d0b62099400580cea2fb0274129917ca7ef088c0d6853925974b2c93e53df86924f7a431c1ab04464d143ab8862a7eb0d240b28707063d4fce9f982b1055e3e9a9f9ced5055a3aca9f8d3f11d960ab475453f185620abc7cd53ef9dca0aac7dd53ed9fca41b41558f18a44b1b5c91252a98c264aa29f5c64d0f014fa60be84e2a7cf1d5497c53e5845206329f1c7050e5d4f860b2816717294f7e0b293cea7bb478448c90b1085243aa097c12f025608629edc167279d4f66327864b17bd4f5e2a6854f0a6a2e229eac15f03194f4e2a6854f15c54f462a6854f0a8e2dea9e7c7d3266708a499953cd86a6455c9e5c00b002a033a9e4c35d034d2ac69e48acf08a62ac29e4c46108ae31329e3c1b904314f162af859ca6df03b4339936ea7871ecc3b4876d2232171261fcc3f08b62aea9e0c67f01de113a9dfd3bf17b54e5e0b59396a77f2f5c2328a88a59b08bc96651898ab2192c3e5822308be4d148c492f8a77b02ec10f846127714eee06c821f08b64ee69a2880902014ede0758261058d20c64188100a76b08b49948102a76700f4063528d8afa059c9468596a73319fc9cc53b185824ebe109833aa75b18fc14e53ab8eaa1dfa985d30b03a54ea605d9308a74f0b0414c817885db0bb492353a58886227446853a38a9208a49d0d27d252e1df29cfc8590f614be63e692f8a73b491c163539b87660ec4294539981de0b1a9cbc70d06394e5689991e925454e4e0df8218a7231fbc2ce538f8f661edc9c6c52d2717084489553899052073a984c1ab0eae4c240e752998c9a0b5423287cd239a4a648c4c8d10f4e46229c3cf0705563f4a9c2c28d0d354e0e414877ca703084429652a381de4a8a9bfc23726814df61f286aaa6431f3c990839aa6f70124927405f80be02329bcd29724f94dde1088112a6eb206c435839aa4df088c09e926f24414dce8d081cea58f08bc9635197a32e41029b8c8b7119d4dbe1e7844ea6db3dac88184a7093e42fc87a915d26d713b42445369827a072a9b3c8bf11994d961cc81cf26c7209c437536181b20402995d32b076d4d7e45988cb0b2d4d7606191ab818a46aa0b1c16302c20b8442687fa836f06d40db8024a6b705940c648318cc220c29acc59724df49bc0c753579da63b342068ecea6ab104482453538e2e1f12362c6c50f894d469a88427082a40fa9a8d045082241429a7c7f3106e09629a6c7cf07314d2e10f931726894d264009347919616429a2c5510f9a16529a1c1ab0eae0db29a0c7eb0b393b161558ec4a67f08bc3ed8596a24b1624892533b8f9e4cea99ec7ed0d554cee1cc877f267323e4434530d84560b4405e930ca5e71f84979533781a607dc34e533591a6163a999c59724de063294cc7d725324732998c2c1058e) (q (ReplayFast.packedGroup 6 0x1a4aac5c2730512400aac4c0e32b0f08cc0895585813a032aa49d493028d560e3488fd6ab030f842f8557f807a032aabec039094e1ad490f539f82ce4cca6dbc6b5094e00e490f8725273e36daabdc4ff178555e635a811d05c555de119810aaa2b0474a8a54d385ae2eba8a9c03322a54d661149358a7871ef49e1528d84524a32945c21f2515458e15491628dbb172c36e53f38f92534a9f3c53727cd4e9622d93a4a7db4fcc9f653eb8f964faaa09c22328254e8e3e693a292df088c4b755758b9a49a2a29c38528a54f2611d93c89c1303ac704532583664c922c9c57d0b2555ce3e98922aae31fb41d0543d895e50f29e2c23727894d36110934ca68b088c9a24911874a2442425c24b1095235612388d490e71f6c439556f808246d2ab6c0e5248144762c3911caad7081c108811081ef03dc07c8df2aad300440099226aacf012495e5565a80609ec1448e2aaac7146c20055618bf617f43e255598ac65562aafc707063955762af937eaab7027404c82c4aab311f4aabc1bb0a555556107820903d501a60348218aaa701c43a685ed2aa3500ca05c287051a502aaa7c23301c20862931d1f304ca05bc931554d8b16039410c554b844e0622305c251075e182c8cf496f8a7249f24b6c96d12de1712aa4c57d0b0231daaa3cc0b08b230a2aa2c6770b892bde3ed8af6aa8719343e58698a5b30b4c96c55418d821bf2a9fc09d053954f63db87bd0f394e4e2c3939286c71fa41b1553b84820442a9cc07b150154de33494e48d3b06a4108869caa6b088c0e655338446073aa98c221258154a63e993e2a8d351a424543ed874e1fd446c83ed2961545635a82e0a6bf1f4c114935f2821541e45988feaa0b0c3ca828d1505120c1468c550584fe0a0c1828d44a7ef1f4c9fb5501987a318422d8ab8a393091c46a91c9109553762f694dca9d7078c98754e187120332a6ec04101a1496643a83b6a2431acc2e68039093a49626e4c29d058936de01c83b710ea045408e82e127ea2f9a6d3c5b90b56197a685c4051b8933e6260937a998f33841838db719d917de02484c124ed0c1e66383070bee16142c3858b235a33e46d38d0b03d215c425d840f19e9369e0f485850b0e541a6b6c1e50b0a161c25f8570998f17dc18381e50b0a161c2b884bf0bed0c1e1d58cbd060e331a6a1c22d224134160cd9514998f331ca6e8ce08bef0c342fb83ab0b0e162c65e8d0b1a0a46b42098cf88bef0eac186920b19790eae6d394db1b4e0eac2fb8d6d1b9212ec6a14d6d875617dc6b64dc9885253dc67a4d6d885634126a1c42919e934f625994e08bef0eac6d38d3d0852108c6c343ab9b4e338468583ab0b9a34f46cb43ab99c2369c68595051bb2540c6a185f70b0e162c1fd86271a7a365c01a83ab10ea0edc213849b1b92378a1d5c24b075534f626194f68bef16242c585f70bea34f21d5c3ab11b21ae43598d6d05fe37ba900c5ef240137262648dee9b4f369ca9494eb1b91369e6e484bf2a5134f66d392491a7913260f385850b0e1324a80552f8c720a72a6fc4b529bd4a4611787db25220e6aa96c19d2a2954ae25d94d6aa53372467c95290976535c20b8d0aaa53104467a54e7897615c26e4cdc929ce10542108dacaa4f205c0c65525903e1ec2a91c00d0539548622d80d92769539ea908db30986539aa90cdb32a42539c927c04d249d548620b8de2a9cf10446c74de9855635226efd2a70d313726682841519f136de13f8cee9b27161c2c591ac99c333846c994e71b6e10146e44ce19b92377c670840b084637a26efc5870b1646b46db84071bbe543625d950caa3f08a4a8ec7d324fa546e9118732aa331b7ca7fc1c729fd37a66f48db6aa2f1ad436f5515897e47e2a89c16704521f34938927caa230d448a7550f8b520a7202bc0570fe554362c285872a1707a42b854698b5651a23fec7fd10f152062d39480aa13179c93f55078f3615d2a82c5890b0e162c1fe83fb003616e424855038b0e162c0548641080554063cc85729bd3536c6f454ff8ee615d2a7ec4d309a210fc21e9282a4cf03d421b8a5a8283047c9338140a9f716142c3857129f30e242b754f78b0e162c1fe83fb001a16a493b54f588be2c6aa79c7a10b2953c606d80dd0fe553be4808732a36f16242c391b6a9db0c143ce54eb8b0e16140f38570a9d3047c3599288a9cf161c2c591ad29b633842148de8a5874b0c1cd54e58fae11948e694e3a54e1a6a961d2c310d933662dc865e998b16242c38117023e047466c8cc50d961242a6fc5890b0e537aa70c6bf23e9537e093848aa36f0ecc8db54dd8512330aa6dc5870b16536631b83faa9af16142c3879b0add4d5e3e68780a25f175c47b88fb022a21ec89783b6a6a34d449ab4f379d263cdc2088f34a9ab1534397922324f90d8e11d83630741534e2be85490dae164c911872ea2e31f7c8b851c5823a1ad40a291c505c54bb610392eca95f1804a5754d1854a38fa8a9d15322c9533ea328472a99b1e6ca6354cb8c6e522aa64c7630a4d531e31c865ea98b0dfc14e54c38c72196aa60c71b0b8952fe31b83fea97b190420054bb85163eaaa5cc1a3032e0862a5bc56f037615e2a5ac56f0af252ce0dd852ea96317d402c83c6a95f0c8413253e98e3e4fa2a56c01b019d52ae28d91fea9530e5ca50872ea6cb006c06553638442) (ReplayFast.packedGroup 6 0x2474aee860d0e9619fc19e835306ee0e141c1835d2bc603dc5578ad115262a645698a7314c6160caef83910e0e05943ab87c9043a09c4a92818c81ef03dc07c953f274d578e7eb9087055e54fc75755e185463e5aaefc353070a0d745498ad3289a298aadec0e72b79577648e95d72b5d576e1668ab8abaf0e0c06655afa7da0a2c89e54339c4e0a2c7ea53a79c5a443e1518e1c9d470abc1518ea2a14f1f541139432a10f3f5c1518f909ef3089c4274bf98f7a1edcad74afd82ce05945fc49238e0e4fca3d8c211210e0b02176c2ed04264e9a176c7c30f7e0864176833a8d1b033c087425b84b61a343d88afd00e21edc88795b3150e248c5ed8f79214d443e57e83e50f6e2bf45d782d7150e248c5ed8f790faa022c5788227072e21ac40d80710f7a1f0c3df8fb904e63e048a1910f05f6560257ec7b715fa2ebc1d095b304762a1c578807b1c4255947bc862117b52bf63db82d7150e038caeb8bdb1ef2500c2ef8afcabaf1884aa9c7b70f7e554cab247b184b6575c3d855d986ee0e141c1835317422f745a78b99071e06ac3ab87c925071c1c0b29282abaf0f9493155d58d5a0862931c3052b011ec6346825b24c60ddc1c2838306be0d4c1ae8ba117ba2d3c5ed8b9915e20e3c3e48757043a06ac38381650f62467454347b18cc601ec64b87b10cfe20bc06c8bb8ab7f1f4c1148596a8bb002ca2e52638d1a2ebc34682d7150e038c19e830524c61d2c5ed8afd95fa496c5784afd8faa089c1cb886f11a61d1c0898bd5046649f45a785310aa22bf2931c3050d1a19fc5dc82d7150e038c19e825b0b5a169c3e185f12baa2bc41aa82392b46012493191c72b7e0862aead5d30e8e2f52ae9c4530ffd574616d8a84ab6b0b6c54052638f7a1f0c3db92632b6a0992ae7c1d5018d57360b29332ab971d5446e55b58016471aac1c32504c951ae20b8442a38f026c0ea80ce8d1b096c3db868d238e0e14ad995952b060f94a3594050d1e1a2c7ea55838c963eec1438e2caa6306aca995433a7ea50cc1cb513586862b927f4d1350e523fa2a35cfbb0d163ee28e3d59904b61a3449191c72b8e4bfe11c80e328d5471ead883511f761a3c7da49238f6e1efc37986210e991a3612d830506060bcc8e3835f06a60d7434682db279a2952346c36907ca178430685c725fe1a3c16d95311c4e0b6cac1868d1245560e9e68a78aa634f3454452ff8c1a3f1c7f48f2b1f5e38b4a778039094e1ad490f87d1124709c449151c784b60c1418182f306d21d2c2f085c72b32038c8e392ff2b8d51ae0458112a38f06041b2831729de1a3c8e38f230072471c7ec946b1f5953be7e38fe91e563ebc01c946b894e448e35a811d28d541cea7888f686d30da48398fe4a14b23fc483885310e20c7c0f78396a10f0dc40529330a0e71a3c7ea44fd86e20a721b4c68b2b05096e2f685e304b613f41b44afdaa7a2f7227ec7b70f7e0c041bb838507061d348f183a12b662e845ee8b4f17b62f5410d8a870f924c5c8d2436984b6448c1b484fd175d213e1cb94ef10d51ffe11395b489fb178c2f685ef0f6e1efc180830d05ee1d345ed87d51ef219fc85290871e9e41cc5dc84a717861ffc1cb8873044e2f5427e8af08fff103c4da89b90cc621bc20d889f104e047435a84a70072110c220805b01b653c43ff880f11ee213c0a3842915fa54c4171425b86d20c0412d87b72b660e14325959486330b6c52a425b86020da489195990bc617b43df87b70e9a1a3c2f7825b061a0bdcad883192b8a0d44ae39313068e5702ae2d08708523b8a18cc7bf0f6e1d34ad885ad0f7a1f0cae295c704724c4cae095c92286425c804831920f557263de87c30f6e069c90492632b7d571e16c8ae8ab8b0d4484b55c390e20e5aae0c2d9172156fe109911f2b7b027416055ad8416077489d82c0ab1749c42cb53d583d254f4ac851d785b62a22891c3690d160c042f185ed0f7e1edc3a68bdb05120a2c8538a8701c6448c97f8af0a247178c2f687bf0f6e1d345ed82890516429c54395b3175e1f541398227072e21ac40d885527ea2e6417b910fa7aa0cda853c7b705ae2ebc33f91e307422ee45ea823b046a1f4c22d8af1169e4d649e7813d02ce2f0c2738bca870f0e1c066507d89f22f0a83ac22f2b6918be2828bd486d30da43174f79869a0d445d7928515e118be2f183010bda443c89185c70c5d36de11a80cc8c5f428c18682f71ef241f401c84a723ad0da6ad683010f6e56f4ad98baf0bc617b43df874d17b61f541c689b5137217bc2e3866304e60a24ac5860f061a0bdc6bb9089214e0af47a89075203a1ad46db811d0c5e0da4a4f55bdab7a1ef43e187b70f7e562c17b91432626481aadec28905163982addc213021556e692195b7a30621caadac7db25aa21caad7c5670f3956b62f185ed0f6e1efc180874d2b5e56cc2f695acab6708fc1d055ad8d2256b4ad8c2d9176156be2f185ed0f7e1edc3a695a6ab5b42643949102ab570e840ee80cca617087498555a983d20332ad3c2db0c262a228edc28b23b5569616d8a66ab47038c08555a18e0e1cca7e1d5a11f86104c7df55a1881e10947e6559f823e1fcaacec1c30a5d566e22d8bb8ab330b6c16c8a7cab2f488c2cb52c5a58a0b02acac2db1515564e5d795918c962eca476c6930e662404476558f81c60b02ac6c8d111de)))) (q (q (ReplayFast.packedGroup 6 0x423a5cec18f01ee09ec805827f10e60b6433f8ba521b2564484c4873a01603dc13d818f173a2ebc5ea822f0fb619fc5dc887303a64fb2439cbaf0cfe2ee4133827b17ba21cc43788d329a6038c2d685a70f8608cc06180c503aa07a410c81ef2bda15347ff4b9d84fe02ac16c8bad0cfe1f5c5d28459266a074c5ce500b81ee09ec0c7934b20163fa48778baf169e088405585a90f7a2f741c5890905e621bc4138559039e06a41ba9263007a1d1aad2c13d15e1402e9a580f704ce09fc0c782d90cfe2e9486c8fe921de402aaccc2412aa71edc2ce50ef848216a42d386f706fe54f4a9f855d2b1e445404d91c7001e0712805cb430cfe2e9412085a717660e2c32592e51756070c88a900aa1b319fc2d4868f0e8e46641ed83e521b210dc877534b81ee09ec0c7934b2aa62ebc5ea822f0fb619fc5dc8fe927db0e5c5a7886f11a64fb43de87b70a62152c3ce86f51785554e05582d9175a19fc3eb8ba508b23fa45cecb430446153c2ca88cd234254cc0d5837f17394d2e07b827b031e4d2c5d78bd517ba08bc3ed867f17720e5c43788d31fd2534e5a7845326893fa62d38fe8a7db114c2ca534b84fe0b645d69335976619fc5d284590fae198c325854d0d264cd44795147917a4c920f6c36f0629074e07185ad0b4e1f0c11980c3018a07bc0ea8381043257b499841d183a207b40e94fe981c608cc06181d506fa445499841ef8f8605e49e38219266206d41308024831f03dc7f48267031e0ab476382ab057a3afa0c7c18f0cfe2f943db8a87177207bc8f183a117aa08d422d8903969e2a1c1bb838517424d2c5ee41ef831e2a1c33f8bb901b2160c5f28663228e2d3c10f835d06be2bc4aec8bda831f19fc5f287b7059e0b6c53f91471f62063c8f183a1150a086c22c8377070a29ecaca81ab0eae15449a292f91196233442d91a12686240ca09418f859e0b6c53f858304ce198c1ae835f06a60c648eb8a790fa20e4438393f510aa237c1bb838514f61d5caca418b831e07bc0c552c583ea07328a3c38317c944563de87c30f6e1efcac182bea12309ec13e8e5a9fd3575c5f24fb1859e56925f2c91d2b32534c5434853a49246cc160436985a60b5454e425b85463e3207bcfb101ee096c2d487b706d2214c1d095b3041608ec7f483e517c93fa60209207011a0ddc962485387ca214c5f2d3ed05125722429c91d0f6e1efc2f6874d05ee214c5f283350116242a5f2c7bf0f6e247407187bd0f86450c19b82090221214e3df87b70bda1d347ca82f7123a038c33f95ad057a0cd4088891d00e208e41208fe505962f945878c2d02ca50cc9e743699f6203dc3db885307ca0da2429c03d074256cc11d922d11890da612d80f71f62214c84883691f270a241378f8686d30da448e82bd1f26022caf886f31f293e4e7c987b70f7e1d342f88f951fd21ca4af050919f763ee41518f8d057a09cc7c048538b4e1edc3df8853074256cc1c1911490a70bdc3df87b70bda1d3401e85ad0b4e1f0c48e8f95020e042442990910136027410c958f2bda4c4c8a350918f861efc5fc87b1066a086488f890a97f31ef43e187b70f7e450c03193fc90a7247408481070f7e1edc2f6874d1f2a0bdc01e80710b5a16a43e18fe517f2563c3d883352a7e027410c837f06fa057c88f817710a6406e1658b0e90a7476c6118b6717ca30d410e87c9031a453c40b827310a650525fcc91d1fca19fc3df87b70bda0bdc01e85ad0b561ef43e182bd2286018c80d833722be4ff410780c3013e0dd41c582cb0f7a1edc3ce8c0f286615745fc8c29091248741f59090a3b71f549914fb181ee096c7d891db0bc657da8edd55323b657de89e82872b91476e3db95b3074208ec3df85ed0e9a57dcad682bd0f7e1edcad983a104761d34afb8fe5070a0b34569865123b557de16782cd15a257d61a88a62abd70bdc19b55adab5a3b94150901cab934fc47dd55ad855e0a8c7615553821e24727d8c0f70f6e3ec41d095b31b6d406e84c82a3203544561048047018e56b417b8015066e09927f2d11521321a2c84b4fb181ee096c7f285e10bc618847ca891d01c6044c11c8fb1228f0b3caf84fb19f763ec420d8fb49fcb096c07b95c9123a038c0899553228e0af47f2555381c6044c11c95531216500aae4c91d0b5a1efc023830d05ee57243df87b70bda1d3417b85ef2bd557ce5b393f7185157c616595ef86a22c3aaf6c06b04c957ae48e80e307ce044c10483371216445caf4d5e91cbe09cc71955e9851609c480051dba3b6428aaf3c28704de386aae4c23926265722931d53f013a0df40674f9585960b3c6194ea39d463e5207bc0f707ca498a9f3c65127cd4c8e1139322ab9f026cae755e5813e032aaf1cfc7055e3aaaa77c03d238d498e07b830124c53f467eb82af1d5d03de12d830101ee53bc7e855df88d64d7aa92c5512b7153be2f085df0c42171c3de87bf01c646740898207041208e41198365062e0c0c17994ef06760a8c15e8f8f1f2e3e2c1ba8f1d094e1ad4897838b0ee61b7aa19cc2d08a6303a9d3c1c306e93f46a9280f70602096c8ce93a69f873f0c7e88fc7081a3f829d3c67f0e8e0b2c6078c2d08a650ca7f2d3a705163e4e7c98fe4abbb386c1398e2aab0701acac1552586020da207bc30101ee096a7cacf9505423ad27c9c2a31f2503de2d48663059e) (ReplayFast.packedGroup 6 0x1ec0b39621067a0e8411a8902ab2b19e433e960d05b624e449a85c50dce074a0b9c6752c565744ada82290cfe566c8eb87d32c22233c480835102e64e8c5ee4173ab2a569c0b953db950e2f2c03d93daab37566c16d95a4ac570c6457855d1aba22f528ebd1d717b55596ab28287280556d6ada8bc2a10f58ac84356378f9a58dab1ec1bb03d558ee3ab86d70ef958e61118a68ac6f15342c756358116043ab19c7b72c012f1e2a68547178d58c61148547094e583ab17c52f041e138ab15c2ad2c5545b68b693e490531df441481ccac5b059c991562ba0460a7c7eb562989ce4922b13c34f12114de69bc877e91bf1d5c46f542387d61d549d5942312295896254852eac4709fc1338e38ac431f34999561fac3e3f541339008ac3f09fc1398f84a7e70a2c138827d1f0d38fe14f8e3e8f03030409e87809d8f23e49d54ea39d8e3a8a9d1c22927e61b5c3d293a2ac3b114c54d561b8aca4bc2b0cca7f08a62a12b0bd4770e5d1e06328855903a220a43c0561588c2584e22b8bb6ac231f4c2cb560fa4e21642b06c67501ed582e172915eac1305f419d56078a5e12a42bc4f2984fa3ca2996d32d2a694d5e9bc9356ac0b022c71d56038a9e02ec783560186ba4a1218cc2cf063157fe0b584d6abfb1e6c9c855fbab7a4cc2afcc2cd15a557de0b2881b1202063414595a0abc301ec9ef4903ab36240a0e9c7b70f7e0d7c3a640f783a63ffc07b522fa45e1652ae4c35b0e99566eacd8a86ab6f2d3c1668a72959b2b341668bd4ab4b116453f55a3859e475a9f6d1a324f92b461668ad0a22b4454754829f1d85445615582a11f193ffe1c2865c83a7074c9f68be51ffe022c80d8af09fff2f9407b87b71ffe09048b4859c9fff445433f93ed03a601c407b85dd0bca1edc3df8fff0e9a13cc19e82cb17722f545e587db02ce557e22993329fff44545f281d30cfe038c9f682cb00e22ee45ea8bdb06961f6caaf8bcb010201c47ff555f82ce114c9e74fff89ce3ffc5e1926f169d44560e98be5010e060433f80e327da03dc2d485a70f6e2ebc60795a32abe09045b381110b3a197427c85052332033cade809b0aba30647ca801b222a30a409e95f102ba0fac7a355a380e217742f287b70f7e30b411495a30e9a13cc27f833d184630640b393e51036233ca1995a4ab5b1f342a4927cab4b151c2c855a3985a06040388f952be21f4cad18c2302ce50cc99955a38fa6020403884e71ffe30649378b66ab3345b40c653ed85b22f9433f81d301ee0b3c9f655918e524f3a7ffc2331ffe04429f6c5dd0bca190c3db86630f7e2e9404595c711da56c43a6850509e60cf45d6845927d923b61a886130c86198cac08bad09da11545d4870511d9560622c82291d7d557e979865caa8f0d0cad054d388d204d426641d397ca1d1ca6982cb03a619fc5dc8bd501ee17a42ee84532695534e5f2874703a619fca1980f70bd217749a550ef818243ba9a5d34b051609fc71341d385b2074a9fcc1652abd074e1678be50e8e03dc2ee85e50f7e1edc0e9874d067a19fc5d286430cc62eb422c84f30a124fb65d68ba92b8e1f5c0b3822926660a2c75f538986a21ffa9aec52d0a4e06fc8f641ef818607ba0e9cbe50e8e03dc32195b1175a184c32e867f174a11642d786631d7e086c11195a303a62d0a9a5cfd504fa39ea176c7db05d94cd63e988598452216295cc7d70b2d49ee3eb858ea427153c95c48ed8fa223b2877c54f2a61436690986dea01715742964fff8b5e16b49ae4fe98e0e0d243994ebf8fae56342cb40f78b5e03da71dc0e524b52fe60968218973b452c0c64873831a452c3974809870a2f72349c17d0671063e37b85f082e71b5c39a40fd901203f207bc18f02e649ec0b980f70d260ab476382ab057a099c75f469382e6063c3498baf0cfe038c5dc810f0222022c10d823304822bc45a78bd50a9e1f6c229859511ae21c4955469382e6063c07b86630cfe038c13d827f04fa0b64087808b15d22e9422a85a90222086c119824116862eb42a787d70b2a49bc4688ba711de0ee434990e11242192c1fd856117650bb6adb859482e7063c07b85a702e60ab414f82ed04ce09f471d803d173a471c061887285db03dc0b9829f055a063c2d485a70f6e0bb4120827b04ce09f471d803d0b3a498c0f48fff20391ec60d6938927550bb60b9867f01ee0a7c156818f1fd20b3c13d827f04ce0b2c13e8c2d16ce38ec176809d2866408a176c109007a038c33f80ab0b5a1f0c5fc87b126620bb480690030432064c310836497f316b43de87c30f6e0af48a1806317f2408c0bc8357004a30cc9c993f72a8d38ee71f82bd1c753fa60c7817301c603dc15685ad0b4e1f0c11980c3018a07bc7f481d5043257b413d826720053ffe06791c7013a4454ac7417382e64f340c74b9d8f6e08fcad9803d019e471c045809d222a49aa439c23f0f6e56cc071911527f105ce07b826704fe09ec0c782570f6e402c4398241173a2ebc33f80e31ffe2d3c0b98bdd0e8e16743cc83e52b0105ce1108241015616ac2d487bd0f861f3c1cb886f104e46642ac81cf03a206a40d6821917a614bc296812f0ab647b45e181732b493ffe07182410b5a1ef43e187b7018603140f7874722860f948004b9d90e6402c07b827f04f6063c2d482d90cfe2e9486c8b9d233256642ae8bab07d6)) (q (ReplayFast.packedGroup 6 0x4c7257dc35323c51cd6023913a863b19d40b99675063a1cd480d431d8cea05cc39a8f950e6a59d418e966b0cea19fc0b9960d0f7a1f0c3db8b35010e569caf880d11c22450c57d961e9c2358340b98675010e034403887d30cfe1efc17495a515f64ccc843815f1c212bee2c68afa966b05cc39a96750cea5834ad3831d0b1a19fc57d960d021e46bc9a54afb859650ca568d3f127dd2b0e156829f1e6111fe84881f508fd2abe2b191a891bf1bac3664735a79a0c7223fc13d24610c7633a81732cea2b44b3a8aaf2cd619d433f81730f7a1edc33187d308fe0c745318afb16360b443838b0f0742081c11a8adf017259749d293f7119e0fa459a88b70a5e11a424295ff16590c7633a8173123a11fc3e99675155e59ac2be867502e61edc33183a1046a0b345498a7307221c1c1a4816521222ae41bb8385063a2a6446f8ad288ff05cc33a891d155e59ac3db87bf2b290c7638388550e6a0c7423f8ac2955f0cf433a81732b4659ccb3a967102e619fc33a8aaf0fa60b34549845324e159d61678172ace719d41a98be4ace30b345314aaf859a2abab37c9690692271aa8dd6110e0a546ab35c67502e65834b35879f23ce4f34b36c2cf05962802b35d60d0cea569cb35867517ca05ccb06801104a600741278383070a031cb158ea2acd7479c1d783ad2cd347f41f353b184a6094412a93b0accf57e42854fb19f6256daad1d5a315a157e63df817d2bf24fa41d791e704a2095419d55f98cf219f43df83b312b6479c128833aabb70b3cafc4f85859e576a71bce3704fa3e12b32c233260d45068a095a0acc7054c06756618f2a197ab2fc14b034d1ffe1aa87feacbb08b422d8596acb70f9408748bf8b064c943ae88bea58b08749628396974b2e941f58baaacb304f4113855712124b16435886f1036209c962565782ca1c1cb0b56558ac24632b29c3b3075e4fa44d656518a9e49f2b27d1af01a20104087564d88a62e92b25c54f2b7159261c28bdea5130f0494456478426044ab22c54d24f9590e109811088ff0b7c23f48298aae20a2b20c135039558fe09e9616ac5718cc32c55d984a2095419a55d1a4461cc2962d2c50311570e3ab890d0ef922fe45f88e4ab4f17ec31255a58c66196aacdc3532b6556561d0820903dd551633d954489f713ec5ea558189ea2bc2a41c38917b9510e9c48baea7b71f2436b872ea7ab0cf41a791e3175d4aae009801f019d49be092815ca3531204aab514fa23e46a239ac9010e6a1b3c9f1447f8f7a1efc23f86ed0d9926feae18906937b01140ae49b395da152457a49b1a906510a4adc25507661b2c2e248ed92b625742e248bb937a26fc2e2481f936226cc2e241ef85d20cda0b9c17303dd1cd6386816b0f7a1efc45b88550e6905ce33a817325fe2f923ffc2e9262507be33a817317ca1edc3ff824103de2bc45d782270696141427c84ed0b3a1d1c5ed8bc3179601c43ea81670e0a063440b881d1166241426b93e308d61b5c5e9855d17b907be33a817317ca1ffc120879f01c619f433f960d2b8e1414276874702221894ad88071010e1f441a882d90c26268c5d28ba911da453c7f2821d06ca07bc5a147ff8cea05cc3ff926f15e22f545d7881f173222ec27f8bda91771f6c1a582292bee21ac955481f8cea139c5e584ff0cea2bc40b38173175e1f6c1a582292c1a2f943cf89bb23ce1ef43df8bdb0e0a1bb417486cd08d2504445d88b3103e23fc0c6935f85161cca938c2292c2257dc467526f82e6571c3ff867f05b22eb45d282290fae11642738ba92572233c480926f09fe2ec2937c3511e53184c48147ff8cea05cc33f8f2915e22ee45ea84530ffd4246114813d24e248823ffcbaf06961ffa794cf290cea05cc5f2879f01c619fcb0686632b8e0b644d18bad174a2e9c8f382290fae11648488b91068a0594999958b00e20a2c09e958116861b9c321823327aa042a794c67502e63ca45788bc317b62f545d787d506a208a49378b992bee233c2a39242a4df05cc33a8af117b60d445f28baf17aa2f0c071926f25ce08cc5a7854b2b7149be33a8af117aa05cc5ed83512c1a2f943cf89bb23ce2ebc5e1850b0cea4fa42428bd30a6656e2794c67d2c1a19d4312817317ca1e7c33f95c705b256c44d18bad174a2e9c3e883510c26479c11484592572233c48095f71cfe1cc4ae08ba90dae2ecc174945322be0c04181813d1e5249ba848c7b70f7e1b9c1ab82e90e9a0cdc1f28209022539fe0b3935f27c6127cac54e11857a0cea3cfc25304a2563a39ac4d7272e11a416f86cc82e74f34b1981730a0a19d40b991e32c5619fc33191d71c222a1c5dc82250b060364aec47318e6a1e7c3984e118cea58ac8eb91e32b4a0bcc3e882db23c60cf43de87bf09da565454189050e0a059c45c84d708d20c14366417382e613fc0b9867527b657420b9c6752c56574433f959b0cfa5834ada81730c4a569c543807b07ca0f7c3a0874b2122399c7138e7f094e0c3470855a7ac5656d43db82292572233c40d82db0fae1d2c27983a1150608d40b38fb1027a061c143958aab4b19d433c867d2c1a569416d89b71376479aad2c939126a17129edc6752c5619fc114959b23ae584446789010fa60d4427393db2b2b0b6cad38a8312071c143994173870a19d4b1595d10cfe566c3db817309e656545438bcb17ba) (q (ReplayFast.packedGroup 6 0xe243db87bd0f3a4aac97093cb11be0e143df8e3b2106591c7234e3b87ce180c71d95d2a1070bcc3df83652c8e0cea46fc7bd0f7e1814132867f23ce0af417487ff11be1b34b6c831506ae569c1f35017980a5692741c26d1c6539c6017921e92b7256cb3983149cd3473c2ec85db2095237e30282510f7a1efc1d78853222e479c26d82e911bd38f671e84a7093a427271ed08b093e420a707ce3d1c1e384c24d8e189c7b38f4253849d1d0538f6738849f1cd130162d78c05009216b437b968f071252b4a0d9567077248042f085a906fe54fc92d94132d86405c71e8e4ea02f0a1480b8f3ead873ea47cf84091f41405e142901720a641bcb6191c8980b1efc3db86f7180a178cb4783010e9a0bdc18683852455001601783b710fa200c0c28004adc740f4a8b9024a457591c915833712165b1681992d3a076106c817519b89c6142a602d68f031e18848cd821b0482063c30685a906fe1edc3de86f70f3a14c41c483850cc619fc8cc91972866483c60296a525a5391eb6a8339121538f67288e471c7a5b14705400580fa00145f356e1a09240fc82590112d8a3cd2b6cc045096a59ca949d2931c9a5b6470f5293adc24a4c7bf56e1850a09ac7fa568fa416179c2ee968eadbf39341418e1eadbb0dfca9f568f8b5219fc8cc87bd07ce466c11993cb2ce2139c26d968f2d9a5b741428fa51f3a10347cf56dd9c9639142068e46adb7485424f84a7208552b600794acadb30a141368e30adaf1acc36f56d59fda390c1358f9aada741741539014ada312ec3ce56cf8136033ab66d053208e103483346778cee463cb355633833a06440a896329bef37dc1538df295f30d0c57c54d19c0e534471656cb8072129c90f41318d9604c2b64c799062930166028b8a9fa33f441568f0b05563f42b47c74726ee5a3ab63d04920aa104476b56c5854e4722b61cfa7202e0a9c83656a58812106c81f564bad4a592a4d8c9b115d153b63de87b729d95b063eb94e2ad7f088c9974c0597aa03046438c050faa5af60d5936291eb1f6432788f497c30d245f05135936244d457956579dca102c8494f6f8fae3dbab25d6572c955aee097848a972b1c145ca52e1802200740674f6f88be193c97049d592c227527accf6f09363d62a9ac1ad0a7254d2b5cc7bd0f7e237ab5bc7d907355ad62a78ed2acdf3b543948ed892c325841a7966e86371c1c18d56b3a09e41042069058ad631f6434c56afa08e10148295193a3263cea953d2a70d2d4b5696a917ead17088c060968a9bbf377c2c8495f869e0d0c4af56ad845e4b5e3ed92d691eb1a6447a887107311a563ec8694ad571edc3df96a98dde1d32969c7d90d2a4ad49695663ace61b32b19c1a72c66598ab53d633019d5a96b2b822704422b72241c1bf090527564ea8976ad4712042bc56a18822423ab4fc4bb2401565e3e995972a514f762b0879ca42711841169212a3c31b5c2a493a0923347849ee89190856109c85a569d8a5e15ba909c0bb242503ce76f80f31cb55a6e1f58ef8a51b06b49464b9d82ce2e749f156998a722b2a96dc55725b546963e491a4ad2f192c3bf52f18abe4bc2b4ac5590a86155462f48bf8a7622fab49c45718955a4647c877a954b117c552568f8a5e15c207ec0fd0b29546e3e9951aad1b0774122568b88be153c99741318262123ab44c55d0f395a1e0a891f0a8c71c1c1a1884e952b2a54a31834f06922a3254acaa714ca0d0454a56858ad24dfab41c2070b395a06008801d019159fe1d08209067159f617486ccac5f1ef43df962e92c359bc1a1896093ab28141a089d4a6f315449bc567b8bca195aae2d5c5214559e60728110acef1f541cb5675895a14aab39c12702b959c630183d48907120c297468bace21a443458e7cace339ec3478e8aacd70394898565f8fa61f54616484f8faa213a241c52d090615e27bcc7d51ef1595e117822304522b5aaddc2092b75591e1049646ac972c3410e8b64a86750cc22f845518195916207908eac8718ec1ff56338f86583e04d8099043157c60d283a086330c64af8867502e658cc48e4387870e197a71fce3f1c5957c697f8318aba70f9c27a83d4ab6f447cb2f8024ab3b0bdc1ba55958c764662a3bc9fd08a627b2a09c04527e3033c9f7c01b02b94dde1039376a7db0bac9d34e1186923842999c7c92c894c762298590a6170d3cb2552fb8412590a918c34f2cb148761a795d2a037152cb074c23819a3a8a607c45325f523fe29c81ad22a91e0678e82a31e5511fe2a893ed28250c763e9847e863305cc33a8319063a59d480d431dac1a19d43c088ff063a09043cf80e3063219f40b987bd0f861edc3df84f909da1d1c97981110b3a59b404380cf0aba479c00d809b2b7a122c10c91f706561e6436648b9917221ba5fec13d0aaa4c2a47fc173063259d418e8781059619d433c867f0f7a198c6198c350f92303c2c1824101c613e460c84ed022257c436b8c2323321c149f1890511fe22e4a1a941117fa11a4ace921c863b59d418c831d0cea05cc1658c2ca35351dc39947818cea2f9418cd3cd0f0219d40b9967106321e0633a878102e64f34ad1406180c205fa3c0c383279a0e14b3a831d0cea05cc8d484f92b6e576c7c287c90f0138463e48e10a35319d45664f95855a0aac74e4e11843a04f436b96568f031b5c3c04b35843a) (ReplayFast.packedGroup 6 0x590a07bce3b01ee17ec04583850f7e071415f832b12160bec19a432b9c760cac1f080f70bf61bda4adc40920fd1bde18c96c4857f071471d832b07ca0f8407b85fb010e022c1c287730f7e0e2418c96c512160cd419c82f925f63dac95e8f26838b38ec19583e50d4e03dc2fd808b070a1ef43e187b70f7e0944302837f0cf2256c37b86eb0df23a4c2e2824107124acc1d8801f0046243c8e8855d1c3602ac0e28fe5057e289c4ba899902be2ff24adce3b01021ef43db87c322860cac1f283e101ee17ec043808b070a1dcc3df83890632256c17b830d066e4bec95e8e1b1e4e3dae82f905b0e5259f2793d6af2d4a41c439494129c3740ec81984092061256e3de87b706321e741c486790c0a09440c796c5121e386c254895a865719d471d863301ee17ec90a832a8bf70f94b55432b865617ec943432b8f6e0cac12096729cd3109c20c8ede865703dc1c28e3b01164ad41f0832b25f60c643b987bf0f3653b4734890b066e0be433f96671ed60a0c7934e699c760f8407b902f083240ca195ce3b0f6e0424b39879b1c764ad418c83e11cd204240838633010e022c07b87730f7a1f0c3db8389238e498c95e821924d6450c195831702fa142c24994ed225e3e2482d82831f41599eb33905b0e52417ab33c34d286544be81e902f204a44bcb7154eda06e419c1418fa4a56b0104b72522987ca1a9a07bc67501ed3e2620c8407207d3b067c492291d820a9476b5023a56a408c78582a51fad03de33f80f6a5270b2ca1950b5946628ec2358a269d7718ec1fd40f79c76021c07b824107123aec071837f2d720442780cf010816107485a4f019dea10147804ebb8c0a560cb5391d081ef0e2407b4e938dde1ef43e187b72cce450a07bce3b07ca0c041f08e9306ae0dfc75d80f69ed741bc82386e11e7d3aee3de87b70f86450cb5c8ebb224103de07b8e930dde38ec27f835f0e460f8418194ed067a1dcc7b5808b0a6250ccadc92930596504ab5cc0e32bf53dae88190bf0dc23daaa22c01d23cd504e7a090490dc241c275dc42308363aea949caef17aa2d345d6944517813a4e07b8e3b01164f341b2966705e60dfc18b867d0cf20c641f2830107c2063c1ed94ed06061dcca09856109520fec949879f2d86171400f92ab053a3a4cb6384292dc14486b0f9120acfb417c82086e11e7158ceb649432abf33e8484e9040a5270ba4b5c52578bba196a90ac6f70cb5464e2068ef89fe7150c2a78c5a81ef0e1407b82410f6e59ca756ceaf080a3ab275dcebb1d5609b477940f79c7606943df95f901ee1bbc94946e18bae00e425392570dc13e8eb6d9193242903deb1984ff09e61c8cafc8e3b2cfa55ac04383e507c20694071811104665b9493587bd06fe4cc48f4801b02ba1e6c29695a5091603dc7f98fa32d9958ceafc8e3b2cfa4bec0d29632ad930b6450a8453148557e671d967d07c206943de87c30f6e450c190831706ae599cb6854138a16504c2b884852bf13a4e7668ed51d923b6474985cd094e5b22b68c79b2da15b962f480d0ada30c643b983011cd20c0cb58968f2da25b56210842720815b467668ec91db25b2635a912f0dbd5ac67699059083a4112b47d68f1e86128479a568f894a128c82551219f42416c1368ff09f4709b47ce8fab1e3e44847d14ff39fea3fe47978fef22423fcab3ece3b020e0424b3e837f1c76041cafd567d807a1f0c3029583238e0862b39c79b0b39599e37b86eb0df2599ab19d63306c92ce61a68b38a0474ad481156338f7e588e179833aa4974d74a5f801b23da492aaeec241237d4cae2358f608d2b1a54b5b4ddf8fae377a949c6f905ea4caa8e7d1cf2525563625892009fb73f6cb5b54a78fae56342ca54458fb24992a09c36527e74fa4285532b86ca58242855305895649da962ce43207209e47f652b5a56a0a9c98252b59d5e0aa47c84df59c0a09dc6fa5265827a4b12915cfbb1dca0a9480e52299f120a9c76051bb9c3a503280dc223027a406a70ece4f050a3ea26fbcdf705520ac470e4fe389b604ca34ad2b50d293f6e95a96b09e4f3a947ce84271f4938ee002810e83df3f6c793849f1fc5001600281ef2c8e4ddc33983190c4613fc353937b09e60f9c71d9670980b447c91441efa376001407b83850f7e0e241bf81730cf219f4071879f2bf659b42e2964703de30128e7d3f32c4657728ddc00507120dfc18c83570cfa038c60295faa13b529c2ed803b2655422e2eb9264a107047c2eb849b17cd405e2eb8fe69f0f1d2c1f34f4b9e8a3d4c24d8f4a9d070d34a224e5f850238c2723d1bb1c89001633a80049c771f0caa793ca9c57047c24e8be69c371ef43df860504ca59f48f34c05a796099246fc8df180a38ac70d82771c413016602828304d238e2602ce831cbd237e46f828d04ea0a047c348df91be3e0413c8fb891bf0a141359000800b405c60287bd0f6e001402492770df25b42002c0050f32237a707d195080a106c73b48df800a1bbc80b87bf29da0e1417d83112455001680b87bd0f6e0e243ce8005097e504c11c9632800b38ec28287bd0f6e405c1c4879d09fe15c42798723180a46bc95592e12796237c1bf94ad01e21efc949874b2d9212349bb96472daa14bc19c809f05e2033c3578027000a39147288e0f243d001673491bb05023c7cb6d80049c773014ad391af202e))))) (q (q (q (ReplayFast.packedGroup 6 0x228c6cc8ce708cd33362ee8ccd1b21080e10184669a8f07a46de80c9093e351a6ccc0f12b51355e2cc86a29a37014c68d8d910bba36546a6c41f1b19351e0228cf29a37014c6c6841f1b2a33362f48d1b04fe351a655c0452e41080e3488d4680a736a40298202900f106c6f042038406106c20c8de0840717a420c81239a5e09fc6ab409b89f231b2032c5830b0215f427c8c4280a7107404d8da9196e16bc2d685a90b8e15ec1018807093637946de8027005e00e445587f70786106c20280650bd234246d28cb31b720794029812280cb16bc2d685a90af6325c6758d1f1a4601940f28123813e466401281231b31201e04d82030b52201c2f48d2b28b2101469148078a6216a420d84051bb5080e65f85e90836338a04dcda90c1a32dc12b85f1083a080a04cc0450af60324a46809901364ab40ae4203880a171c01d8de50b521e6c32e86811956333406681c703ca4c1401d858303e60804101857d094e0edc43e887704fe2054451929f05060a14233880701f533362e3803b1bca16ac2d48cd7199e558c28d801b0952123a655c6810b8e00ec6f285ab0b0615f407884671142228c3fa887707860edc2538ccd03d216a4142827f1a9a516495f8caaa60b33dca2c8cfe999b335c65d943d19994a7e2538142a3ff129c2548deca2c3146c2028db49b5336a465b4ded8afe16042be8c5109da316a25ac4b523fd37ae25a94aa80a7160c2c0805300ca0f146d24de5893637aa6d4cda90942126c20d841d080a37926d4c5c7083a106420d84051b5237946f5c3b7253e36f26f2c5a91bb6177466f8ddd1b6a51646ea4ddb9bc2338c6dc94591bad36f62bf85810d6611ca6d4c03b1b5217742f18d349b5300ec69985e90836379a6ccc03d231e111c04f852122c2086269cc6b30b5e16b42bf858108f611cc08b811f092633cc02281e5004a03240ae816f03325532686c09f0049339e3478d46996f516c686857f0b0232dc6cc8039083a106420d840519ce37946f68dbd0c6e466404f94591bb6047c24e8475115e21e41db85cd0bb637ac69c80472ade032cb3280ce996f0f7c1f08cb71bd6516c68693051bb636a444288af2e46124c90082851a714c1698285a90bce37b4211841f0812339c6f294591b794c16b948ce700924c12b94c423081610846f68dbd1bca18dc2589563001a49dab93c6372ac55c9604c809f22550f0e2c1858107855c8e2bf8581023e11d26d4c58107c20f5c65b943f1b51542602c83c4a8b7516cb918dbca8b7516c6cc8409080e5422b91d7252e46339ab92d45b1b32108c21095099bda54246f25723a8b6366404f972303ca379420f8ded0987130c9275723a8b6366402680ceae43078c95e545b883a10642028ce71bca516c6de571f8d720b829b8d2b926e21362b8ec7d70b290bb611782ecae3715749c855118e2a1f12793c22500f6544271dc7eb25923c9c8b991190e8e556c71d94c6a97b02a4a5e57198c3a185c2e257178e261d32b8ac7eb0ce61674105844ea6cb003c9b253ad86e64eb2b7fc675228a5bfc16157138cea1fb4354971323c619d42c287ed0b6218d431c87c505860b14193970cae274e4433a87ed0d521e6c88c865eabab57548a2571185865c3e162970d81d60992b85c01501ce09948a25709a26e5c041ff57078d8e1b0c3e257058e2e1f1436384e2ae0752fc89b970181ce0b12b7fc0e705395bf63008264adf7190c8b956f98d7a1aec3e24159843e02e40e7414f829e056492356f7829a055c92356f58fca45cab79c22b05a20e62388c7110e1e1712957c34b255d5bc6334845d0d315bb611596ecaddf08ac06c87d90cd2117440656eda5a2040ab75c2dd2d6d5ba63f586aaa55f01ec16b93e5255e45fab73c1670e0a1f541cd886b103622dc480954b2822127c39756e38fd256cab70d2af2d6d5b6e30d96daad9b1f5cb66528b859a4a2ab6dc621233d5b663ee879cada30f2c9e0472b8fa21194b6688cf11a22404477872b0d371eac34d56cd845a11942cb56c9869e45fa1eec6730fbe08cc1ee56c78fda19cc07291190d52528c8954f2781c654ea749ce931e4e0a0c13b8f7ead87181c3e256c1a86200949238063058d4006133827b20015ae612882c8ad5f08ac1cc515182e2069a09fd151027d4bde11592f701f55a9e820905909463ce21b4d6a706d25aae16e82d117855a9e54e8ab905a62a021b4cba706d23062b47d68f208a41ac2538f3ca8fb169ca3e4e93a0723a4c7cd567d8c7a0feab39c6350cb1599e1ec844eacbf1ef43d986a4ac37186430f919ea9fb4bcc22f8ac8a5ab08bc96a54ed8f7a1ecc35454d58c3a185c8cf549f8a62164aa22d50519c105263f286aa828705240008142a82717742d886350e7618929fcc26f0512402245ac53311693b067518ec0a7db0794b6c536d8fa2597a805c76320154b8e1a493f8a4c71da49f647ff8e321ffa557c767155d48563b1961a8d271c7c34951d189264db28e3c58329f944be22e92e287db17d41f650e1849a527a7c6c7c929a9058e0b281629c7700f471d4f6bad824ae2793cff504d23e9a780c79706293a4e1368fec9c774bcc0674e1b86960d345924bfd8846102476e46f7a1c217ee780841b08461024775432b865617ec20d84231db517ee76f842921010cae84c9089083a3b9215fc2b11f19071633f83b1288a) (ReplayFast.packedGroup 6 0x22a447b86b300a615f450f844d0bae15ec8ad86570ee61e3c36d95610e464a1a00eccb700a6013404c81df0a3e146c1d885830af615f41ff9199003a106c20e8ce319be335c226849b22b6195c2b0855d1875077e27681de877b00349f741df83be124c28d8467077a119c65b8053009a146c0ef863101320ec42904631a4fe0f7c6ea849f1a0d14861e584f3009a014c65b85830afe16046c88d891af60f943598c9f00b20f1444288af08f604846b08255089a138c10995a7089d0ef604c83b1009a014c2c1857d07fe46645078c4b001a118c1de8aad1b220f941ec844d2b76138a233c1df0926147c04c96d1009a014c1ff800d077a36441d885830af615f48cc8a0f1992113423341df89da139c0ef44678846456c6ca444d8bfa1c5c2e241df8b0615f4b688c3a813318f431b863b0132146c1fb81df09da160c2be84e71875077e0ef84230a6213b4279804d196e160c2bd81fb03e608043d1857d189a1b5c627911d16e213d458c813d26d2209440d890103123fa41a78be9181a1c7c3f187c483bf013465b8de71bae0f7c6ca85d71bca00bc1f28cb2813318dc04c84e7009a379c1ef8d95196e13b42bf857d18b615c420e84a719c607946844099813213b42bf857d0c9e2f4204cc09909da106c21183df1992139ca854099809a13b431d86370afe15f464086a30fbe15bc25d841b1b21013665b857b0c1a0134344841b089a18c4450840908463604664809f11463624233809909be077c31e863b0f8a16641e585830af615f462584e709e61d8461d8ab10dae313a0efc4e10af646648c784470a4208640ef80cc8133360404f88a31b12190c2c0857d11b646648c784450132156c3538c74813316042be809918a631d469a86a30dae1f7c63c40998b02166c2cc855f01321a8c679849f18a9236e2c185810afa16c431d88a507ee0f54621855f28b922962bf85810afa31b46ab8c6e9147136c254851b2ac616e4244446788361a240f480f10b0615f445288ab1146119a452cdbd093e33cc02292bc91430f5c2264631889a0f5c026841b1b1a107c026444d809a106c2268d4d009a113402986310c2b107c211861524ed18c6226804d00a632dc249841f0846228430ac04919b51136026841b00a618546bd84bb0846113230ac04d0d12102465b841b0b96014c2c1857d074e17d41e1888511061fd43fb88af114a238c2338615084603c431888db0976113246dcd891b02332404f8d468c63172c254844d1b02332428d9459026237b43138d610da6093446d444da87237c4900844c8247012404f80c8813715fc2c0857d01363142026c1230c620132453c6370b8918c60298cb70c62124c900924f2872229c24f84a50c62124c0299277001a50e49bd92011945229e649828519d518c60298cb70c62228400680490086013c1eb88a71b7a328e6518c9b84fe0a1464d4ca3997e34ac697840b2e4e348a453c8ab0fee0f0c65182851a3d228693b83d7097612ac6d18dd3078651946de463180a6160c2c0857d0c6249dc1eb84f909ce4f0462146318092010c0278421089b229c65f404d8246014c65b844d1bc2013431888ab0fee0f0c666404d8926129493b804d1a1118c60298cb71b7a375c2559277009212d62108ce2889b048c101c4bb2402346a091c203083a080c0918cb70b96113424d8de51b7a00bc4558cb30fee0f0c1ed8da4889b11342028db8889b10641f48dd71bc2376c28d85b9096a47fc6844123996e014c20e8419080a222c0918db1291611342c1857d0f3656a432e80f10d02119a226c5cb1142228c3fa88a910ee0f0c3188dbd076e00e42264631894e126c22641238b9615ec1d8863728be466432d865f0c6200440138047008a37942638d1328b2048a689c5810afa374c67f855d0ac2129c629488b999e532c66d4631a57a027c8cc83dd019511362dc86371b5e3674a1e8cf68407014c6ca82031992102c2108d8129963632101c053089a080c32d865f0fbe183493a43f58b0615fc04b863107e9080e2c1857f0afa189c31b86391b0234fc04b83f511161fdc45183c31af6344c06680f10405344e6998d81242a344a699c5830afe16042be8c6d07963122689c5830afa19743408467080e03c4ad48d8c889b014c65b85830afe160464786270b6218d431986370c72360469f809707ea222c3fb83c31af6113497992f109f237b4276850518e61b5c638444d819a4f2c2268c9789da0f52647c5830afe160432d865f25e60334a1684ed0aba3104a2f86730899131e32d865f0ce61f7c3b187c50e2e5302029c0530bde131c6998c8f192e0a146894c9780a6325c2634d358b0616042be8c432a9219cc3f286a2992f17bc6998c8f07c2326a647c6890b0615f41f0827f192e03e4647846699470f5c6514d338bce17bc68dcd3507c20a146594ce78d223572666c3d71b49323e45087f507860f5c68f48a7850a323a263c0530bc2131c66f85e10bce108c6f344c780a617842f38de7098e107c0f48ddc898f014c02485ef0bc234cc2f38de70b5232dc2c1857f0b0215f46ad868f055a333406480f108ce228445388a910762354683841f081237746da84c728b246646ea96050d6611ec08b815c999b027c2048db480a716a465b85830afa014c68d8ccd1b2a108c2048cc91b02027ca2c9199231e36242908d391156)) (q (ReplayFast.packedGroup 6 0x1b3c3d481fb03e61e8c6228c7e99671d8c3e24cb18d9e17ac2ef83e709ea01c4599835110e5328e2f285df0d45327e38b8d950192324e20e8ce2991f0e6ca50872c8a47084c2bd87c50796138c291844a990317ac40342038406379a604c5af0b821bf2403cc09100d31ee1fc83b102ee0094243844c97a315ec6048bd08e2f375c6ca849d083a34240228ce28d2b44ac34a87610ce658ac38b4c458aae4e0c96d4c098832107c6ca4bfb8af62f463e2851f100f201c6c64ac58bbe1bf21e9c67b07a6113a453c3b10bca229a3d7c41b0d1236423b0c01d0bca17ac34a87179b7210146ca44478f5e07cc1a684468d2b102420d8d80890b188c35541bf837e0092223c2d90d29019610884470a5d013611991be803b160c2bf857d003a019402691331891119e22591310f7e014e10984e2809b00740268cb70ec2014c38b844b22621ef4108852e80a71d8400e8467089600743b084672cd60ecc03280530afa19cc56284852a8a2904231894c958b16042be8ac518e9119e233804d196e0f641eb8d91094245846ee4ac58b0215f4b3584631581297e3b1852e937b112c89887bd2701238e29385290f7a4e2a3b0c46700ca32dc2c185810afa310c3b08c4f0dae13cc62648db83864c7a3b0c065009a0074233857d0b0648545b88581188613d42c0857d0b06310c58c813d09e631343b0888b869e0e14606446780ca007402984670b0615fc2be84e71876287c62d8a2107962064b1784852a89119e032801d009a014c65b85830afe16042be8a3118da310c5178c5308ce1ef4aa284810e2e14bc108913088cf16042be806518a613fc63b85011656160c621801d009a44ac105846680cb1414276804d196e15fc2c0850700ca31c404d8b290dae31cc9798b7d027a1d841a78385183d20963f0888a80cb13e400e8065104a236c6c084191b61236e20284071b19209600e804d00a626f2032c50709f213b400e804d00a632dc032855d11b6209447189bd9be20f7c66f840b1b69238e00e804d00a636446c083d90812112c6ca86732c55236e65b8065003a160447183d711b5238e225966b0ce62acc2318c5491b7013465b83d90e2e45846c8488b8aba5a0c80548258832126c20e8405094e36c46678cf727da36ba40cc44b2256136c1e98211098e14ba3b5d62f0895131e3b3876b0b89049e339912a803b049c276801c83c7192c6f0401d803a01340f18ddd098e10646c844c783c6049c0268053098e337c2739278898f007402681e3084237720f1c127003a014c65b857b098e106420f8421104a0f7c6ca863728be206404f94bf28be18dc1d8857b0afa362424b81e319561332412c3df1991131e1ef801d024e0ec40298cb71b1a106c20e8de119b618dca2f9199104a139c2634825a8be18dc00e812700a615ec6e9881989ba148c8ad865a898f15ec2be849b03c7287c2634127803a0ec40268053196e15fc2c0857d11c620646368a2f07ee0fe446d8c53104a26f41ef81e31116340c6c68dd3083610740938de119b60114012936f0cb5078e2be858118a61064210855519e633240f18b7e937b01340298ddd083210846c8927919bd236e471857f0afa160440c8c6d07ee28bc00e83b1009a014c28084ff165631dc233820704164634aa285c511430f34227446786a216042be846700e24c1c03d8ac09033141c28284f9003a4e44471804d00a632dc2bf858110321fac3f088db104a22846388c7b18fe0fdc2a9864b0cae3782450c5810dae2cc44508c2491b71eb40f9858118ae305446d8b1e9033141c28284f9003a4e4402687ad03e61e8c2c092b31032315c60a8b1f15660d3c3998467120e03e4a4e4819803a167411b92b30a0e1414471804d00a632dc2c08825137a2b145c18555103126f62ce8237256615fc2c086d7137a2ca452f8b3115b60fdc05d87630f3a15546478cda937b0d443b04825894a20941ef8ddc91c7007402687ad0b0607cc2c0857d18864e4460488a5188a141c58b88db869e213a452c5810afa160c2828c4291430d3c3b0488b89360f7c6c64825894e12946c647618f5a07cc10087a323510266072844e803b007465b80990ec2019240cc1fb03e608042c08b83165e04f405d81cb00f62062032c5830b0215f462180650a0a157461c8c450dae311a3b0ccb7009a026428d93c10e2f0f5c1ed83d9196236446ea802f0db7175c6f24099803a013465b85830afe15ec2c0857d188231b404d84f90b3614142838c7116521b5c63992f316fa04f404c8c6f08c62afc07280f7089e0f6c1ec95dd1a0e04944de4099803a16042bf8583188214c41f4804d00a61a04339809907ae0f644528d9128be107444540998b0215fc2c18c410ce615f463685992482028c20086370d51007604c801d07f61004051857f0afa139c27683cb248215c42b7844f1902118c07b94fc8c63029c20044678f5a07cc10087a3229911363df844509c5077e1a4915f17f5007627684e7003a0fe465b81df0a361134253849b19fe119c20e8cd688cf07940228579019203941e580f7089d113600e8053009a02640ef83b10af615f450f841b089a131c6f3444d80a60ec404c857d143e077c20d801d0a3615ec22684c71bad11361d8809903be32dc20e841b0a3e113467184670a4307a42bc44679b7a22a447b85d70ee65b5a226ccb71b7a) (q (ReplayFast.packedGroup 6 0x15fc636801d08c62b0407285ff11c612dc34a45ff808600842be858118a6063c0f1860718ea17fc3b98a2f146215fc636801d0af60fdc222967b100e17acb7c85c48c0f15f42c08c7508c62b04072864b0ee615fc636801d2cd6113c1fb87bd2cf6201c6f084b70ab2555c5bf45ff8afa160433d846315820f3404c41e38ee6063c01080430afa16046298a2f146215fc636801d0ce6328c0f18b7f155e06ec25c85b1003a19cc651865f0c32481225cc4c70b8a0fdc29641e3831e010c0f18447838e1dcc2c0857d17920e2cb6385590182033466d4203841655c20f1c57d0b020074021857f18da008462987730ce61bb4651818f145e28c4a0e92df096e0fdc2e29481100d063e00e8043004215f42c08c530afe31b42b08563031e1bb45bf8c79098a14c451786cf0f5207ec0f987a30efa2454413942f039e2b0420e8423081655b48ec8d951b0217fc453418f808616042be802118a615fc636856118f200742628531145e28c436787a90f4631d432584630ef62b0448980e512021a541fb818f2a921b9437887112a8a512c5e8418f8f5a1e8c2c0857d0c261cb4223833d2b663082021c01d008612f427680430a62008400e86cf0f5a1ea42bf87a30b0231442ae8c59031e3154325877b1226141c2828901163e315c1a8872e831f00743398581004213b42bf8c51008615742bd96f90ce6328c28286fc8137336437e404389da008404d92b30042010c2c084f91565010e2ce820727360084105801d0af6160423184f914363154339971519465be497e912a804300742bf85812da212e40f1804325e600845be855d2e3616749598b61047a29b456d8463069e2e043398ca304050086b6884b903c6010c249801d0d9e181c3de87af0b3a4e44103823d10a24e6c29586bf23da0084aa285eb0bbe063a428c7ad0afe07cc10087a30b0217b4b1f8b288f5f010c3cc801c8c0f010c00e87990c0d1aee28385ec8c0f181cb6884b903c6010c249801d0af616749c88207041608f4895844f2df20ec41e683d707b2063c2f6876307ee14ac2e2802123d917b62bf8581183e0d3c594418f803a17b40c746078c0e010c00e85ed0bbe17ac0c7c5e5031d181e02181e3003a080c3cc93908407010c0f196d1003a15fc2bd85810406307c4fb89f50aba209465983f70b3a1aec2e2820b0c0e113a101c7ad09721e8c00e86cf03c61cbc48388710af607cc1cd82030b3a082c895844f079a5be490692a28407010c0f196d1003a15fc2c0855d0f2a452416c8c6e808712e43918493003a15ec3d786fd0d7a1aec3e2858100865b440f1857f18e64f145c287af003a19ccb158c7d08c6141c5638b31256604f41888cb68087007424984b90e461ebc37e86bb0d7e1af4357954103c65b4436787ad0f5215fc3d1858100864f141018553121219ccb158b810c961dec6eb8d6b12260484283890108f62b6c39788b106922144b8f49098af61f12414c343122624049ed4203803a124c25c87230f5e1bf435d86bd0af6080c3e24557884610746ca420383c619cc3d7962b003a124c25c87230dfa1afcb6886cf0f5207ec0f987a30a0e31142ab801d0d9e160459688290c960f7c1018de08087007424984b90e461ebc37e85b903c65b442bf8581121249dc006804900860f5c20095dd08962afc339846318dd2426b68801d092612e439187af0dfa1aec35e85b90af6242433987c4921315fc2c0801d18de51ec3258d95083a1014671918f1b711ebe0f196d1003a15fc2c085a90bd617942ef92050f5e4f146398c6f0c961d846ca918f19251ebe00e85e50bbe4814b6885810f5e2e145c0864b19ce379a3d7c1e30a0e078c5fd8909003a17942ef92050bd65b44249857b0b022cbc63e8b310ec21ebc09e83f90a36327c38b8cb70b3603949374b2f803a17942f586cf0f5207ec0f987a30ec2146c62288298f5207ec0f987a30b022cb43258b2f10512fee00e81e32da21b3c3d4857f03f607cc3d1858118e6141c6228b289213333400e41e389721c8cb688493003a15fc2c0857d18da24245fd81e316fe32fc37e8ccd8bd617944034cbf8d7a1afcaab41e38b0215f463c84930af6155c0f186732df232ee65186fc83c716042be8c7918ea51ec0f14bfb921212e43918493003a2feca3885b90bca197a5fdd6d10b0215f44848c79145e28c42bf8c6d09721c8c249801d0af62fec2f585df240a31d42bc94b70ec2118c32583f90a362b0438b80e519752fee00e8493121212e439186fd0d7e1af4298857f0afa1604b688c6d0af615e4a5b94b317f649e493b8043009a2b042318c750ce65be25fdc57f0afa1604b688c6d003a1afc35e94b307f21aec4848c79145e28c425c8723092615ec5fd8673089231d4231864b15821c5c65dc2332252142a484d6d10926242265bc01d1a12108c20d8cbb289e33ca484c57f0afa16046368763003a1e643cb8909100e17ac93c8c7f8c2a12d625a8de092134d7435f88e2897312e42be96d10b02242459585092a912cbe6eb849d1b292426b6884b92a9200742c0857d165e2dfc36787a903e61e8c377838318f230845c1891710e20d2c4844b838aa61df2597c5810afa1b3c3d481fb03e61e8c3778c4518f112e6b68801d0a0e15fc2c0850518e22cbc9e28b830aaa04f463f855d0b3a340c10384b9227d31fe2c08b83165e) (ReplayFast.packedGroup 6 0x10746c744b5896a32bc1f1844c896b09f46ac447d808a521a226cce104fe3562224c45f2e39111e3e6935687f3047c24f83f78d6611e21e9c7ed0d4908062a88223274107eeb6691832dd507ce29e891a83c719f43e241c18ab219449844043a44e1aaa00ec223259500162c1801d000a15fc021858109da310200ec04309f2078c1008043000a00740e0823725e64f140dd8cbf0f6614b437e85a923320c440f541c183c6010c002801d03821f843b1859d040e14ac35f81f3100e13b492541f38d7e17ac93b800f09da47b20e0c043000a007436787a90b0607ec0f987a30b020702100c043000a13bc45241e38086001400e86cf0f52160c0fd81f30f4616042ad855f0aba07062768507188e2dbc61c8c45162d019635f84b70df9014e2ae913e808700142c1857d0b02310c27985810afa160c0028c4300862dc4029801d0f5a07cc10087a3189a070461d80650d9e1b0427a8b1903c658fa0e0c0050b0615f42c084e7188506fe0e081be83bf00f468640658b0215f42c18c430d9e1eb40f982010f46139c27984f518761bf46268b19027a222cb0b404383be160c2be80050afe31240328565189e158c29880530b02310c00e86cf0f5a1ea43d184f309ea1bf46269541163216e435e86bf29664664021877b1226240439781e3867a0d248af8be88087108c02141df800a160c2bf857d189201942b2856300a61604621801d24ee003427986fd0b721af435f83ff296501960ef8053003a17dc00e81df0996160c2be80050afe312465f81bb00a628445078581188607ac1198aad08c6312c913806503c6131caac8c7e83c7186427380210d45019665f81bb1422283c03241df803a00142c1857f0afa312465f81bb00a62844507880700cb01942d8817b8f2e197a032c4c7114e14b2029c761003a17942f585a9000a4664029801d0bca17ac2ab405399c6010e20d8cc880431f943ef86fc800b0074002873f03be00840bd87b70f661ed436787a903e61e8c2be8043098212b425e8065283a14acaab880707620fdc10782110bca1e2cb3d87ed00a613ac1e985c504a2095452289fb1492265419d895f0ab21122029c57d03be16045bf844718f1010e00e80050e7e05ec02187df0dfa17942ef86a680870074002873f03be00840bd87b70f6a16042be81e30f1a15e4a3887f118121bf42d685eb0ec2146c1fc804306ba05440298c5318ea31e4231864b15821c5c0458c048087010c28541e38042001400e938f03c6201c2f2878b2895078e0028021271e05ec00e85eb24f2185437e878b0969077e010817b000a00743f387eb0fc216649c783f72cf6201c26085eb0df9008600280210fde11340f184ed0d75008600281e3089a15fc2be858118da0cf43db87b50796139c27a8021166604c40ef444d83c61c8c0bd80050f6e007436787ad0afe07cc10087a30b0215f42268c6d0796139c27a844f166603943978873159232c448380f90dfa21c41cd87e3184d11360f18581000a1fac2bf84ed18de1fbc60f847d0fc21c8c0bd801d0d9e13e422686fd05ea17946bb447d803a1b3c3d681f30f461a243478c8e83c700140f1857f0b0215f463687e718e1078e2768005003a15fc2be873f190505ee00287b70f6a007436786c10d7e05ec0f187e70fde010c226c7b50f5a15fc0f987a30b02307c63894a90b0215fc60f833d0bda0d0c9898bf488931df499c967683c715f40bd857f000a1ed43db801d0d7e16040218c6c82f7112400287b30f6e007435f817b283a555c295820703c6084422781f30f4616042be83d7100e190c3c583cb25ce314c63c8b7f18062b042aa93a8889300143d987b7003a1afc032817b0a56084422785ab0fd61f84a2583d7100d078e376801c82f7007425e8005003a1e343d987b70d7e01941fc85c10b7e1ea40f987a30b0215f40bd81e30af203bc227844918ea118c39f8ac10fe2142c11991c101160f3c1ae80c52b6d112663c8c530d9e1f943f68c7718422e0c48b88712cee0d3c1a18b2b0ffe2fda0f1c5990009019622580652255063e05d936282f7001400e86bf00a71edc3da804387960086029844e800b00740c784df0d7e00141e58466800b00740f18043004215fc2be847d003a078c25e83f9003a137c35f85c10b7e078c0c78043004215f4291867308921134630820902f605dc2318ab7010e04348d580050af1148e2bd96f889bf078c0c78043004200742be84df0bfe12f450f86072a8a20641fb85c50e36148c1e946078afa010c010801d03c612f450f84df031e17ac2f285df240a31843b08463156e03941e583e7089e02040438c7a8bff0ecc1d883af0ed5137e0f18043004200742bf857d08fb12f462d41e38afe010c2be81e3031e00842738c5a83c7063c0f188e309b626f20f1c18f03c6084422485230f76137429541e3831e078c3de83cb089d078e2bd801d031e11f41e983f70762137c0f18c810b89078e02180210afa078a26fc57b003a063c23e83d3008600842be88a703c7078c50f447d8d7e14ac107844d2df1078e0c7857b08fa14ac107844d0f8a137c227418f8086008400e857f0b0215f46368a31145e314c0c781e318f21ba43b186f52a8a4e341fb85c5114215f42c080430042314c00e81e318f215fc636818f0ec60844b3a41e3808616042be81e318ea1dcc0c7802118a6)))) (q (q (ReplayFast.packedGroup 6 0x24fc64f89ed08ae222429880d9045a224c66d84310c8623cc4fc82d50b2a232c466889b2342110c3d58cdd140e1f7c8b94cdd87660ec446d89d90a624b044c38563296627cc3d992610c1a188c9128a0499b7327c4f6893f01b2115c11688890a62224c47989f9075a0ec41d980ab0176261c90a85632966281c4f9874f0f9a165446688f919b2190c37b4cd987620ecc216877b199b126c86d48f3911214c449f822d193e27b422b80d907d623cc3218893086232de05e89a29127224c44b889b11a253cc22148f3993e27b41f588890a6224fc116845705aa036447985951196233444d88bd112a110c99289a322361e9c4ec8a0711e20e044c348f38f8e1f4c93086231409222664f89ed127e115c00f80130762505c4fc8c83130e0324b01446d82b6133216aca01127e11b416a89a2900b24fc00f801307624bcc4128987019227e405d969a88db11b464f89ed140219a449f845d075a0ec465b880519ae222447986990c96281c81f8ccd0ad62422666c93f003e0eb40098987019202ec766488988ba0364405889f02024bbc05d83eb199a261a402c45d01b22014444810119af0894667c50712d133364fc8cc98abe320a444c45d01b2104421492ef11125bc2402c669100a202c44d88f325de103c34c4cb78fa232ce2828a0488db24fc64f89ed140211741d683b113fa1f5c8978643232d05a60b4846d09ad32c61168103195f198446896cc994702ec6a14c9f8cfe0ebc1d8844a9927188c1f34c8f8ce6112a641c1bb273532062a9853b147d31fe077913098f70b942ab4c7986b61c5419b8209232114f62d385b30c2e14f2363c6c7091131de22f864b1bbd31d688b939898e72d0c16b8a6698e308ec3f68359074131be118963c98db0d441a68b128f1f0d5cb0547858f1e1e143e24c598fa6484a62bc1ab0a9e030400e4c518a7248ba627c1a5166531368608f6d093a43da625c5350a9e151c5ba4b6f8aa2088c97c4b3396663e4c5b74b7f9896099c5bf4c4b9d7a09fc7504c498c6618d43e24c4782ca0d249f24c45916e5092621cbe50632037259bc675166d3106ad191d6983f56e45424ad395a60b5c61a4c0d8f6a0e82602d1e70b8a18e41624c03954e0b2c5444bfb836e08cc10c8111018605e25fcc6330c724b3a5fbcb65184e03043d84bf5a732590c5fa439fa75a0e7c3e24bf5a26e0b0a38bc7171e321c5c5fa8f0897d3106c5f44bf58e2e106c7794be9881242ca5e8c7e500852e16241857497075834b154b8188ae30325bfc2731d652df64ff82db12792dc607280df07fd0b8e35a82e296df2ccc7c082731f712cee35383190cbe2cde3ef86aa966709fc8004b3184e63ff2583d55b019d07060e08b06965f1ed43df86aa965b54bc05082c69657556cb604b2982ce5664a1245d386a2059c8b69424888319ccb3840dd81c60b1a06dc3eb035a23c406085150f4e1d643ad842f039610c423884430882174c01c80db01ba4a22593c2db29c92c963008b14963f18e4a9f4b178fca188c93a4b1582e257b2580c1730d492b6e38f960895b30f2c04c4ac984764542560d4cf287d2afe31e851f08012acea5e92a307f92abe28f967c8c8f174435986472dad29b628d848e8f6315143d84a4985b20b6c5544a45847657c2517c58926a5287e1a9826494371fac35449f58f9649b24d8c5e50cb51466060936283e30fac3ae81b3264a146446181f1113a110a4cac6b3023e494a082c5eb24ed03fe07f81f102091a6e3e8886b10da2404477869b0e6520be1c88165105d257e4af8b3708aa2c624afc45329e9245e29a83eb0a3316549b385189213103c89341c1870a4f3452e8aed059a0e0c56c80b903822c845938551019a15e476941c18382141459241c192122c8c9e68a5d15da0b540e0838315b202e410f80cd0c9e184c34b88f31016040406c8b1522663c2c8c38f0892135c4c0e0838315b22c849e68a5d043e584446691a115da4f3452e838315b20e141bb8b27160215440d58158911709d413c87328383242459387c9279a29741c18ad915da02e410f81c1111524269e68a5d1212118c59149098fc64f3452e8909162a452423095fd164124269e6845714b9238ea3e9286914f08fca0348a58f965a5a450c7ed2b65222e1bb8b0090e7038cac782c5043219f4af6485188ca4a9c8e6481985ae0d348bf480784d209ac72147e79cbe3fb23d7c7d72d9a1194a7147ad9c7a3d2a098c13127d11ea60c5822726e91e8e1d685f70ded1dae210841f1de91d863b0929d1f951d86205841d1f7d1c5e38b841d085243fa38bd0cf084642f237ac63708011bc611396e68b7b16f42d7865e8dd31ba476d8edf080a3b72374c6e92102102c83f46e9883a5a8225ac41b0969148e29189b08dcb173480b46c1869a57ba35dcb3b069630ca351c65118d11a569ec8bdb0ca2322233dc5b10b52189230ac5b50b5a1892303c5b70b5e18922ffc5bd0b5e195a2fbc5bb0b5a195a2f6c2532d7115963f586750f89156e0ba8bf90aaf1c5419b453da44e1a92291c393226912d61da8921083a106478a444d844e08ac530424b9b8a092c6c994db19ba108c6f1424b9b66092c6f184091b89092e2268d31241637142058cdc8123092c04887f2889b12d422644df88be2eda25ac4b507be363a25ac58b096a161c68591ad1b6512d666e8dc5096a) (ReplayFast.packedGroup 6 0x8a44ac4cdf84ca0b1a228c0e508a133761c682d499b728e446d89e2999f19a4659cc9f14212dbe16e82d48caf170c32b4a5f87d647ea503c26b04ce3902502c7550f9e1df2500c2d101724d8a23dc5810afe11ea019c2470066024c9a749fd9496150451c447f8f9a11fa4fcc0f7259d27de66480c893db0c6408149d993ae4fa451b49c796663a4a4d1c3af076259aa4c3c3b10766297a479c3af0895170e1d783b1191d0b5664f82d50b8623cc9e689ed130e281c2c189a3140219a43e589f713b21d5c2ac864b114a11544868b6f286a27f44e38cb293ef23cc16a85c3279a281c4d18a01193e27b44c383b10766236c97289f89347170c16a88f3279a261c4b489fd04464b241478a0707620ecc4fb886313b2236c4fc93e7134527de16a93cd12d2327ca3b49698cea38ea479c2d5279a25a44fc869d0f3623ca4b4c8f30f3625a44fe8c9f13da27ce1d8941692d30b543f092b3193e27b44e189f907d6170c4c3802300260ec41d9856713e6141c276896902ba27dc09e932a9387157434e48f38b86007c1d68013076223ae06786f68b87327c16a93cd13da007c2dd83b10766268c2e18a0711d619d49648e3b053a27f4a3b88db0ca215343e6942313f123ae16a93cd1346170c5038a010c9a327c4f685ad0b7619641d883b32cda23ac46d89f907d64152475c9a32cda281c50087cb0cd2276422a954323a623ac4fc88f9190614c450245c38b5a16ec2e1865b05aa007c2dd88f28b870b5400f85bb0b8623ce96483810539170e64f82d5279a27b41d8921513f20fac4d18a010c9e59b482a454586fa4cc216ac2d50a8a170c4e1831711e6327c00c85b5070a333cb898383131226744cb845b0f9a09948a28cdb041625641ae957099b701ec1a295cc999f0e144798531193e333c1c18989133a26643e58cda999f0e144798531070625644ce899906ba478c4cb929912f9270e2e182d50a8a23cc29889c3070a30346678cdd0706266266ecc9f19ba0e0c4c44cdd99ba336e22e80d9044a01ec16d810319b61984468859499bb1f2c1c1899c99b720341c189970a0a266a667c353003e16ec33a957106ee082c6e4480d81b2117433482db0c2620324e1c2d50b860e144e18c0d870625fa4e1c2d506a6170c2a288f30a62327c4e189591312267411d95711332117433482db12fa1f2caa188eb11f20ddc502898093870e0c16a49bb864e09922e1c2d50a8a333c2e1495d84760d640b88c0d066d170e4798cdb038e007c00980c70a6202ec9228c9f134a03644e1821f0b7e16b42dd85b519ba0b6c4dd9713103e116c3e680fd00f609c413e895d1d4231c42e14cdd993e269406c89c3043e16fc2d685bb0b6a4eec40f97131376117433489f499b723cc0e3801f0026031c05c85ad0b760eb41d882cd1d9e3b3432f840f1dad33664b888db12c5335e0e38574999f0e1416a4a1f875e0ecc0b28167127f273c9f48a3091e723cc4a79713127e0e0c499493f927e0e144ab493f803e004c0e380c7127216b42dd87730cb20ddc00f85bb053a491476048f3927e254c3f68019003e16ec2da88f32dfe0a74952820b143e0e8265bc3011d8123ce47988cd070624cc1d983b111b6252c1bd89570f9a25ba479c383126624e41d983b111b6252c0d68531234223ca49fc3831266088c64f89450a621f5c22c8595119a468449c893f12760ecc1d888db129606b429888f2927f14c449f4a058c9a1dfa49fc0c12a6123ce06095329187152c29989331906252a2a2c2d50706151244ec89d148e1f5c526489d8fa21f4c52148978c964172449c3b1143228fca0b8a4a91130a74161454585aa007c00980c90a8920164bf93e913211e863e886131e4d1a761d883b3299115161d683b1123216b42dd83850cbd10f621e85450aa228e221ec9970a6e264a16ac43d0cea0b5221ecc9f13da24fc1d883b308ae10f44ec88db13f20fac3d08cb70d391e8600f801301951a761d88ef888874dfc064443d887a27f449f8c9f13da115c2218805140d110e221843d13fa24fc64f89ed05aa007c00983b10eae4dfc4c380c9043e02ec2ac8ce31dfa20841f5885b0d3a4e6c4fc4443887a27f449f8c9f13da0b543d08a0719ae110a3d0c93f08ae2012221c531071e327c4f680d90b060ebc1d883b30eae110c4c381ab19c6208442d88bd10024c940af89f90d3a14bc3dd84e313ee059c66744438eae14c43f58c9f13da115c06c8cc90ad227e44f983eb264a230c45e8897113a243422187a12df6336221ec93f193e27b422b85bf0b5a0eb41d783b1076608b4444853111e627e446d89d91126336c50387cd0eae165446691a111f2337c21e8cdd140a338c4c3856313e61bf436b877b081e42aa671c0bb2581337616a862305aa327c4f688890a6224fc22b822d19b6281c3e68595119a23e41d983b111e627e446d8cdd13b1337e4448531127e327c4f68457045a336c50387cd0b2a233447c88cb07660ec447989f911b6276416a8583286a271c502862319bb1f943bf864324c1271e1d783b30e0e1c144e393e913ed336e1d983b111e627e446d89d9071e161c4448531127e08b464f89ed08ae0b5406c85830fbe44743b189870f8a06ac66d8a050fa6315c4d14cdbaa221c4c4e389f702d64d22449c8890a6224fc1168c9f13da115c06c88930f42110c44d93469127)) (q (ReplayFast.packedGroup 6 0x164cadf896f0a2233744c4843b105510f63d1800304521f4c0b3858108de04d421e95bf08e206b4628443d902610f4499481384521f4c0b3896f119e206c367ccf7031111be11487d30df2059c2c083ad076613342988593119e22dca12847108de204c1d783b101a610ec8988461128911c6465893319ba11c440080d9193e2622238c1b306fe2602237c229075a1be41d984cd0a62164c46788b7282211c423787d302ce06b4367881399ba23fa367c229075a1be41d984cd0a62164c46788b7284a1dcc62c892519ee016c11481670e0a124c1d186cf2b2e546c09d85cb102641cc36f48138b96521444045618ac21a72407c7e32b651e8e001846d8ada0eb41d986f908d91df62308453035f06bc49846cf875a0ecc3e982292c2e0624367881b099a233ca4f443d88ca116c21e89988e63087411289328e4b0ebc1d9870519fd191e88a86468d6f0ec41d988dd286a1d5466d466b82ce552a323d00f1f360a94765451384524cca21ec5c3131110e61a695248007140400181b109f2265c21c8a390ac6320a21cc00309f2292c52387c912e616fc2d685bb0b6a143467b89fd08720b541cb881f10d219447634439844e0b52216c4e714610fce1d783b30e0a1c1c49f43ed92d6059c50542e387621e8a124c0d9196507fe1d883b319b106c60e380bf8b5a16ec1d683b10cbe015e95586f680070eb41d883b30b1a1df44df8003038e015c05f88db0aea133409a81b1147a4c2c16a40bf80ae26fc00185510f9a088c93e88cd11f24684465885b038e124c16a95252616279c3ab92c1283248dc6739177017e51020fcc3af076627249f48a0a836315443e6822324fa23348d0953480af26fc001877d0aa21f34111927d119a46840e3858d075a0ec41d980571262338c05d896311b625c42ba81ad2c82133202bc057035f268c4b540578aa21f34111927d119a23e446588bd10b60ec41d98a5f12e2236c4b19343114a0a3c9648974800726fc3e6877d075a0ecc001895902b61334298856312e2327c4b584530b1e232c45e932506fa258a001c9bf0efa0eb41d980031336056c26685310ac628f4114805702c3327c50b40578f9a49f446588bd264a0df44f34003845226fc3e6877d0b1a15f41d683af07620ecc0018817103622cc46795bf24fa14c4266815b100a10f446d939b0a4e26f44c0820f0f762624a1a84e3087250944c84003845226fc3e6877d09260e8c1d683af07620ecc02b93e906a206c40ad84cd0a62158c93e88cf1196240445e80030e021c0c382892d145a07e439886d502c24f940c4802b035e203c40887f511b221e41f783b7079242a20d7c14722b206bc28b41f98e0a1e9411487cd24fa233447c87250ef61944b29400384521f3493e88cf120222dc1d783b327d20eb41d8873303f2000c0038249049a24bc49681672a2650949f28147101e20443fa8879296224441f59077200a0c8483f41f98f9a08a493e88cf12021cbc36a86d10e66232c45e88b7074607e43d385f302c24f940c4802b03fe504451685170a26046c1f792a1028d07fe01585f3023e456440787f51152236423b866b296250920b0c3a303ea059c0b08a2d0a2e4ba423b83ef285107e63e6822924fa233c48087330e5e232c45e88b711a615f40fc83f305c606340ff816707d90fce11487cd24fa232c2be81892a2607fc1f6d5cb145907e6a088a2d0eaa145c0fc88e085c700ac36888cf116e234c1d183ad0762047c8ac880f10221fd4454887907ee11dc4888755284a238402c94b11afe0fcc3f941b184521f341d683af076620144c8816727ca0624038815f826a1334298927d119e2404a0f873280af015c1a48c0d13a9015e11487cd0afa124c1d183ad075e0ecc0d884cd0a6249f446788cb1202015c45e8c47031a25fc495815f03ea07fc0b381610ac6272c4e684e30eaa4ba428b86ff11ba0fbc171872f0e6617cc23b86d5285106c609a815b031205944bf40578f9a215402b8d031fd1015e3e6805705c622dc114849307460eb41d9897f1256056c266853124fa233444a81b1023e00ac0a3880f1022204c3fa88a910f223ec23b94252a52240c2fa95750daa52c432383ed08a610b2171c6b70da21cba0d8d5131409015e42a88b70452504402b818902ca281202bc2290f9a124c1d683b3026a00ac266853124fa232c683811b028e203c08a805713b206cc502870725c60b8c397405787460ec41d988db0ac62604494897f0362015c9fa4d07917a14c428b89d90ac620144bf87331a0709e49fa49d989ce28b24dfc979045229443e989d90a6249f446b8871119e240440d84e712f226fc52887d3146e0b541a796c927ca0a2c48149d992f226fc52882290efa0eb41d984cd026a056c4ce8d03119e206c1a88188937f0ebc1d9816702ca27623bec77d14a225e436789bf05a9340e3e982292ca126fe3e98229075e0ecc1a789bf0e5e54a467fc70713b11df6367877d097a0b541178cff1a062564402834f1f19340e1d883b32a4a1544673834f0e9e1d54293897099ff0ec41d9899b0aa2339c3a787550a4e28f2502c4e7139520161d783b30e0a1c1c402477d8d9e12f42a6877d24860b523becc830f9a233446b88f910e21df411482d52c4e281451e477d990625c43aa877c99ef0d3c16a4cf3945a4fa44e64cebad222332673c2012742) (q (ReplayFast.packedGroup 6 0xc50e816108a2036a168c2d105a911464d783ad07624bcc4c981ab2556155437b879b05aa50b43ea8a011295058606d816108a228e44d787d308e2252c230822d0b2e235c16a88712de511c61b3801f0b760a74964445182c2114416a85352486232c45e93250b86036c0018a09116a07e41a195b888a3058416a80db0faa000c510853b06ce16fc2d6801f0b7616d42e18a11264a231c438881f053a5bcc964894e83e311acaff41618a2207c464f816083e30b5444e800308e207c450e8a391476252c2a384530b1e08bc16e93a511a2377c33084508a730ebc1d987050e0e33ca288c2d51346058444e847103e228e451d822f0a223dbc4d7451194760b5416989ae83e3144429a845303e114461c780db00060fcc45f8a2088e31e9c3348a43147608bc22981b3122d058644e838f01b6000c5048a11142a28342be88b508be14cc3ae81f90b1e1c1c46788d311c2240416a83432a8e1a1c57b40db80060ec45148161148e151c23885110a72293422f927b1196233445e88f901b6279c452856081b714e40b0800307620ecc46d856d0ade036a2b6c3810a2115865289215147a4c944d18a168a7314442388161148e000c5148547075e0ec41d9956d142e114c29c8a3d11b644744f38a510f9a58dc46688f90efe14441d98539147a447452885bf0b5a16ec2da8651117514e60b084710a2208cc001850d0a7215bc0718b3707ca044a29cc3af08e255b450b816113e6291a288c47102c2291c00183af076214442b88a3d0a7255b4a0b8a168a73266c2888a3d035a14e40b08a47000628a42a3856c8a2314e4288899b02c2291c0018a290a8e0ec41d988db130e06a42b0856d913a00722b0c9e70a720584523899b044611c40018a290a8e0ebcab68a1708a64cba29cc99b0b7e16b42dd85b5018222ea288c161148e266c1118471000628a42a383af07620ecc52885792b5a036c46588cd2ada22f48d08a1714be28f446d939b13ce081c10892c101560442238c9550b7616b42df85b5117605845238461000628a42a3822d0b22234433080bd193e0b5450b82d126c111be18c88fc88db0ec41d9852f296e149a228c41726c110f63e69243252e4eaa1d1c4a71df607947b0416182c20e8a216c4f102b905864b48160874705842e18a1712aa115c00f801307620ecc21683a321b60fac2088a3d13ee3c12216c1610b86285c4aa8457003e0eb400983b1215a0fac51e8cc91336032405d8eec874705840018a290b7e008c2d680130936127428384ed146a11ac51e89c32aba1bf40ae8f6c82c3000c51485bf003e0eb400983b1076629340b083a314a24bcc4cd842d12aa032423180bb0dee3c1477694710877126c786442d874629444e18a3d149a000c51483af07620eccb358a1708aa0fac86d846b09da28d21d1ca4d000628a42df85ad075a0ebc1d883b30ee6192c37e85f7074659ac50b8455220642fc24d90f4874716fc2d680030ee61bf451485f7149a192c1718161003e004c4aa80c908c633240f291d082c329340018a29003e004c06d87e113864bcc9598a3d133603244aa853b0176118c78340db800616fc2d686fd01b5057e1d883b30d91036e526800314520eb41d98a510bee154c32591052196126c886400385aa036c0b080db02be255406c84f9148e116c1c6839301b614044bb80030ac228f41d783b30fb641d44ea93e908da28d4946899a82bf140406d84f9148e057c16a8393121e41d20afc0db075e0ec4b358453142d036e28084e7075a0ebc1d180db0c2a0f9a06dc3e500e2036c1d18a3309f2057c2dd85b50b5a16fc4b682290006158451683af0762117cadf93df11a2198421681f92cd644c4225894901a627b2216c45f2b7e232c44d941707d64bbc25e90df03fa564487143a389f2057c2dd85b501b616b42df896d0452000c2b08a2d125a1f4c24983a3075a0ebc1d8842d0b86282c29a941708a60fac93e856d21aa42b4465899107ca12fc45e88f121be3d7c3ad87590b9a55d42fa928e885b13e40af85bb0b6a036c2d685bf12da08a40018561145a1f4c21685310ada49f44c888cf035a240411487d3075a0ebc2e183e71416183422989170f4a0d44399442d8ac228b41d885c3282e282a0afc42d01b714040018561075e0ec43d1815f12e2256421e889b117a13e44b98539044610ec46691a1112a11bc07b877d01b611444b540db924e16fc2d685bb074616d406d88ec88df256449880bb0ac225c49fb8958887b000c2b08971035a1be41d683b31196208421d89730ace133409a8543039a088416a443b8fa625ba0afc7a3000615841d683b302ce1be40af8993043a10ec40b88cb087a133409a86ce887b158429885670b2628e221dc0030ac21e8c0af8993116610ec64f8a0c887750442b0843b09f228e221dc7730926114c67b87d3043a059cac595972a3604dc1fb85cb115223dcb6b415f82ce057c16a8249869e476a0afc70502be206c40e886b120a33dc16a87d5044e4d7c1cd415f80e2057c00181670f46160421d82d50e621be41d683b3071a0d3caa58135099a14c42b38997129e06b4124882d234250ba21dc7a3003e004c346415f80061be40b387a30e0a0eb41d783b30fa608a421e89a3087611bc67b815f031111be03893e5070a243a21dc2290fa6059c2c08817103622cc4679411284a) (ReplayFast.packedGroup 6 0xec405f89e511b628ec29d80db000626640d683f31486144450a83eb09da42d45198515118222dc283941112e9144602b83b3076202fc4f288db0006268c4cc801f075a004c1d883b30192254c05d8471216a3bbc77d84051e0911c61d783b10766119a21dc4ed21690fce02b83b3076202fc4f288db000616342b883b30762236c51d8c9f282e2852171c2d5069a036a0f9c411218107c61d683b3087505862b685530d1a2672085c5112195015e00e80bf02c2015c0f8810b0d3a278429d83f30f2e195a0f8c05702c2007405f80db000616fc2d686fd0bee07cc4f4410b8a62015c0b0801d017e036c1d683b30f323e8c08582e30ad611c416a89e303e20d0c94842e38006008c0098614821704d406d87d1017e000c01180130766270c88e898713c626040ae81a9040e084422f9111015602ec49d819b0215015e0b0805705c51b261c0857085c71b241d983b111b6007400185bf0b5a0eb437e85771f46079417146c987660ec446d801d000616fc2d6837f0dfa320432bc3ad076641ac830849b208918562b885198a0e0572238c4cf000615ac0a8850a87e70eb41d89069121241420f9c6d70c9641c20f8c3af0766277c9f489c48363151c29d8a3882c30b6416a40578b5a16ec1d683b10702196c02b401d817e036c00189dd02c228ac00e8a270fa20e044c781b105aa0b4c4d541b187660ec446d8a1d05aa06c44d5401d81b60b543ea800307660ec405f89dd11b628744d581f1131e06b42a180c10362280400e8319128e38ec51041f18006058451580bf070227720d8c1ad0a8614620b0c1610ee606c20b0c003017e27741be898e817f000c0f880bf03e60584321864b144e1fac8b9416183e202fc001847103e605844c78cc9143a15041f986570b5a16ec1d6865f21950fce4c78cc9143a15042d685bb07620fcc32f8511a1d6101487d43f38cae263a0f9c00303e2036c3e480bf144215340f98651135507ce51082d50efe4a5c92141b38a9a10142078ceb2c6d02fe0f880db0aa6144405f82d50c2a0fcc3e486152c7620a44e740bf81b605840f88511017e33242df85ad00061bf40d981f305a9195e2d685bb075a0ec40f4865f0ded06ce2a986d70f921d5c1d683af07620ecc38287070a72272c0d9865723d6119c0fc41f38aa61b5c3e483932c76244c48093db068625844e684f103e6272a288c1f10aa6036c36b85bf0b5a000c0b086fd00460eb400983b30e4a1444641910702ba141c36745118d921c941d783b327d207c42a980db0f921d5c238838f0eb233244c885810e62237433185990a2226644b486ab0a0e24cc3068f2712b11d661d783b327d207c42a980db0dae1f2416a86152c7628c44898901069a4f8a364c72503e2036c238880519921b241f946578762195c97488bd121a438c20d877a8caf16b42dd83eb081e10140fc865722051c960f8855301b61b5c2df85ad0006058437e85bb075a0ec439290ed219a103c32f910c8e4b0ebc1d993e903e2036c2df85ad0006058437e85770ade1c940f482e28e4b1f242e18725141a0b544b4894b08ae036498689ae8e631b5c3e495c28e4b154c36b87c903e6282c99288bd121a58ea0f9c5530eae0eb41d883b308d607cc86390e7117a103c486877a8d9f11c406d81f1132e000c4c786c985aa18563ab822f23c107c60b083af076607c49f48a3708e2267406d800314561a343648a3f116a246c2358a4b118222dca0886148d9305840018a2b08e2267434683af076607c49f48a3701b6161c66481bb0d9e292c50c87d308a6163c46788d7120221c416a86c912f208c40b8821901c620644ab46c9845e1f4c1a78e7e8d1b14c46418c8083e311c40b0899d000628ac3468a4b199232040b08471133a1a345258cc9147e036c0018a2b13ae327c50c8725264a230445b81f08d1b0584238899d0d1a036c392800314560e3c1d783b10afa1f4c3988a3f0a6622d451b86c9119623743318759089628623acc533116a28dc364914711951cc606d87d30afa05844eb8471133a1a34392838f07620ecca598c830d9e1ecc3de85311432114c2c788cf1196240446e8669149e0b54aa3860d0d551b3e0b08471133a0ec41d994b30f7a23ca0f8c1f10d0d1b262c9822909ea25e2346c3b107661d3c3ae94b3147d1a1e2768a368c2b141c4bc456d8ab215545154471838e02fc0b0c1610766447400f8013019e11c40b0956b130d11c623883b302c2447449989c3132e08b406d87d30d3a14c493e88d710e21f4c16a96f312f911c606d84710faa0b52238c2d502c21a7429889870352270c238894f18ae24e2238c5bf0b5a16ec2da92131402207a0e6c34f044e5baa0c7c3ad07620ecc85890e5093a3d8a0b0c18f02c21f84001801f00260ebc1d892f308e21674959820b047a032489881cd131e2624499853b07d6115c86e41cda722000c2a181cd128e282405d84571e0d073616a854301b616fc2d685bb0b6a07342b0896d02be25aa2b0c7d5069e49920e6c2d50442036c3ea81b3075e0ecc9f484f113aa0e5c437882710ca0734992813d12d514461d783b10cc619a4225898888e3058497983ad07624aac228443b9dda10ec78244518f361bda0c7c161003e0eb400983b125e623ac2288a3b02c24bcc3f080db0fa2264c0018a1d0aaa1e6c0d592b305aa252c16e818e88a3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x640d4800309fe0e8c0d7845903f20b521d1c1a901e208b416a815d803202fc94881fb0a6205720f9c5d7076d06a61678018831f282c4d1894882bb230c4a34019835202fc00181f3031e00640ae89d312a605840d889a30a0a28cc4ba8a4302d608a40c6881b119e0b541c987db2c66165a168c265247907fe3f29274803306a40ff80190b6a099491e82d085c702fc9ad42d18006188c1d683af036259a20ffc1a913a607cc05f800302c206c42828a3312ea290c0b593e5103621ac0ff418f81e2063c0d891fc83ff232416a418f831e07fc00185090a0a05845198a4312ea05ac95782d483ff000c0d483ad075e324c4e941f3800614240f941f9817e06ca0f9c071035202fc001816109fe14140f989a3031e28544ba89d31466289c5218afd0e1a08a422985470b22233c42a831f05aa09c494841f383e625d403d895283e701c40c741f190da0e520d9c7db25a906a61d783b327d2057451981b112ea059c16a80bf000613fc2828a2714861f6c957909112a626644d18a1501c6561c038955e82bb2c5c00140bf800614140d48003075a0ebc05f86230a1259a205fc0030a1202fc4b9893112ea5b34232822d16de1f5c46888ef193e25ac0ae8669270906a6001850505aa000c4d181b1162e06a20d8c509000506a605f897312d625d4117845905b24b5a0c7c003075a0ebc649416189e6000a0afc7dd2d51057606c845b252a597206dc2f718f102fe1a582d480af201c3f340239bee534200ec7cd24f9004e23584d703ea145a001c0bf01b6000c2df80230b5a0eb400983af07620ecc00e80570352170c0af86fd031e058446d8cc913d2276c36b91eb080a11c4283849d02ba3d920b0c01d00ae06a42df85ad0006057c37e8161031e06c406d83b1076615dc0d981f3083a07e487381f11e0507e61d883b309360e8a0f9c3ad07620ecc85790b70dae28fc23586868367057c001801d00ae06a42df85ad0dfa170c06d85bb075a101420481ff0dae197c86941b1803e0eb400983b123be06cca16937f080a0324778418f800600740af81610b7e16b437e80570352170c05f80db075a0ec41d981b111b615bc44981b30dae1014866415f80ae06a42e180bf00060ec41d9815f031e06c446d86c88363278c22989da831f057c0d4801d000616fc1d683b10766063c0d8841d03e617ec77d947109363c0a0f9d2f3255506c60c780570fbe0eb41d881b1207e0c6435441b187620eb40c783b3215e4bcc0af801d000616fc011801328e242dc24f85191ea9063e0d492f31386057c02b85c3003a000c2df8023075a004c1d783b10766101420581f90bf63ba47779471086e3bdc506849f08d63a5c2168a0a82bf06c40d48057003e0eb400983b123be057c979942d01923bf42028ef082bf06a41d683b123be06c402b85c3017e057c22989db031e101477883812555063e34e80570352170c0af8453141a02fc4ed81b1003a000c011801307620ecc872818f08d607cc505415f80ae170c34e81b1003a02fc00180230026278c51c8a110876057c0c78a3103e713d41c0815c83e312740f28f6483670eb41d883b32162439424d90ec835306a400e83ad07620ecc85690db0366127487183111ebd06ce1d683b10766333485641a9803a02fc06d80030b7e008c2d683ad00260ec41d981a90366236c4e18cc90dfa27a436b90c121ee127428c8f6c836706a402b85c3003a036c00185bf0b5a06cc37e81ff0dae07c400f801303e650b422141f3875a0ecc2bb81e5189907c61d681f303e107fe51f83eb143106ce05f80570b860dfc0d941f98ad64aaa0d9c9e107d6276a0d8c01d017e000c298853b0aaa058434e89e10702264a0d4c01d000606a429881b10d3a05820d4c0bf07620ecc0fc88db13c606cc1d983b111b602fc88e89810446261c0d480db0fa6163c46691a107660ec446d8981133e03040e741b381b602fc1d983b103f2236c4f187d3003a000c2df85ad075a1bf423689e90e9e1b5c0d990c083f3015c2e180bf000610ec0fc89db141a07fc06d87d3003a000c2df85ad075a0b4437e8a190dae1d540d990cc85a302fc1bf89da83ff0df42b841f987d60ebc06d85390fa6163c467890103f20eb40ff894b01160f9c30682e30e6507fe1f580db0fa6163c4688661135e02f4168936083f3015c05f85c303f225ac1f581fe83f3036c02b85c3087600741f9846707d6577c0fc446780060ebc1d993f3139910ee51c83eb14210fce06d87070fa6163c9ef8859119e24044454057803a02fc06d800307620ecc02b89e511b628ec21d889d14860fcc85a853b075a0ebc1d883b308ce285422983eb215a163c91183af07664fa44e9870709ea25d40b283492c621cba1f9c0db003a015c05f89e507660ec446d8a3b0a760fcc21d851100060eb428a90c3215e42e4863856f0f2a1024862451581b6007402b80bf13ca0fcc28880030b7e16b4238837f0df9144636b8381149d11c61d883b321ce101487b443b87e60ecc1d880bf00ae279446d801d01b6000c2df85ad075a10ec85a92f30dfa293c2fb86d7221243dc20d90c68877015c21d8471142910ee02b83b3076202fc4f288db1476000c1f5843b07e6007402b83b3076202fc4f288db147614ec06d80030b7e16b41d690e5215e15ac86d86fd149e17dc20d86d721e10fce00e80570766) (ReplayFast.packedGroup 6 0x34a41808d72926b12ac499d37b19a92196a6d8864925f24b41f08ce1125e3292498c5e70cb524be1458d4e925b360c20c8dac922b1acc35a8d8b236e358a489c8651226107c2098dac922736ec2038dcc90cb161c2c591ad10ca107c2158cd490cb33942108dcc802724544328913116e004a22ec45b08ba318202fc03d00bd1bce37986e70b8924ae3f6970691430cf4450890a9253077489d4927830a2652492c11f093a11da48bc5db0076126ca4c490f81724ee2036c46100d92436116810082b346840ac406d8a9a4b1a034c06d00d123d62a6844885a719a416988f481db03b4012490986ea0aec10c43dd813e012406595670bce18dc32f83dd0cb5221e44383c691ff047c23c44678faa119c1a18707214923ee8cc88da91e71efc3db874c91e3153463b48ed8c7e1712301c6032d85000e0018bd091d7000c60248e180062fea29ec0030a792376001939c83bf000c0ef44b9800612e2263c003098d06fe00181be8087000c02148c980065b020a7c003029d231e00191aa836f000c0db48c380065b6a460c00329a91c460018710917f000cb7b48bb8006586a45ac0032a8901fe001807e913b000ca0d489b80064ff2449c00322f9216600191e690a7000c9e1482980064062410c0032499207e00192269027000c8b3480d8006470a403c003233d05e60018178900b000c88f4177800605da012c0030049171600185c485430a8414f8ec485433e441508eae8efb1df475b47e78006556c8a793b28f9744dc5598ebb2e011ea60018087165604423d1c2ab055a3bd23bec2ab055a3c6a3bdc24f04a2271c3be83030ef51df61278251138e0c0c797477b9e3e09b479f469b8c261a6a3aec3651216191a3adc7bd0d5515a6111856888ff088c23f45398fa614e23acc7cf2d5d1cc62a08a5e8e5f099c40347258ec64f72386c0712aa1134611484d08dcb0d5c63d46cf8bb61b92364c7ed22e51ade1ac8ac8889b08bc22645658b0a159234ec09d275900160028cfa8d1b00146a94687800a361233bc005194d195e0028dc68c2b00146e14607800a35922ffc0051ae117ee0028d408bef001469345ed800a334a2e1c0051b9517060028daa8b7f00146df45bb800a373a2dac0051b3d16b6001801f248d15b61c892828ad70d14afb40fd845a03f22b4c7cd26f114e61a492708a3308a47c64163849a058a28bc3b51c1d145633b80988a230d3c7bc44d18a8e4c72238c5551fe511b610e91a488d70d0485344678faa551a228d2a310a5110e02b8f7f1f3609d470f443b81ca44aa21bc23d0b3910b62ce8209067509a63e68596803f09441299185003d07163e796f2803f10b43cf81c5003e10dc4a8845b1425007e12982510582082c12791210c0e501c0e294310f7e4ec412982510582034c3cf824f003e25444ff89d105ae1f6c19f825d00e25bb200fc1c50f3e1f5c00f82d916f9007e12782512242183412982c101a61e7c008825d1f423fc4038926b04d240cc00f96ed087507163cf81c5085a093c12882530022283c520894d05b610dc12e8fa11fe24484038926b04da181c1b196ef13f510ee0e2842d127a27ac4fd87d7045a0d844068a02803f0714216894d1286007c49e4437838a10b421d8437129910ee0e2842d08ca1174507443788b2250a216c0ef0cfe17b20e2c25304a20b04a18820b01a61edc33191850f3e170412785af038a10b4b40859d086e159c2ff8ec1136e25ec49a8173138202ec10f846313e910de3cf825104a64614a1887b70582082c2e085af038a10b42ce968101a6198c127801124ee10dc2ae85ff1d8217ec4db897b126a05cc94089c0886f00442d792770f3e0944129918528621edc160820b0b820714216859d2d0211442bb442d8f6e16bc00892f30b3a17fc2b4927703d21bda1f9c38925c1062e03d818a87db0f6cab6415582aa0c521f5c7db05ae5bb21d9c2370ad207aa1d8c22323490ebe3e995a0875b18048fb43a38072512200fc22f08b219a400f42e39206541ca1242d58e6e1cfc3e241fb83ca027c98741f98fd64bcc65d4141807205020d8c7e50e961aaa0d7d6b31f1241442029044831f000c3b4876d2e3105861118221043e2a8a0aec52f0a521d8c2bc40bf9d9e40fc2149054803f1f64961401988c6115452d4003817e063c16a8019045e07ec3ec815d000613fc28481610b7e16b400f85bb0b6a26b447689ab1272059c4d19091134a25f422c81f902e64b3c0d4c37d0539063e0ae80030a0a16fc2d685bb0b6a207a0aec2d505c6000c27f8161031e01c40d781b1045206040d48019017e0eb41d783b303f245fc0ae845910d6268c1f3881b14120fb43a08e3d2a950b8e00183a3031f0b540d781b1045206a400c80bf03f245fc0fd845910d605848c0818e836306bc0d48019017e000c28281b107620d5c16a89cf044e5b8417143b18362000c28281611462160427f8a210032333c66e81af0d0202fc2d685bb075a0ebc1d983b10dde196452587cb0c9a426c846908909a2127435b881703150ec60d880030a0a13fc51081af0352006405f83ad076638f416a87d90f5106c6001850509fe28840d78a1f0352006405f83ad07660ec40d887411c7a0b5411396e12a9506c61d8807103610ec600183a380e20eb41d78f868363491405f9402835f000c0d781b10a0a25ca0d7c0030a12)) (q (ReplayFast.packedGroup 6 0xa440641478052456a092c02922f104360148124816300a43e2409380520862048c33d28165594b6f405b813e0f74a5f4033869a4a42014c09101263384014841b083a101402d8dbb19a2482c019827f1a9d016e0498029083a106ca6d8d9319c900ce0148093080a106c2c3858b1a6e536469240298126143c125805b0e4613fc0148dc11a7a537c8db8dd1006633f2014c02907ca02c4a228dd08163016c391802907ca024c24d86b32d96487c183803b1a51016e049802907ca33842e683db1b423234038850f049616142c4857b1a0a33f401c89490302142c24984bd09520edc6e88dc110ea21f443c86b3023e1fd4454881511ce11dc1fb81470dba5b5c26981ad043a063440b88bd10024bac02d843f1101024e04983e10051024e6c380290126360c058840b199635241f2920b19c209fc68e40b19b0e024c6c184091b2d024e6c394db1b26365c2118cca81230f94014c02912a900ce35796ca805f1acc48b402980520a040178c9900520cf4287824b042e0854106858b0066024409a8185034e024c1eb84bb2a1a53dc6908cc1021a34949338d2881271c8c68e895119c21d0469d893d2d9502460198723005e326467687c3012233843a083df1a76347449e849b1ce100ce017809319c202c467683df1a3a34a420e80328163024c670802f193200a419e850f049608542c28589041a04d40c281a71266142c69d84bb095234748418d2c812700bc64c8029067a143c12582150b0a16241068091034e33b4285818509762542048c02f0c1a04d41d5803392a63302014c02f006600a468e83df19c232641458d148053251c0178033198232643dc80290e461d2c3a183ab1a7624f42538e708053251c017803319821ee44a58029129e175c1828d3a805300bc0198c990f72251c66080b119c20f646908059129633b41d280291916143c1258217041a162c24984bd095234ec69685d7127a07cc08f8e2b2d9621d443e88790122060c454881511ce3444492847922b25b5ca8181ad0eaa1f246928d29021a024c8e380f512821fca058c94b19da0ed4014895103022442019c7b912aa00cc48a84c91072252c2ed83a5005a091c287824b07b21f0402c894f092612f42549409213a21d443e82b105562054677896112b23764058959e92c3143c12584a90b0e162ca6c8d4f1aaa024cacf494fa3f2060420e894919f924564a3895504fa330a41cc74b099100ce4aa87b9006613243a583df129633d2019c955128e00bc287824b10722454665894f097a12a46cd8d8b0bb2047c264858b0b0e53646c183a907b235f402c8de90065253e4a3802f129e20e248ac50f2a56092a41cc50f049616142c38961092612f425d84a91996365c6cd91bd1b16459448a811f1072454c473951892c3143ca7d824a92b337648ac8dee92ab143c1258955194212eca7b8ca5129e32d42048ca892ab251c648841108523294a6d8cb49223143c12585850b0e34742e68955092612f425489111a7634b443e8879127a047c40a88e70dbe53fc0a349558a1e092c2c285890b0e142c2b787230e861dcc3708d3a92a7143c6b6824a92a3143c1258d1d0b9a38ac6968d3d236e34ec4a68d169297143ca96824a9293143c1258e2b1b8234f48db8dd1129a359a4a3c50f0496085c10681132b51251611487052a391f0e287824b1a5a537c67647c184fa352a3dcc02f1a32251464e44c9850a3382017c02f1292143c254824a805f0c043dc8d750a1e092c2c3858509920c043dc8d791292124c35984bb1ade175c25f802f03e621e447386df0ee6254467847b992aa252c3dc828d19c11ee64a983010f8608543dc820d0f82178c4a3920b07421aa4485921b0671251e26489490926143c12584bb095212fc4a3895312b2252c1808217042a08343e0810d12c203d453283472bd6295a4b0ccbd199633a4662895692b333f46e88dc12116361a4a3c9490a1e092c25f84bb005e12a44a5849309920c040c2894719ea34043598351243d252e2648cb91292124c287824b097612a425f802f194232b464a85d7023e1acc5f383511295255e2eb949092ab13fc4a4495392920c04287824b097e480a4a4c301042a16142c4820d12a625240d3850a9293254c287824b0b0a161c4a491f892a70c3418084c90f821ee43a6858507be188c287824b0b0e15bc26487c106021ee43a685e30e46085c1068773070a46bc0868be51a92357c3708cee929305442b844c99292541467083010991254608f887d102a335c0a3494f8a1e535c125404f809e51524a6c5d728d9252e650921f1971250e2f289429293143c25e824a9267143c12584bd12651326499850f0992092a4a3cd791a1e061465c402f928e00e40178c94928f33d40158ca0928b09f46a249438c7251d249fc5d92a2d24f635986b51a5a46dc68b493b89fe14041b24939869a2fc222ec45d187524d622d8c0692670854106874123f20f940d346af8d5e1acc35a91f51ad124be4688661121924b655a85491595244ea40826490cb16e42d5865a8a1f2194489850f1259244e206850f080e361a287c3df10ca24bc203840d1b0e2194497850f080e0f84654450f922621944978415080e143c67c8cd48a1f244c28784c3198d143e670891310ca24bc20a8407126a24cc2498dd11b82143c08f86b307ee22a447b82850dba) (q (ReplayFast.packedGroup 6 0xfe31c803f06fe1e443c383852a5e005410a815517c9085600f86750caa27f4b7f415586fe54bc073801523d226dc3c3879b0a5a0e241c287910c72007c07b8b2d01620854132832d13020cc438e85570126195412082cb059e30b46198b67018257ca01fc65d0cea4cf401f40858356316201fd4810cba26dc01f808506fa08c4a9780e7124a5c2a042c38b06de0214066803f0c72197c2f285e90cba19d435587b50fca1fac4d682cb059a2aa45348aa318062a340b080c1068e248c5bf8a9d057616240aa49ad86aa4c4a01fc0850cba00fc1be87558cea1aac9ca87eb056f0b2c16689e6807f0e2c1b780850c72197c2f285e90cba19d44db86ab0fca1fac1228e09056e0f6c04693c1007e44dc18a833d05960b3452c8755180626b496f88db0952279215bd1cf2aca0aec4bb408581c626dc00f82b713da0e2c14c8a05010a2452502c0e313da0e2c14c865d056e0f6cab69137247a018c33a86ab0f661f1c4b486390cbe17a4321964b0596007c0438b07004a120c5c28a0317ee4f5c9c3801d119a23e49d584531815280e6188c13282e30aa4f6c37d04662c7c08842b78cba19d44b480e30c72197c2f285e913da26dc147958924b6043c1c58b0706de011418a833d26960b2c08780ab2c96197435587e50f661f1c32183e7077e280415b8b65161a30bc3d88c27088e3084594828b05c5111e56c947326350ade16582b715ae2da4229851316ba233c56c88b7284a2d8215bc551239611fc22388cf119a07d440d91a11086074415b827f04fa39b49f2894d1ca928061f383bf2c962dac5898c3718620c742a78c1d24fa139c4678c45184927fe10a82648ad70ec42b588ce93fb02c410a871d04c925de1228365064a024a151c2ad054625dc7c744a3894622024fdc881094e441a4f3caa915462a5c3ab89e693ef032c0f584a90a16121c2b749f585e60dd2464c6350ed31da42e2471b8016232229bca2f0e3617121a1ca9106862a8a21ec53708790c4618896628eab2aa45508aa30eaa279a4f9ca9b1542505c5514013951a2aa454f8aa715422a743838013275527b62f394c693d74e54924492d925a14cc29b8abc93cf279c4f4c22914b1279e54d8aa3181e2aa24f2ca5d153a2adc55d921d1555278e26484cc8edb4f5cadc41bd837a0dd43b685c493c3180c8d949df9556116455b49dd808e56124edc7dd2e2d276626489d7825e47b23c9c7930161166e0f0859b048927561b881d507151c7638e87190b89201600f829906e2201404949d387c21bda157cfaf055e3a9a3c0cac30f01273622f89cc93a34eb44cf417fa6ca032c0bf84d2939f18f405849cd88c251823d1c7a32bc5272e00f836f05361bcc18a49c99f2a3a3c1578f2a938b0dfc9ca42ab9dbe0aac7da49c3965a0b0a4e0c6390b8926feb8186e8937b006c0bf49bb9dce0aac7de49af81620dd4183872082ef007c14e8177135d16261628589136f0dc4052952e935f0dc404949ad95524e8c55149ab8422084c2d68fe3236526963c387910161268ea70865c933f1cf43a480b0933b17a44cdcbf90cbd24564028914933319e40d4475f8cbe1d7c2e249978322066404946c58dba1b1432f499389c20f9a4c8c1ab08fd263e89b86f69313029ca5f4987ad9e4bb24c0c60913751b8e3ef86a52c1a0c6440f86e311e525fe183832d0dba17122b8c5750af2131cb12415d89ce136c0ae8570836f09940db81790125232600b88c892fb1eec3d9874c92f3012433a955b12e925de78e8f970bf23e2a4bac0cb2b12033a4b9c3d9278123ee26d92488807027432091e911f6100a4b8c65b166e197a39dc03d00c64ecc04682310e7525be2f2966092db2fe432d496b8092032a001c5a70b6216cc0018b3a92c713cc1ea41a18bba530a0cac1950342024a4b0c4d3019525660db809292ab29f453c8343151106fe0df852a92a71e1c1ee4951898e149a4a7c7b50f7e1aa24a5cc1106822faa150d31101560a847d082a5202925263f69600928f131c296418f831e02c24a0c3f7279524fe7669041081640fa49ed19712675a9482a8405209105d60ba81329257082c993492582e2024a48bd5bf23065b220a9d0c907c23a120a5c14b02a616b248ac23901c6024a488c3552d0d24262f388ea91db095c3e1827d04fe3a32470c06b00ce024a2edc4a7006e07cc43c88e710ea045408e86b50bb624fca2682e08bb7176c92a44df88aa137a449c5d724d117e625385f923aa07ca440c88111263dcc2508f569127125424b8f5c91033d647bb48738c020eb4350885390a6171438c80b0907303bc92048158fa63fa48a58c4690271e1c32f480d864e0c941cf87e7814a024a3e2c7152b9108063ab82008f873eac83782851ca11f061ff83fd0c7a14aa3dccc79087e0c1c4764029805224223c2c029125501a6014806880bf00a402f46038052180a16ac02905a91cee01487e68dbb00a462446c580521e121cfc029073d1abe01488e08b1700a489c4589805252e22c3c02910e5078e01481e28ab700a42ad458580525aea2bdc0292e09143e01495d489a700a4b0744c980525c1a23cc0292df111de0149412887f00a4a8843f78052553a1eec0292ac10eae0149170860f00a4362424b80524f1a10cc029112504be014812e842f00a44094215805247ca106c029228506b6014873a8307) (ReplayFast.packedGroup 6 0x4b2434e803f0c3248f48d88311021215ac8fb4311807e187c30c801f259245cc3ef838b053617141b787b50c4625a491e87552c8e445c37683150d9a12bc18846ed8d7e1bb48cd48138c0223840db4755a2e6591c3da87df0ea91f1630b818f03060e2a3d8d4ef26ed1e4e01f91b107ca096a3c4c7d10e651e0634e82bd0b151da634e858a8eb719443d84755866e1c6e172838a84b701ac12d81850f011b8e1798303026519e605881250ed1191e2028efc855b030c463429f8ede4e9a12dc25b203a0a7c7dd425b855a096a0bfc1dd02fd017e01e95cf00bd182626980ce8c0b00544de45878fbe03dc35543d38f661d6a1d5c7e90f890bae00595cf11c1057611981ea818f12ac900406b9c7e0ab488740678f121e4a01fc067007e01ac33a918502ba0bac99e80c685d71f7c15b878704190576353806a818f031c01f806b254a039c0338675073e007c0ae808906aa226c3da86aa82bb00fc0359185018e4b2433a92a50426082c108815c818f019c01f806b230a52048fb401385960b34496801280d701ac1c2803f00d6031c0e98318818f00fc033806b018e0b0c32e82eb2476481c17b895c85d70b1407380c72afe3a8a063d2cf2b1e08fc18c867d232247da035c067007e007c5f280e3259e563c04087bf0f6e0c6433e867900d6455a033c03f00ce031c17592a504160d4cab842eb818e0e14063803f03a6197401f8319058a084c10592cf00ce031c1c1835307421ed419b82f7184506e636e806a818f031c353803f018e4a9403382b703720b06105814b22590ade33a801f0ca61f7c32a8787042f1c7405841b9807e031c95282130416084403391850cea4b240aec6ab0f661d54014c2e50051055616582cd1545031e033803f003e2f9496787bf0f6e0c6433e867900d70d5c379874c80cf00fc035815506c60c6416182c500ce031c3f683d3042e06e2063c06b007e05541b18319058a05740738213018e0a8c75194eb27910a8e15b87e3042f1e1c160415580d600fc063891d254a461403382650b4e057430485b302aa3a8c10b803f00d6031c48e9185254a019c489415580d600fc063891d230a4a9403382650b62169c0738213041619d495194eb019a46bcb8495a90196069c0e3802700920c1417983890546197c4f28fc2818f038cac7823902aa4c52035c03f00d6074c06342c185860b1403389fe856f51f45c1971083a7007ca03820b05820b1430286790de6074a063c03f00d60c6416182c5222e019c1c28265037251f40638ea31d120f9a0dcc91307a5031e0358383007e0c6416280e700d606e41619117018e01241f341b981c6563c11f917502ab455c2c3800b03aa261a035c03f00d624748c292a500ce09942d385b103721f940aa881324c106e601f806b123a4614952806704ca18242d985a70cea5ba4951836503720adc01f9185003e1b8c10bc787042d06e64858365007e01ac48e9185254a019c1328609042219d41d581b90c8e244c17b92610f660dd20dcc06b06fa0332035c03f003e038c967958f22ae1ef4b06800b00d621640dc82eb07ee0754abb42eb81ee0e2a0dcc2eb0372261a175c2eb06e91ade16682cf14c515ae00f836f05320dc40bc802880ff16c48fb403f807e0e0c03f439f802a1c6a01fc07f007e27b41bb91e913a601fc2b5839f12ba0be435b439f80fe15ac1b18319073e0c340ae837727920b1c0b782650b4e16c4a9180d0873f00fcad7809d122a53ac34e807f0ad60d8c18c823b13da0de40ea953f0b6216e427a872101620e7c704892b19bd27b648a80cc8ad701fc01f856b14120c641e9807f0ad627b4504c7e918f20bec3e249ed8ad601fc5069175051e31041c283832bb63ec416682cf14c627b457d8acc93db11b4465885b06ee4d0c54c49e1859a0b3cafa456b80fe28348ba803f0d4e56bc74483e7222e4e642b587e909e627b416380e7275a27824f6ce892c1a51fc4f6456ba22e0c6462082c701ce0e149d695db14121f241c18fb1059a0b3c5668a9314c608a42b54a0d922a575c03f480d873a2032505c0c5036d28263f784ed13c127b64f683e6940b0ddca9f4915a79a01fa46dc2130df7588c19c45f1871615e42ba84a911b5151616582cd155105760a58301125501fe03f803f0d4d01fe5f280e302ba01fc045931480ff2f940ae801f013a17c4a56807f0a8917c600f81d5018a24522a2cbe501c6496c0ae43738496024c8f481d7123105761b98be501c60574119811086e702740ae837317ca038c2a24373813a2f940ae80c5003e08cc07181d5012605e4af685b1035105761b9803f02ba28121b9c5f102bb0dcc9e586fb02be05724f2c27f281905761b9837f17ca0274067803d0e8e01241f3937718861a7405591e913ca4e54296815d24911bee34e809d17ca038c37d87dd13fe03dc16346fb988609942d894c486e700fc1b986fb140b0f6c5f280e32a764f0494991371fa23a2437b46fb86e617c60878be486e70e2c1b98299053600fc06793cb008e012401e8a0517ca038cb2387470dca0c643f880b106621c7c2f886fb0a1528165f280e307ce445c9cc82c7188627b6279967082bf1c541ab815e93cb0b3c1658c2916ce30cc9fb8c2c935b1f7421f492586ae0c943f8824101250cc600f80b1058e1c743048264842b1544a8941558cea007c3f287110161)))) (q (q (ReplayFast.packedGroup 6 0xfc009869f2546188c17c802906025c0c1a886e8821700fc311861900261a7c35085dd003e18e42e2830708f2042c18a8365034f0adca63410b807e004c2ee91b5001a54bc1bf94c680d7177432f4031ab3a0e2a014c013007e1a7c35085dd018a556c4b594eb021601ac0148031034e08ec63895710b1203acb7e89c306f203320d3c3d92b524e44350810b0d3e177400f81e31b6e4a948c295710422084c07589472dfa260415b8323028e1b740d68770821717f4300810a80d70314009803f0d3e0b3c166955b29d601ac02fd2a5230a017c07584fc80d70314009803f0bba1a8434f82cf059a01ac28083e505f2556ca75801f0c7254bc2e286790e32069c19e94e106fa0aba0d3c69d00be069c198800b12510b3ead482ea859b00fc06283d90c32188c009869f2ab653ac4b595a90d42177400f81e3254a084c16686dd0b8a19f416742cd818a007c009803f0bba1a8434f95a92ab625aca7586230c32078c95283d9107251cc108894705f21da430686ff0a220b344f941e38c721a742e28a2f0cfa142a085c10b03c50bae9bf80cc835b06b4167c57b0a1506b63c284790999042e34e91848063042cab89191035a0bacb7e40298c6e0e1a009c0c5007e00a4018801308de0f9428383d91fa244f49e080f9059d11be01f80130052031448e8363063208ecaad94eb07ca0d740d3c05f034e2c94163437384261ab416340138052004c1b1846e802700c401480c5003e00fc33a80130c2e1f9430e806b1d461ce42c5871b0f8a4eb458a82bb04621f9a035c6752ab653ac3a586ed00be1e0495240138cea00c4014803f00d606940cb819d0346004c75189c907be1aa43d180510fbe1adc15d880506e60e2a35bc0c50a8a0be400f88dd022e00c40148181060a1df42eb86d717cd004e03580290346031401f801305d613f61aa96fc802719d435487df29da00a428084f50a0e01ac0d2833d228a4614062854505f205543e9802905820abc0f4837d2a7e47a42dc935d0ca2004a157c0c50a8a055416582cd153a2a345348161124501ae0628031005200fc157806a814b029427e42f9818a0b3460142af8cea007caad94eb00be4514300873b162a47c4066405f87ca24aa018c029018a00fc18085e32ade46d4186892b001a00c448e836306ee486c9984031aade0c0418682f7125619d48a2923926261ed43544029807e017c3a5803f0062017c157802900d50abe3f48301236a0e841bb80db001a082c91c933080bf00a4062803f00be0abc1ef87a305f21adc27c8f8506060c144e484a70ef91ade014805f018a00fc1f2913d055e3f4407c83d927820b3e167946085f300a402f80c5055e31044f08ad0855f1b24018425b853a5bfc300970a80bf0c64018803f0bc646d41bb800d0d9219ec90d88888063031401f8be50c4600a401f805f07ca44f412d830506ca1df418182f3062e272401883df0f46129c0f9887504fa0454a8a82ae84b700a402f803f00d70f9489e828715a1017e062876900520c0474482cd18060d441954029807e00a43a58029007e46c4062806b0fd20e84105810b0d6e0be4a75805f04b61e049fd42f9818a00fc014806b0fd20e8408586b70416005404e95bd0f26455c17c8c788217082c3f4801f0c3a185c33a92a5228a1ee4494800b2df901ae014803f018a188c5f24029807e031418c802902160e7403582c305d60d4cb7e406b805200fc364806a8217031418c955b29d600a401f83e52362042c162825b041655c435b410b807e00a4062875b00d719ec5024029818a00fc1f2831923622f94085836505e60f64a7686a910721ed43f587df2d1a204c356880d254a01ac843821101f200a416589e690274ebc8a2410b818a0c64aad94eb0ed22f9401f83e52362096c1ec83df0d5220e43f587df02aa151406681e9226e1534328810a901b1a7415d80b10aca1f7cb4689d50a1d017e462805e8ed30b3406282cb14b11d6e3f695aa835b06b434e82c28e370b1c161858b01ce4eb2376c769058519f623c89e2895f08d4ab843f793ea0e2a188c8e30f220c42062c03f07ca03140874311895e238a062d2ff007e0c441fb80c50e960c6433d92cf2ab653121fbd3cd018a0c4401f874b01c60c646218365259e0c9c34e89d5124a02c2062c79f062200fc964923d0cea1a7404e81ad018a17745fc81472a5e21cc38e919d06c90316071879f247a4b2404e803f0c020c4435680c50d3a19d49e5867d13021f7c05840c58466075406283f7036d19f6188803f0cea4b2434e923d0c0202744b4879f01c646c405593cb019e0994a578981007a012440680b12c960e2c4ea87c7060a0a6c30f85c50d9a15ac1ec956d2332251c1658a030cfa2d943ad8c268cfb4f5c3288fc304fa3a1a2b5d6a30ae912be4a9928685df02041774323919219e4191837486234f3497f80e3003e00fc1888233018607540628813058e2664ac74311807e0c442ee84af259e4b24ad244af86222fe401f85dd0cb60c4434e8bf9007e177407186750d424f2c1984311807e0f94188803f23621d1c25792a32526421a257d3cb2c8e0c4401f91b10d3a02740678045095e180415e82650ad626b438d85568ad700fc312867b0bbe07b414e44af81c600fc8d882c72bf6310c33e89ca862300fc91e86190622002c01e875504c90c468b987df0716) (ReplayFast.packedGroup 6 0x96c59b861907ca043c9bb964712820b4212dc96904b60ff41c9964b007e2c5c38d923d04be1bcc306831d09ce56e42fe86ed0aa22f7a18ec3930d8656e423385fd13660c745c946f3807e1c6c1c98b1706ca096c91e91172ada1bcc3cf86a7133a500c00191f68de700fc81986f32521096e58b875c831f1f9412892c90cea5bd45fc92752232063c12d453d8d4e14f44e3424b8ec21a9ca4082332592038c91e970b2bda092ca974761875a56221fec03f07fa1c6e1a5833f15c90ff611983930e3650b43f593c503d259e4088810f01be0f841fe850506ca1ba238dcb170eba56e43b090752b7200fc38d823309ce1ce49f0932300e24c1c3794761807e2f1a3aec03f15de2f5c5cb846b04be48f239dc7390e760bb23adc1b317ad1b0e3618bc48e77114c57547398a9a2bd238dc7d50f9e2f7a379c4530a9a2ef2378c1670cd6534c26a46ed8442213ca318b948d932bcc09e8b508d872ec45798b512cb22f7a35bd3d315dd1ab6741944717611a9638f850a8cfb19f45d8834b15e519f61a6835115d1147e28f856e8cf319bc33886f311e517f65a89463167d04962d885b90e4204922c4c57b0eda161e5ec8aef17ae2f049188b4c8af72eb45d88ae917664e8c5d34545ab722ea4574951317650afe5d68ba917622514574403f857e00fc29ec5e92c9d144685d91df1de10f8eb9283d4872b179437e43798ec2144475541b98e2a06e211cce5d213e0a147db415d8f9a4a6a070d2ed02b9010e210840708323baa01fc37903fe0de401f8043057e0f8ca40810f2c0a08e415f839507ce574c07092e6872b14049bd40918122500a02fc34f0de1010e4b4803f008625e408740438086017c177c7ed2b35017e021803f06f2017a062c01507a9017e1f383bf057e190c0098b2f021e591c055958924ea2cdc964964b07161f1c147836f056a0cdc4228849108e0cf445b88d310da0e54500805f28e65b44062854d0039068623c86fc808700fc1bc82bf07c616f46d3853d0fda0e0c0d0810f267a010c9e585e709da11041f341a1807e0de429e82bf07c652043f696c7047e369c2de801307a6043c9bb804305de51cc2f381a08a7b0d94450803f06f2004c72194012071145e296852f095247b2288c7611d59143e7349095083a3b82124c167049113f67659033083a40ba01fc03f020e1ec40ca83e10cea00fc3d88379020e042401e82bf00264cf435587df012616f427e88a106ca40cc8178405083240c4157903689fb556c0bc446f880a40c201fc675007d0f8e1bc8586807f0f6c15f8379267a1aac3ef96351336179c2d48087010216f43f580132ada0f8c07197090d5e00fa1f1d56d11421d741b291370dd10ece0d289c6831f1c440c743798c460de21cec2e702e90de615f8379070f17744cd4379870a0e24b2d82bf0f361ec43c3869f0d42004c97083792c8e0f74058819f10421b0c295945f070e08e43048049035d0e1e0098365114240dc819840720610de6b2d82bf25c252b49e5801307c61e6c0ef81ae86eb004c7668f9d054a404215fc2bf0d4d0cee172833a8663102477f4323a0420a9c7ea42f98b4e16cc37e42eb8056249a166c5171cdd0afe1ec82be85970d441a58b68857f55b4964965b0026027489b893d00920f8c4ba42b780265b4a157c1e925790a7e1c582f3053d0aae31f80b085472ce4586421b97fa595a104c7e50a7a509c352874d0cde1bca0f1d22b03c60aa415f41e39d520a9c76141bd8a9e2bda0d6c2f706020cda0d3c5fd0e4106861f381af07aa136c273969c833f194c32a8807042d05563c386350cbd052e49f841d080a3b3a085c5cd0b924122075c013231503165868c2f284a308202fc013007f17c40d74029866e04cc3da87bf2231004e01f80c500261774014891d0622017c075835b2b4a0a8a075c05f018a00a401f8013062224743f483a104160b141c28b8281430894538405f802600fc0d0802980be004c01f86a10bba00a4952918501d62604b7e86dd056e197a014c05f005200fc00986a10742082c952405f802600fc01485dd021626dc1ce850f0142017ca97410b802618e4014803f0d3e1a842ee801f2ae2082410591450c021714183810b02671c7419b410b805200fc00985dd0c72096c02fc37b298d00a6009803f0d3e1a842ee801f00be18641818029254a4614108821301d65bf415b897f066e1eec1ba88bf071500a600989b70052017c0a58996805300fc02f80130d3e0314014839f242d00a60098639136e00fc2ee8133034e097c01f87690c460be402f830d026a00a448596fd05564774470810b04360594a2b93f4826700fc02f83df0ed2004c350869f018a007c2ee86190b8a11e431182f9061a04d4014860d138645144648679041628bc37f871d0a22242c4dd82ab23ba2a7ca10815509f2167454e879b0dae1512085c0c505962a3202fc03f0216017c01f8619021600a4009869f0d42177400f89b70c72171418384c9035a0c041b98133033e0f7c2c480510b59067e044819f0b5a143a0d6c03f00261a8434f801f0bba186431c85c508f20c1c0858315256a46d449587ff00165bf48a2410b807e0f7c0148013007e1a7c35085dd018a007c31186190ed2042c95291850422082c10980e701d65bf44bf82b7035a0f9402885ad037a04cc1c584c913ee55741d9936a835b)) (q (ReplayFast.packedGroup 6 0x16240a5865d0c6e2dc407b844f2e111ee63dc858890432afc0584815882e3b323dcc6cd07b6052c9e094be8c431884823906f1e7e0e8c81546c1a54647a463f46bb8d821aea310c2770c373fac7f78f2f07463fe21d6c61b0c421fa4a03820b058e0b143dc83ac90274f0489b471b8e362e441a28ae884db41b47d4826d1fed203698b801c84932ebc5ed8af104922f2a3e2d03d1e66129c81746598e6e1cfc36e967a8b5701043e2437986f2495a0dcc5ab0cb1021e0b9808701ba07fc3f38be4810f204c04386ef02be1f7492891f6810f018c128881303fe51f48fb81b90fd22f9497d80871019204e0b981ff06ae0d7c5f280dd23ee51f43ee8063130247dc36e85a712e12036b7191f70dca038c357838a900f411c815906f0bf23cfa402c8b5089d1f9e0ff8ffe8f8b481c93547b1a082409c82f85f91e711e8e56d850a8a4b14944bb479f80c6038c8ab479381ee26923c2d0b3213a3f3a3c0c35b2cfd16de00f8908800716dc00142eb893e0baa169c45505a5050624e81408efb007c475477180263dba15cc013057112062a784808edb004cb5645f9807217e21d1c4a707451da60098b008ec3004c48f42b580260ad2159c01305651d7611191ca8ea705c448846ed8fa648822bdc03b2811123e28d84b10b52100400d85ab091d11de32a8653003e1712228c49f13290fde3e892a886f318cc23b4319abb2226a15fc4ad28a107fe01f86cd2afe0f841f2803f0d9a07fc99e86732c86052c0b9c01302e507fe1f281ff08a20afc18c814a857f0afc3a9836507ca2cbc914881305ca270a15fc4510ea60f941e99229256a00fc36692190cea5ba435587df0eba4a94108820b02960de419e83f70dda004c13f87610af6139c15f476180260b5c60f475d807e54bc15d837d06e225da228c03f0d9a48a4a5f875307ca19cc35587df290211441b28b2f07b6236c9204451807e0f9433996e9245220e4b6880ef08a24e541be89b712ed1d4e1f083e524524ad401f86cd0eba4cf433996430ea51d7633a922907ca1aac3f2803f0d9a0f6c41c94bf0e751d5616b81b28ea71ba40a5827b06f11cee374814b002619f2397d3d10902154c5c746f3a7a212045bb414b829624fc82784111da11bc61a88aa68ddb14c40f546cd801a48b2364ca8105ae2e9a2a2c03d291e0232202c40508365912202d093080a426229ec5450a791b1649c8be3068e306a361c7ed25091ade21290588c8f30c42a98c168ba70cdcaec8178826704cc12883328b7b1fcc92c43878086437478384112175010e02183868947126425190c68b13162476b92bb1da116262c49041085241722c4c423083a41222c3ce5b04fa3ed22a2c5450832107c84442a385460d2c1a88c2e8ae309fc84b456b8fa630da2a2d0992102109484a44838a1e120c2108eda8a7b4284842841b212904b609680928a6f2da41a38b548a5b57a49624511a12e2cc481944838a1e4212240c5550ab231920d3c5b90c7e069c05844478992254221cc4391bfe103c70344398852104473b43fda20e27ec919888087e7581c2ba43ed85160e5e13e8fde870f14448ef864685df15342a38c1c85a339e40c28f66859b14dc058429b8fbe067c354411182221abc304424b95d21cec577415580ae3e6c71082711f0100fe0aa925d007d015e02b872f04fa09ec7194155811600fe125803f02aa043c07b87df0d561aa430c83f3033d092e01f80f7007e1f7c9be403f8cea00fa0c7c61f0b8905d625484bf02e900fe0c7815507be0bbc01f8b17070e286c1689589031e043c8d8861f2ab64b243cf94ed129e19f430c81550eaa0e2c12582e5060a0a6c24985c50d9a12042b58401035e3f0c13e82cd213a46542048e64870f0e1c0c742d187ca063a125c24b0af62f1c2c3418f831e043c168897907cd0b460c786a7021e482c8e78b17267a00fc33e940302aa0c8435587c72dd2190c9bb83d3077e0f5cac492c92ab654bc1b38305298e171c168844709ce1622168d64b0cfa142c16885310d6e0e5c5d6854d17650e5e1cb886b103622dc1f68bd7284a2f221f6c6f116922f3c21c8bcc85a3592c33e82d115d226845d68bb316862ec45d482bf0a8a057409b85d30c1e1d4c14582850ea243847cc42d1872e56e44358bd715de31145e4424b8af656e42c3418f807e4cf400f8b170cfa0554043808101c61abc964933d07160a6401286a717f21aac3e3933d07a601c4b74803f07da5c245c284830b12139c12593d70eda063c5d290dc84972eb4577962d1791063e3b6964c82ab063c16883190496187c0aa942d0fd613b450d86c5034e096e3cd8da682ab0b44125860d031e096c01f86c3070a00fc12d818f0496183416886c30fda0e0c1bb831911fa08fc45096c70d92043ca39810f01564ddc30c861f0c1a00fc32f81550b7a369c36e85710dfe069c29684e707fa2f5c5778b9717b22d347088bc087fb00fc1fe853d27ae547a364c3e504951b0e5748b9117622eb4ab9827110290b469e682d08bfb1b245e2453d95ea2b9c4c88ad487fb00fc5798b5117362f7c4118ba285a3092c0c788a104b600fc5748b9106ca2ec4306803f0c3e593c7cd82d1102a09acab9424b84960c763f692748497063c12d803f15d22e441b28bb1166e14f45d9825f04964fd45a1885711a611b4168c9691759063e0c7923c84b7) (q (ReplayFast.packedGroup 6 0x15c068847d001a069c075867d0d5e1fb41c1838506ee59fc124873881d70bdc18780ea834f080c0d38339066a084c1729330870f46bc02b43818a5a461441185dd070253341c343818c72177401f8b1f019a0e0432f482390460caa155c2ab2a7d208e01f95a90a79205653e81b315092036051840087e7197c31a863707e6010a1f1c0cb002a0f8a403d20b11bd053e105814f03d51f9e05180928c0700fc30187e70d5e0e141bb873901760d445a847e7817a030453a835114a51ee637880bd0c050ba619a82e9103d009603480248e7300fc5778af515ce1ce456a84d310191ea610f8a6089a708b41118a528193134c064479f9c3607041a88c1a8de31e7c1a586f08f3f29641a68a648f031e0413782871c691e0672282751fdd09ee13d82871c4d1016202908912b64202025c04b2dc91dee20b908e8ed7030405e8a6a8e930794066473d9bf63b8c1428ea88d5f29541a88a888d474c5c3ae469d9f42110e7248155850240ca02bc44302aa015caf340f3a3ba03cc81946058cfe1812312c03f0199181607782c8896b12d4301cdf5051a09d475e455b8c025c3a0d3c67512161fb40d3890b2e16503a101c693228a080c48545458162180c39040eb802603ac13a861a8a1f177c31244b59dc637ec13c8eb88907089cb5b447d80960342238d613150911be84b8e5b050a3ed2201c3bf26e10eb645a843a870f120c2879080865f22d4225426dad6e0e6c9b68c86843347a489941b98b7206e2088c921096a0442106c4632d2507860f084612c3907865c08aa282231dac86584231de1010e021838702220eb20efc45508c62aaa097c12f1f89075654e8935182d06d62388b7682ef115461d410d8c9e0432097d0d12166407c8e48f5a825352f48994111884e464a086c0c1056904268999248820f07840eb809280c71e0481c406187ca15140308063010305cc06e406187c2018203fc4c70a55018604084ff00c2151428284f300fe042401e80cf020e027c0bb4107819e181430440618a8a01fc03181c7018611f4030920b06021ee2030c07f0a8a030c23e8063138e01fc04085450212041c27f8357038e00fc03184f30e86018409781291f46201c3d883890cba09b434486a317850186030808d83ba0754049406380fe00f4031808d020e0424040811102e61ea4162810d025206d42ad923b03bd06d603f803d00c602340838173058a556c4e84111810201fc01e8063011a14140838109007e0f8427f84f307b604443cf91f72782169c2d989d7080606d20efc3150d3a0b520dad4c312790446088807f007a018c046810702120944357855b03be05de0af8579035d044603f803d00c602343a483570f3e1a74106408187c205dc03f8545010204440838109043206d20bbc07f022215140838109010208640bb81b782e60b120bbc111026a1dec03f8545020e020401e86af102a151403f8109020e0444086808103be00fc32e879b035d04462a28081036e0444197817684930d441a28b9a82ef01fc0838109007a007c0da809d004a04a403f81b5013a4f344858013020e042401f803d00e205cc621873d23ee0c542d8894302ee3f94124432f8a8a020403f803d020e007c35781b702e62c1a096c4531771044603f8545036e041c0848081007a04449e68364822300fc1a98111188504a6094812c836f06dc03f803d07060cbc067809f12790cbe3f381b6865300fc32e41b78652151404081b700fe0cbc485902f206600f495e846e865f0ca42a28081036e0cbc40ac07f295a4b840ef893c8f031a2481d432f80fe042401e920b007e182432e8793065e3c02194c54501020d9403f803d021206dc01f94ad0c124b840ef8329104624f2088c251064a04420dbc07f007a041c3c080c3038e042401f838906fa19740db87b9938e537417b87b10c424b4a0dbc251036e1abc2d8829d0f3d1e061b2801f0d5d15162a2807e894745145f243fd87fa220425284a28e77558c2dc8a6c836b1e7cac7417982f24e4c04981b50ae91c5e31d8400817f205405f463b8c76273a2d5cb7914d611945bb4571ad1e146c7d1448b8a36122a1d6ceed082a42b21cfc28904f63f521bac5711f690a863f487150f0107fe21184091df9074e0ff82a103a63b5a150c42308123b3a0ffced1209e105c82e41d38816415203fc3e100fd021e2058f9e80ff1ee4150807f010e07fc1ed8173003e0e7c1ba83ad03a50e7e37b832b02e64f04b84867b05121c5a150c7e7010f021c1cf83db05421cea043c3db0542021c1ba85aa873f1624150d2b5010f07fc04382a107b60e7a39dc173259e0dd69e0898e85431624043c375010e0f6c03f81ff0cba05cc5fc80dd24ae196c2d391f702be1cec04c9702810f07fc03f814b230e197415084fd0152021a1bac6cd03fe2f94150c65d02962714a5f4087810e19f40af871a810f0dd4150841d08321e6c769407f909e021c1a988590dee4f340b986cd10ae2fd403f970890b31f9c043484f810e1f9c2c44815902a4d5476b473da4760372043c73d07b607fc043839f8dee213c5f24087873e1cf43a580868e7b16241cf885903fe1cf44114815881e205242cc6cd073e0d5c2c4814b297e215e63a93c0909f4f0489b884582e64b3a1cfc1ff0f720f6c0b98be518860e7c96789810132263c411c7930cb91ee63dc81ff07b6) (ReplayFast.packedGroup 6 0x55a432f83d5092218dc31a938c80d313e412284e706ca0f9c1928631236614941674025863a0d941f3830106060bcc2cd95a900a200940eb8069015211041f3850b07a2264c4d5810681530f9c034801f09ce05d4a4083d501d2024c19291ce804b166c1f380250af252541c581c300d21102012d5a9060201442cd836507ce007c27c838b290252542f883ed1356070c054817900490fb614f8574825f004c1f6812f002642742068e2505161e121f6c01307da19c234ec5e50341005e005801710a5161e57c8b04873f1a7413dc27b0b0d0dd6475839f06e923ae82d8fa1050640ca46fcfa308b923761cb8e8491b70be4a2880308a87150c9eb8b8f0a822e1a464c4c107cd231e11592d101f51cbe39786f2918b231455b845718752316229846115551106b7484ed088122e6830849b20d510b61b2842d08cd11be23788b91cf60a0c71348b9851a0a047ea414182823a141418e2891432d9429a8b628cb31964a3d489b9cf23f4c444c28521f1221e29a854d18bd14ee2a3853b0aa6321242cc8591295180e00986028a87153c2a141ff883e07fa129c253138122061198a0a874f0e9c443419f8fbe067a12ac25512fd07e6b4281f888bb540422e89de90e7411479e85f9205121661a78be090a70f3c3c0485187ce445c8e7418b86a2062a427ce9b1e2e127c787445d88ca1172017c02f1f41212605d8a808c0b2ba40d98aee825304a430247e788c22a9237acfa30f3d134e11484d2859f0b3c3f386f49047208c423c45f08c22a1a411ca8508c62f521a1c7b50685208603080908f77153c65147b9833601823d6c22d2c711b1e7898eb1050a380a2d9cf6508163a7a2a1c5590a85112e22591310f6e1b1a223c5b3088d1e8e7058f3f050a3c7a367ca4915a5172e8308f3d093e41aa297c52f0d9e3f242e58fc48f0303a42274739834a0182045c08b00c112ce25994508e3b3eac7fc826b1ca11b1e105859c805f417c820802f20ad077e0ef8ab908ae30f22a1c543190909c613882671c4d1b0e4768fe7297638ba357c28b04fe38a233cc2db10a1163e497858e8ce339ac84e8e28825f04bc145827f1c4519be821904b092e411231ec599104118c608483e688fb44cc07641b5989611f40da40ed939a03b2312d6b12daa3b3420c8ed08c374d2c11a45ad8b5a0b122eccfa520ce0a1472540a3814652fa106ce27213a399a076c20d155a1154a3040e981d203b22e7c44f01d21bd22b9c6b3158114f63b186c68a6f1eccb41452f8d9e17642e790d08a2f22e4a1244b58aa6155429d8b88836b312c0da44a38c261a5a23ec53b0aaa2e1a233c7a306c910f630984668763117c0d94381817603fa1a1c7bb0f7e0b32167c6370c610ace9e091170c0908261aa806083b337cc1468eb2834f0d34570416f8c7a46620b6c0cd02ae07644b0414185020a347ef412796ee02e455b40c5801e006ca8780d08063131c2974015818a14240188389002900c600a80c502a2031400a8231241224ac89291f102da050401881eb1b4e52040d3816f22a20df4178892b007e0f9cae98441024e0824a528314828300540628151006205040628501007e0054118892b22a2069c1c188df061e128cb4786c4828314f4018c01503ce145c23e8031018a00541189209125644948a8803f0a02369ca3889d709463e8c3624031818a005411892091256449428b847d038e069c0c0803f0946369c81c902f1e6614042e6814113ae40d200ac47d070200c43ef8625034e031400f85170caa194c16782b30d5a13d4009935107ce1aac2208673002a590a159c0310f36145a0aec0152a5d00c60628507034e03143618625007e1a9c597852d26021ab4009864311be12d429b804b0172482412b895506860ec4159828f0ae600c43a7815d14ee29a421e8a6e82bb088c0ae85512d310576907815d15510ec6423886d1092234c1a192cd154e2aa41d88a688a6f14dc1a6833f16b115ce1c5876f0ae50d0e1a18ace8c0708b44874573861a48240184517834e1a9a23ec6c301890f8e28b8572847b08f48a841a787c6015c2f180c50d8600fc23e892b09460c3c17b81a687c70f8c02b85e3018a1b0c01f847d1256128c27e43e3a362015a167c71d260103ae2a59290818b03ac28280c484931ca42e582ea8413011c1f140c5807e092406282090cfa0b3c3dc42e9a05e3b2c2139036818b092407587eb059e1ba435586710ce6590c27680c507cd0926311860301d60ba48f185dd0d3e1fac30c82488c070ba434f8603273226fa301c0eb05d2177401f80cd25e6101632f863923090ba63118405041203ac3f5801f05d11016195820901d61fac00f840505d3242c30f894f05d21aa2202c0eb0fd61aa48a4866f233210121f9c589074705cc35442cf81d600fc1674387903e1aa2104d1e301d5080e00f820881d7080c07583398fca007c33c86aa82ff124c8f687ac81970334065801502fd0cd65a68a6708b62d12101c62301d5069e3c0861b04ea394472083a31c1503ae0758381007e069c33e87b901d6201c10142359c923e84142905a834f03ac1c087ed074208d430187ed034d080e35380eb870203ac34f85dd0d42186410183350493242c1249184866b0e0c1d08385040e0fca124c01f0c72214c596420381d6482c02b41a7807e56aa075c6190c3e0e1c4a78381007e))))) (q (q (q (ReplayFast.packedGroup 6 0x10d45a1822510de234c47a443585422d3c0c68b4d066a2d4c36e843516a20cd45a9818d0c8e2d3221ac2a1169e0cd45a9818d0b2a2d3218ec1fd27690a8621a8b51063a10d45a8818d0d3200fc5338b4d066a2d4c3e682290302059c2cb88cb10b601ec22c962116860cf41a28b3f06ee2d0401987e5087e25ec03080db054231e4048860105be1874263917b169510d60c68699007e299c5a6833516a610d45a4816709a301ec1a89620886b063434c84350e3e2cfc01f8a67031a57845a64435886a063434c8b43031a4e245a6443580661fb4058874f09ce0cd45a9818d169a08a48f08b46866b06345a6833514ce10d41c28b4308b30d2c3aa4435831a1a6219ac18d169a00fc5a787d704521a642cb88d710e20e141128b42863b13cc5a4422585b20d2c1cd418d866a299c03d822516860d2c26f822709da2d240b3818d103621ac1cd87d506390cd61128b4309da2d2401f8b4f0fb20d2c16c848310d624042828f2916a1089611293cd14cd0896b898b4f0a0a2d4427687a11691073627b8b4880670734019850916a100ce0e6843525fe141c19a8033169907360b98435168a19d45a781cd16a6197422a8896839b03dc5338ad5086a2d1433a8b4f08b205cc331945301b2089422a834f039a3f6c437880b113e51ac080445996a214245a88ad50a0a2d3422c84d116a111665a6817308b22d3c33986f91689116622c8a6708ca00ca22cc22902e6198c01f84d1169e2d4430985f11ed50fde3eb845925620fda21ac4350df5134626886708c87142456a431d8a0a2d42019c17300662b5448b8643168500ce2808b4702e6151c18e8033168513462c6872509a22d3a392c22902e6198c3928a6711e203dc5a9472584521194b6688d10cc205cc03d91e50df719fc5a244d1969a08a40b9803f0ce6299c19a8b4501b201ec081866111a2134237cc03f14ce1f4c03d95208d3317c45a6431da5fe1a645a78385063a2d4a34cd2ff0dba0e145a94643870a2d4c3218b4f007e0c72321c38516a616562a685f12b7e233447c87d30c961a6218ec7d30a9a299c11685f10b2a233447c869906ee2d0418e87570fa608b42f8859511a21984465885b12922b5433a933700f6040a18ec6430fa6299c11685f10b2a233c48087ed0ed225243068ad51fd22cfc1a983a104162b540668a67254a01848f4807b07be0c7234cc77f0d311b762a687cd0be2299c1168595119a23e4452869986ee2d02338c4ff168d191e3e6854d0be200fc97f823f169e2b5432582290b2a233c468885511de5b8c8c8833d167e059497c87a50f4e0c7c34c8273294d17c622f8461169e00fc53345c98c6e26c22cdd2ff00c2043a089d2ff00c2044a2b1d2ff007e257c1a59432852f18ac14b42a79d223a741538e8e8a8306bca3986248a4b1be439245118dae5744ad644e3807e009226fc01318e512567528df9050a3b52233c65108cd11c62a0969516e90eb632d86370759119e3278c34889b12c493b44418eb62ec221cc5d10b9241ba216d2ff007e2bc45ea944317b510165d39291178109c61388e3687e730f42298c60863b10e418e43eda4461e221eac51127f2416c13b8ff087a3105c86f42b39f46123418a421984320aca098c13122bd0f2e60b8c0708b23062053c0a707fd08e62f4865a8283050411c43438686138a1b9d4052076428c13f8fba8497175c3fe420d8d5e2372096c4df025a2f520ebc58d0a9e22820d1c44d034503e622680f9044a2a8a0bcc21d0f5105d68d38e0a81f311340d18b0c804f0f541e5893b062e0f940eb802507e60e241f6815b038e13e427f850109ce124c17983d103ba009c0bc87b1083e02a620c9048804f46c4306833d002605cc125837312c2009c05480f9083e1064737827d1f8d03e6009820c8153004c0ba867101522ac407c870515050fce1f681e903ad0fb6012811103ae0f2c01283d90ac620e43e586f687ab0e0c0ebc0cd004a04441ea87ed07960f643ef84f903ad0f5601280cd07e5099e7238f831c46099c71a43d187b220e2106d1b9041a09f47918fd91f82448c7d643cb804a1a9a18ece6f1cca105c6fe42efa2d25a3a122c79b0c49075e2f8881307d9070e1778646834708b44f441759ece41e485d85f921f904be4438c650a82316a046c7c10a510096012874b004a1424046412589421254832408d804a0d5c03083e70602445c03091ce80d34a94b8682c2804b01a4012879b070a0e245f280cd0c4901a632e8025860a009400f80690c321a7c0cf812506ca068c046802506fe270a092c385004902a6558951f08e101a659b80258e72009427a802500d2186434f835503460234054837d138502a6012835500d21a841ae838b024a01aa046c2650ab626dc4704069804a0d541808850804b009403485dd080901a634f86a100d618e436e83270ab50096181802500d24dfc1f3808d0a160f2c26d83fd06020df40549473163e04bc0d740a98cea5c0c021408d804a13342738069063a0d941f3948101520df40ba808d239d05e6439906a811b0c948d9808c82eb0d94aaa8175165e1bea0bac4e713d60f9a034c069004a0c74179817508ce1fac597842c82eb0c741c58069004a0d941f3832500de1104122850b09b6507406682cf008501a6012831d06020c0c266948100d2473a054cda729025b942f4800b001e) (ReplayFast.packedGroup 6 0xa9c15482b11e39072670b81c91c0d0ea674080410c8e38521c8c5cb093212948324195832a1b32111c55104464d148d192c086cf0b5c16c8a8b007e2f72118c23112b10cc6381916284ef09042db4273870600ca014c27700c20ecc13b83e1061e0cc41c882f7005209dc03081810c4240f48178f33129a4092137c4f5091900a613b8061034a09dc1f0827304ee2ccc95a8367075209bc803802908523af21d4c27304ee2ccc95a80292b890d9e851826f201900a613b8b330052018497f89dc84e709dc03081a504ee0184627836704e60a2480183e11ff6106c1ea43918f7209da1b3d2b504ed0cc639c827786ce09dc8e7839105120cc21c8c277239e38e4137833086cf09dc8e78287066109de8e7827706620a3413a8ff484ef473c7188e4d04ee0cc6180852c864712a453642f18ed6212401942978b1619ea126c8590b0e2c720e4c1c91d0d092e1d280590b79006e26d801a812b174435a802b0496131cb6587770eea21d404a8876822b00e4253824a803712a4245801b114502562fc894d043a0454abc81ab2a2a1ad408e824d00720e94178836d0c56236402a82970be615b202ac055012a1fca178c7070722059408e824d00720e9442f886110ba240410288e51fd253c42f986830c5219b2161c6b524e50a5e41789071fd10886110949a8497092c0f9427d891e12c493b800d001e1cea096c5d5116222a441d88f70a92096208bc12d007e111204bc33104fa103c223802d88260f4413e8409289e012488084bb07c245741eb802d1ed201760f280c927e100b61918e7b21ae0164016824707520a0484b8633106e20f43fa855b2042025c14b87f306ce045c08e82c320f6133c178805d06424022191c257064518ce46a801320b50c8e191855b813a45ba2a4c6512dad104e13e8409082643e21e8c27d0812104c87c83d104fa103c223c40921790f4613e84092d3e3f5213ed0df0662102420f90e917d20f4425d9201011639d47e7827d20a50f46204841f2b5243a2198c3d108460cc21e8c3d11e110fce01f896c844b089c11242178fc2085a0c8c549032103e607c81a38b1a068a0bcc22302f1063601f818c859f08bc2c6964b25fe1eb2156c251110109b68bf826c843308cc15642178ec65a220ccc1f724250646114801c82bb177431b83dd0322461c01f869f0332007c0128217059a0f941ec9209002a057440989ae8333177431b803f0d3e007c0308025042e005410c94bd0ab506462ee86370322461c01f869f003e085c01280610d3e18cc1ec88130ab506462ee863703220664167865b04330f742ee801f0b8a1a7c2648217088e507410c417787e6117c0bb466f909e19bc02084991e2119be24b84a51d31191e24b8e1283df07bc3238f2d09323f72323c497094a3c920c6c59b031a19721bcc39d06f116ce2f394a28587045c08f91ed21e50a861169329054101067b680411efa16cc20d8f5c808301047968f4304fa09fc16140418bd216cc7ae80410cba196c31b8f65081a1e6c7bb45b387be16ca25cd18d097116ce2d983e11c3116ce7a1828b1ef501062d98f5d07be010435345b380823df420d8f6c80833d0c0208e1905160a1c7bd839d1ea516b6495877c82e305c40d642c39c320f947bd404187ca3dec0208f2d04fe3d0a020cf4300820f947bd817300c20f6c06892ff0b5200a4161883913ba5c242d942c3a5fe0a245f2835d1ea500a6020817300c203442d485a725fe093c16185ad24762c5410482e712ba00a45f245b38b663db201ec03d2bc9190e108820b03d518d68af82550d2518ce1ef8014888f1d9c22384c9131214aa19bc213066e5c32251c4a3002917c631b896e8b6f038c08945458fd649d2222d6152c310eb6246905682134bfc41040df82120e241dd80cf01be00fc43294790b6d04262f8808b02120e14180893b0f260c9c8e741098be2022c40384e70be2022c1f38251007e219427f87910f0e49241d685e9021232ac22289a50a8a0cb418a45f1807e0c422e7c5d70dbd0eb601f83ac8b2b4bfc193898106ca4f2c8ba431189fe0c422c2c6371261086e10d90990ef63b7a299c53306960d445ff453396060d3457f45038f2a12f44b78da7290218cca3885e509be0b5227bc5cf29b10786558834d03c1137e31a875e82bb5bf40ae855a81934bfc0cc81910191131e2538892841308248fb44a3aade1a9a194d5a90f360ca222cc7e30fbe2f9221ac0130d910e7601f83df004903a607492dc867f1614118850a866b5744adf42a18202243407c40fb845603ea138c72109120e72092c66f024a22e2134c67f226652f4162413189ce04c2013c03f004d09767cc8a071fd50736138825c831b0dfc58f403380662d340c6850715a900ce2c68699039a2d3c0c68ad5006625245a14033831a2b5497f8a67045a00cc5a9826911ae21c43ac818d15aa4bfc1c984de806707345a7818d15aa0a840198c71168500ce150818d15aa4bfc533933f0eaa232c1a688bd00662d42150c18d15aa4bfc5338b3f070a2d0c19f8754839b0a840e68b51031a2b5497f8a67045a4ae446b887110320e145a142a196a607345a8818d15aa4bfc533822d2572234447786811f62192c25141cd831a190a019c18d15aa00cc4d685030eca1d8c5a38b41169614cc48d81cc831b0a845a7818d169a0cd45a987cd0452)) (q (ReplayFast.packedGroup 6 0x220ca28888d008a170c20785c1084a027c30a851b006a51ba022c01b0e8251c43c5878307ba057412985c107ea17ea002c4c10209000602e86870002127400280e900890016002801b05fe181a000c00110ea1fd406f40018afe1604074847508e600042cf83b681d322ac3fb80df8786037c1f28656813b17b404e801b0852170c07484110be21702074c09d076a0892064c55f037608dc0f5409d8d0e017600d943b0cee130490085f705020c142ff40458d72048423d403589ba1e3438b401b813a16ec2f68183003600d42df805d0d0e129c002803b808a079401d405d8b7602742f68183003600d42df84931be25634136403b81924fb201ac4930936127c34380050092017200dc183013a17b42dd801b0d0e012401a85bf1b7a22b4446855b03d217ec1fa95670b8100d60c1809d0bda006c34380490b0615fc2c0857d04fa12c422685af006a30ec62d8c53090e03a201ac01b0d0e060c04e85ed0962160c2c0803509da30e201ac4b122ba13b407191ed027e147409582412a99006e0c185bb006a170c04e85ed036617dc01d85bf003607a420785c128b216e4a4683228037103c2e0851b235a006c28a403b807604b46de41b3813a17b40c180350366170a148c40f257e17020d9c047081e0abc2e04183806a170c30a8183084a1a1a0c1c615030616ec04e85ed009206cc900927704db17dc2f0865707c2326a0d9c3df07c2195c2bf85810cee12ac1eb85bf0ae616d20c1c5bb0926128434392010bee060c1f0867683070f7c063c2850cad027601a85c308521a1c215861507be0f84b4f86570cee0a142fb40358b76027406386870bda00d436d85bf0822170431b82590cae060c00281b30942185428d8deb00360fec406924110c9096692b806b0c321f7c23b869f0991060e01a86db0b7e10442e084c7094e21d43fa81b30cae0f941ec8182836700d40d985b50036109c30a40c78b7615fc1ef83e107ae195c33b85b50786221445784c3000a0a141fc85f7018e16fa112c5ed0c2a109c34341b383e645ac1e141838b6a037e0bb8676813b037ca39809d2545037e0c1865d0366037c2e082250d0d037e06f937a844b06cc97f85bb044a128424d84a70c2a16fc9f68004844b02742fd83f510fe21d444788af0b7606cc97f8dbd0b7e103430a93ed098e00120d9c9a3030702742fd868d002606cc0c185c107ea2244420884a83671a3404e80130b0615f49518bb6830700fca2f955d01990276346818d013a25ac0098025030614148f185070cfa17fa0c1c0130b0616042be8bb72da22f220bbc5830b0254220afc45f1ed504fe24491ed0abe5232094d2ff00c25622086ce611cb6108c6fd40e3a8d21222067c31b0f924502061c037027e096203cc01706d101d600992c6809b1fbcb004017844a0b8c97f807504ee0f4400b80cf05a64bfc590834b007e0f2c2418869108621ac45b8c650c9a038c04596d1278244cc33f8c53077e0f341e783e9284a01e45bb804d0156030c15682b5051e0b2203cd2ff16420d2c241886911f221bc44c8c650c9a0f4401f81c70cba1bcc2bc8e8726764fac06080790ea2487c21940cf80ea0b8c22f803f07965ab200bc0170306007c46180f70b15005e00b818305c6089403a8277007e0f2c97f8129019e2c845bb8c5301c60d2c241886b10d2215442180f702be2fb4a0a825f05920a3c08640cf819e117c03a412989e6060a067c22500ea193c01f82e3079601d497f822504ee0f440c181772d6e21b4477886f1132005c7ed86970252198c306859b08760fa404580ab2e4a10c406781b5008e1d8c4cf846e802f4bfc171822500ea09dc045803f079608cc00b864f02ee4c1c094417786961db4590412987a21f64b5b8fdb10de19a446985971875005e0c187dd04ee022c08780c3046600fc00f817701ca19fc9e080172da20f344ec82ad223a04a20c1d2ff05c601d413b83d1007e0f2c1c9879f04da060c28582910d35060e1d88c6280eb09dc01f82e325fe2c8c1a583cb18c206cc01f8c6105c64bfc591834b044a0f2c00f807518d215349484075807e4bfc591834b079601d45f7818305235b440bb4183807e31848bf886b116e315498c83bf278205da03ad2ff00ea1c543524075a5fe00fc591834b079631848bf886710b621ac45b881b02ee4bfc01f8b230696089c5128a230cfe5b449e08c55077e0f340b3866b284a4bd426c84d518ce01d403c87090e16047c0c189ad0b8e1d943b18c0118ba0a4498143d1845e089c590422585c609dc01f8bc30fb24bfc576822510de234c5e0803f1786117c99f43cb80260b645e14219843255da169c2d318750b8e17183d10a0a0b8c1e888a707960f5460392ff038200fc60c8c17045219a43b843d580264bfc0e08c17045200fc60c83d508be1dc432792b90f56234447786970c1a057c5f181652da2305420193c087ab305c01f8c19183a193400992a3031a117c82e43cb85c60f444538ba685c74f3439192ff01160f5460a879f05c61d1c60b42e3a5fe070401f8c190fa2184c17183bf0b1a4f0401f8c190c26301c33487d113e227bc97f81c10796305c1148ebf25720cd42e888cf12021ccc38087030c96191486c43d5a5fe00fc60c96d1180e070413b8c1704520fdc0098ba687a34f3460d43b3987e318a1c8c5cb07223cec24b80408553) (q (ReplayFast.packedGroup 6 0xe5f280130016000c1d187eb088a2f9400189730d4d000e5f2801f000600dc22c8b3711760f7201bd4810007002c5f2801f02e6004c01b819f00060f7c2d9854522661112001c025000500de5f28037004a01443508056806f2f940b980690c7200dc1ef85e7167501465f2800b0a8a004c42b844480072f9402b87eb0d42116400580130006369c08b80512265015e01b8be502e6004c355806b071203341ef89730c325c0c23b80570dd101ae5f281730d56446401b800b003e004c03594811b4e18e431b877d254601a41ef820b0426111431a859d0a0e13e4281867d086a1ba49b2816d02fd015e33e87ff0d5900de5f2801f02e6052430e8617014e5bd2005cbe502e6002c0d8800b01ce2f9401b839d22e500de02b8be50fd6039c35084590f8e002c1b283170e720c0419e860d00260734190803720ea048201bc0f917622ecc4d08a7d175a2ba428884d100f60cd40fe8e271cfa394c9ac86b50ef203f401b82c3015a058a02bc00b067a039c3068be5002603141d184590fd604c45d88bb314fa2eb4116951b0a22015c5d4413180260b5c1b38121151208bca8d85111506015e27584348017039c1f2827b17ca002c4a796f501ce004c74491b1094648e419581710cf9002e0738be5003e05cc00985dd0d420314030827b00ae46c48da8e890c0248e400584df13fa10fc31b867d0dd1039e5f2817300260524073867d00c204c484b828b1cb504c603083012695039e5f280c50d4d036e0c68844818b2f940b98013003e03141c48b37019a08941ce83df12e61864b81829b0d5a1ba2062c0c51b4e520406d934b0602012c2f485ac81b7369ca408be502e61774129877d058201a2062c3e5256a5204b0f820906e9028e05180c50052036c88b83770d81036e062836300c20eac1ad8c7905fa5592062c1730e96028c3f483a10416599a016c02d2819028e1af80a2817f004cada40a381460d8c03087e92b66478cab2827b0c4603b2051c0a30fd20e0ca03835f01b6081c105823f04860e140b98377061e13fc27982c71d1205cc91c874d12fa0b143878735018a47a41f1891880af0054744805681471fa40b984851ffd014623b805c80370cf4028801b0671014619e84af0cfa014474480a3017e18e4b72800d035102fe19e84af0cfa014474480a3002600fc1be91e913ba02fa051c67504da006c00f82c52546084c07388bf0146509c0d640a3867a12bc009803f0de2006c90594bf061e0bdc05e8f371db259bc766957d1d91014619e8821003719d4030833d0c4609b41ef80150c02006c3da871922321aa43be833d095e188c03083df002a09b400d87b502620cb4354871f0cfa004c01f81c7042203bc02880a303c2142c0d784bd0f610146311826d0e321c7c3da833d095e04c403083df002a18049e2968503f209c424886f48037188c1368061067a0f7c00a8261095e19f400981310c0200fc00d82c52546034c0738337063201440a387eb0aca53b430085dd04a9051e1c482a3028e1f6c3e6856a828f0a8c37880ab03c20a8200dc623067a0f7c257867d0026006c0a3837d23d224f200dc061067a04c41ef80150c02007c3d9863f00360df414e800d236a0c54183818e80a30bdc02841318c46076c19e806107be0054136815b07b2055c0a6882903ce1fac285817d026206ec04941e7867a12bc30f815700c20f7c00a8601029a20a40ad879f04da0e2433e801322e61a7c31a869d13b2079c092426d8706242a132c4bd004d05769b9815c844b23042c54205831a4b3a0fac0bb15ad07b682d81eb851a39220e5cbd52d5a2eba0d9c497093201020cac2db08ca1f4c03d8351063a4f3a082c105001e522204ac5d5023a030a000c0010129060e000943482f700044184177800220aa0aec001105904fe0008204825b000440040a9825a41740549068825b04b4820841f208904b620d86b6825717a43be412185ae2a12053c4df0b15017602e8637007e04841ff80a701460652090c05d07b64f0202ec5b30c6e197c03594811b4e19d41f3803f004a005403785e90c6e017459783d302925ba41329703272a5b44951829906e252f41b785d32626142c090852b287a07b2090d5a9097e0142074c637003e19543cd80e902e619cc40f83fb2c86029c8cc9655001a49dc31240e98caa007c31b89a50e221e1c3cd86ab07be057202ec5e502f501161c28a8a807b0cf4009803d043a04f402e80451509017602e8353007e00f409e821d067a011404ec01317aa0b645d6403d80ba004c01e854b013a0d4c06fd2ff002600fc063d5c715e1027619e8a5506b2031a02ec33d0026017401e854b013a29541ae80c785da29f204ec013007e4bfc57882d9279a2ba202ec013067a0604030805d150a00fc5ea82d9279a2eb202ec13d043a004c80d854b03ea05942c88a79119a00fc8d08b9903960b6405591751721011680d854b03ea4cb201eca8525fe2bba01ac4ad2911006e2ef84790b89000600d83d9000216d200dc0350036031c2fb40358cee00041ed85b480370c3c00d400180ba000404e801b0d0e16fc01a85a90bca170c20785c1084a516430a403580ba1a1c01a809d003600f430a80df0b86011414840df803e140a01ec08b013a103401e85c0808b07a404e4035803600042df84ad0d7e017434383bf013a19dc1f381770e82) (ReplayFast.packedGroup 6 0x36405d817a818f11a426784d70782123427c88b30a02232c2cb8b18818b01642d086b107920f1c26b80d9116e05da05fc03906020f7c0f69032814f02fc43c80391c923e840628285014d03162bd9040817f21e401c8e4900560c3c82f80bd060240cc14680a6817b07cc82040ab89c64842017ccab035d009e05e8f39015600bc01c80270c3502f618180ab015b3e8401c8442815723a401780ab004f0f7c01340ab8072023c82d402f807202ac1858f390602186c1ef802e815700e4187839e814f0f7c82d40398e720f8481987b91e7241041f2905b0072409c053905f0e5255f2053c3e5061e0dd201cc3e506ea00e417e905e807341043dc8f3907ca416c2e6803920661ca4030818108a2140427a83ac811f0c040f59032805f0c14013d04120ae127408f83e51c92183401c905f0bae1acc05583011f42091c01385a90bba0f6482695f91ce2092c15b826b0bb6023c14e836f204d009e82f905707ca392482085d7014e02ac1808fa1067a1acc24e811f0c1a00bc7388be704d601ec0e685db2436409c067803f004e0c8454740aba082415c24e811f1c92255c81940a78e461d2c1759032814702ec05e8032813b0b3c0b08b648133141c630409788c23182046c50518cd0216aaa91f081031f543e78c88808b0aa41538f2b054a3cc201bc081097612ac1eb83df07760ee401b9241191e19cc108804509ee1a9a022d36f003e06fc89f84b92902597a01bc3d7095612ec04083df008a02041ef86a7005a12ec001808107be13e404294d9003e2cdc95280370a863b4c2059050810b0ee43538b37298d02061eb805b09f24f04076405b805a0f8408740518a5214dc29340498f661672022c6a707a6149c295821124822622016c3e1009200b42f780d0805b00b41ef8090805b01143a3805b09761484024804500b6591c028802d0ec612ec97f80f7133e0d94285871f00cd016e016804500b60e249bb9567256d016e02d802d008a0c041ef83d7076a4ddc04084ab0e5e1764357839702a5020629585290f7a027c04c87c080b704a4022402d808a0f5c1ef80490602016c04085b7046614548d6802d0a8603dc583402d805a179c1f94081897653e4a73405b80920114120964726ee044c27c84ed1be2038c2d786e3113900b62ec86af0059014611f83890c11013604b910a808b012402280cd03ba2582022c3df008a37c42d39583005101160cb83df09ce01240658325005101060d99109094a3dc201ec8050119006600c8b1b08ae298a01bc211029d002e7a480371e8a0f7c01b800b1e8900de01b841b1ea100de20e8e9508320ca47a6400b80160f84706400b806e3d447a4841f08463d3474a84bb001500de7a78f49050a3c84b4f8f4d0842101c74a805b1e8d002e6f885e1240207a47a484091e8e048c799808b2ac9000e00180a3007a1a040058c41006e000c00982db150a0b6c00989370fa20e141bb8383151629ec01981ab0eba08042b4847f11961b4436a86850d1e060c1988862806f000c9e68037007a0b6c009850714a900de27c8041007a0b6c0018681002600dc62080bf0dae011201bc181006d010601e868100060e4c02084f905c602fa020c00323c60134182804100060c0c8f1404d8006004c09e8272807b000c1bb8013007a00cc1c18002807b00f40e380cd007a000c0518013009a2524028808115e62954573808515dd020602680030fda05cc04089730d550206009803d009a014400187ed02e6020453d8a85070a2a2ca15856881030144040835100f6027400187ed02e61aac1ce86a8813b000c4a48061017637ea040c003129205e43f680a300262a245d18bd7177601ec06c845b01020e8410592a5051e218cb24408183560e3c19e806902ca0d4c5cd4051ae26000a026c03d00262e840288af1010201340014081800608ec0098a8717aa02041d084590d462f72040c35d00050146009803d150e087c5d081ab0006028c620818106a201ec030939501e62ee406c801317420e3c0288069825a549a02bc4e7178500f697f8061021e004c01f803d17aa02ac00191e30fde004c01f92ff15e208745d081ab071e08fc08992b301a614c40ae805182ca0d4c5cc403d802600fc5d08003047e16342cd80ab007a044c0728116807b004c01f82231011002e9e680038026000c01f92ff00c2029c0058051013a00f45d7834b00d22e84ac48033247e015a034c01300d256240194069807e004ca92837f17b9015e27f8016807b0b640058013007a14145d6403d8026002c00192ff00c2036c42281730b36591c01e82870e361b9434587150e8a0aaa01ec0030b36002c97f806108be02b48d8874b073d002e001803f00a2027401e845f0026000c01f80a70102097c5d78bdb001611ac5cc400b800600fc0098051013a4bfc33e80612b1200cc5d7952517ba2f6c2cd80ab26ee0204422801f04c6002cadc93f70b521904298894717a500f60018051002610b40348173000600fc0538057276e014404e822900264bfc33e8081108a0aec03080f1003e0b64309951b17520864019859b015a46c4273839f007a005a056c00325fe018406d934b06023f92053c0df000501ae00980c680af000c01f8051013a020412f801300ae01a499a95c080d3004cad8405780262e6429c8bda80a309dc001403780c21d1a005d6dd0b35)))) (q (q (ReplayFast.packedGroup 6 0x16cc00185e70602045ca63849501e6021a07ec059004a161423e40f3804a000c15285e7000e02ac2059012814305e426980a081db07bc158866e81d7069c56b40cf8aa2033a074c2270a2e526a065cc1716420d3c63140bfa5b221b44778869108621bc405864f08c60ae41c082850d2d02ce1c48b5e811f25cc010c3df004215040544021804200fc1f2810f000e0f7c02c8933233256540b7829680430f7c010916904b6007c05f86370652052a010c00707be24cc2c4919903f646b42dc802101da13e42ae808f0ae2077a010c00707be24cc55785892b2a162c8cc85b90b5246b404f81fb129e1aa431e87ed03c25b1413288c5004215c2012c0590049017e280826e80b300fc32e80f70409015eb4a80ca80ab076414182811c09007600e850500ad007607e80550aaa2f5407580e915e204f410e838506ee2f745d0801d234648d202bc0fd00aa15540748af1027a087402b8bcb00062f6c02f8baf00b22f5408f859280b32f6c0748af10006015402b8bcb00be2ebc38280fd027a08740b380590312207448293db1011016607493d515e101560748af100aa55ec1a88bda80ab2f0c27c80e915e203f410e80571796059c4dc89b517aa153c075810517ba1d743e68215119e232c466813b026e206c42d88f925ea0164079838f0eae0804a0c9343035645548bb943700aa23da02cc21d0eba233c40d92f5119a225446588bd120222dc10a813702761f342a787050a321b4436a9411284a240c02c85f5022623fc45888ab115e00243fb88790b4a02cc1e383b707e2114c2174113a5d61cc41f783a6820b2f5407e854f070a03aa07ec03301fa04145ed803307122f7408985530a9a13ec5e14113820a2f6c001920f0c5d04160198057179603a45788003020a2f541398baf00be41f2082d48301d22bc4001851311ae21c4b6480fd87062eba075cbaf0006483a074c10501d24bfc42340e98a0e000c0e5827325fe2a1c001850717aa03ac0748bdc81d70e1400181ca80af56042768057104613b45ea84f317b6000c48b8baf070603aa02bc057279a2eba02bc4ed09e62f6c5ea834f2b72151c02b40eb806603ac5ee80fd175e044c5cc8341024259645e14121aa4a13945ea411382262f6c07580fd0f1e0e2a089c0eb17ba00cc00180fd175e4d3443788d308da48c40898bd481fb03f48f180fd01d62f74019835306be2e645ed8e11022503f60758bdd00662f543e68121178613a45ed846d119e206c42a890101fa0d4c09140fd81d62f745ea803302422f0c2748bdb08da232c42d88cf1202215440d87cd01fa048e5cc93f50e0e222c62340fd81fa457a090c03301d62f742a8821d032204f408fc8cd234248d407940eb8066047c09084ef17aa03ac2748bc281d7000c075923f067a0d045d0960b1731047e0918bd502262f6c019821d00060e145d7807d0ac20e6429f886b17a6206c5ed8033027a048c5ea87e1023e1d8c05880f703162a1a091cbdb0066000c02b86ed11ae21c4b648121870a2eba08fc03300061bfc38f871317322f6c0b28349070a2ebc110886b103621544808b35063e2f0c2728bd5188e09e41d7411389ca2f0a082c50717a903f616f82e528322e82079c377174103c61468279063d03be066804281d31f340cc93bc81cf00b41f340e588c6001a071c5590525037e70e828b04fe38b2040c7d90101036e25b810481a7302446d409b81c6034c04d8003256a0f9404583e107b61ce403080070336142428380890a0213d433a82b303020c54297848d01be039c06d801f069a03941d940e7803e0754072c2e70f01038e1f083db0006026c03080070336141c280808b05de4f0422e40df8a5e3e8c36280db9e6640bc715903481a74ad4001809b0e7201844a48363148a1e44471947d00c2066c1ed83e10a0213d400380d323ee271a069c06125fe478c4a4895d091a4f0446f409b80c21794284850101350346b378eca819f180c9a281f702b22332065c4b508e22dea063c66103e101162b180ec8047008c0f18185008900c62d8863b0061026e3cb809a818b318416e8c16817f18640c740bd81de09a2056c45f21f502ae31b865f0cb61e4407440a78836396a047c741158901f63ea87d1175d00ee53e8463175d00e635388228057034c09f40278006001e01c800700560f7c820807d004e4164250905f06260c2c1cf402780fa009c01d802b011e009c1ef814b0c6e0962047c07d061a01f401583df007239240138fa10b124fb40ce815480fb00ac1ef9041000e124c0138f392d4e129ca33905e8057416c01c802a800f01f40038f39061a02b203ec00706063ce2003c0391c92001c0c29033060200e47248007030a40cc03e874b004e0f7c82081cd011e417c05580391c92417400082f3204d023e3008251095a1afc562850f0bbe008423b838680fb00e47248007030a40cc82d8301050a3e82015c08f0469001e01c8e490056029c4088007028a047481382f3073d001e053881100723924015800705fa051408e9026800f00e4724802b20be02fc05e887d100621d43fa808f20b6178c43d824f07b2413402c807d0602009c82f9041129a409c36580391c920f6482680590bae0e94053881111ce00ac2348d512066255c13a8143000e046c08c8ff1043e18042e28627018a173c90f88330f921c9c4b980c7078a) (q (ReplayFast.packedGroup 6 0x196202cc05901320b442118f75030a3a1a056c0ad15ba00fc013846114a502d607180b524020f5c46440e38982120205ac4cb016a038c44d84230d8d02b65718adf15ba192c05640e383923f84142910a8133026484a40b98696497a02cce9b1dc2061470140478172381a000c08b021e00040718059008e0e2474492bd0c6200a2071c08b2362043a02cc0590116043c000830f01c646bc180880f25fe178c2f780032d8a276c48540e7806e4802071c0010116043cb238389008e0c0417b80f722be0ccc8d892bd0876492405fc08b01cd0006045810f000601649e6830100020c3c18682f7236200a404596471d1202fc0718557222e0f9a071c02725fe00fc35d867d0d12193479f906f208e31b437040018602016c17b805900060c3c186800b20761f140458003207a40947218001205d037e16a84bd0a3d03665eb834d1759033e2838060818f093422b8a94810b0b2c075405d80da014600a86a68043197400ac027002a009404d802100a200dc900809080430174001802080bb00543398c8f12e61aac3ef805c80df0544042401b82a231ba00ac027004a031ca4080cf07b60f5c00a806f192e0f6406c80df0af2369c4b1839524921384ae988fb007e231408b80131f46006c0b684fc81bf031c6d38025019e0364a4083db07ae00540378963072a325c47d803f004e231408b8013024903661ed83d72c520052067c0c700ba44ca063c01f004a19543ef865307ae031c33983db002a01bc30589fc818f0f5c01280c707b60052063c6530fbe195400f860b249219d4166405181360f9a01ac051057e13bc01a40c59d5e3f5c2158fd2817f46ec05f8301207502fe05f906d051a393a05fc289050e3a2a05cceb5050a3c6205ac4c50af102ae06f940c80fb1f6403e8bb08143029481140998132108c21090a081333b9420f8ee0812f009465b40559f9a3f8420b8eb0809f00b41f080970132013c1ef802500aa11bc050840b1cb238941418e74813302641f0802d004a00dc90083df0282108402a4099812e0f840168e791c0210540508e72812f3a24012802d07c20f7c02a846f005a025c04c83df081602841468fce8143179c0554099804a3aa47da842108163edc7d9879b0b65025e1ef802504ae1c3202ac0550e790236115822f1509021e1a1850a8093084410580490a5501b6001808e80d301a460b8017156e03145bb80bf178101a60348505178214141c18069024e005c1c28c650c9a033439785790cba3c52034c4f300d2005c23287d70a0a0e4c1b181c1070602843f4800300da00cc5df80871352269c0b396cd273e548446788cb11a20d145da881b10b619845c9867f030e040c1bb843f027604dc0fb80d501ae2e7c3a787fb0ff20dac1b6884d107e0b842d1829480db000c034801708ca1f5c282839306c607041c180a10fd201b44c5898d16e601ec0b396cd273e548446788cb11a20d145b6881b10b619845ab867f030e040c07f8377087e07dc06a80d7016a2d6c3a79493023a0daa036c06907260d8c0e0801708ca32bc945406995020e0c5358505156e0e1455e80170026462200bc06d16f2005c55c80fd18ce03a463487c901321c1c1a3809718aa05ac0348c1900f202349a6886b10de041442a8901104e4e5c5e180b9019e5af40e8807701e247143964069812e315407e8c6701d231a400b8ab900da2de451180d9164601a406340d98a0e03ea04bc0e918d2025c06c84f1164503662768017011a038c60c409981d231a407e8c6700da2de400b8ab914462fbc04c8b23011a30641a98377180206ac3ab806918aa457c16f836b10c2234c23691e318c101a60d5838f06a201ec3e4821f0e0a059c97a8f2716522e7403488170c1e184436880d701b2216c0c183a70c5a4d0a04cc0e918d2005c55c806d16f2044c5e180b90ab201b45bc8377180206ac07e8c67002e2ae410f81cf234223342c9809882272fbc1aa80fd18ce03a463487c900da2de400b8ab9183201e49a6886f104e0414089936303a207dc09a92f7012e01c411e411380da2de400b80bb15710416036855916f103a607e8105070a306403c8c6700da2de41a680e90a0e06f46304105802e2c8c0468385183103f628280fb812e31a40368b79002e2ae400e8c6101c6306400987db2d5e21bc413837f21de3002071c097070a31a2067c017157230640e2886f101601b45bc821f0ec207dc071409780da2de400e80171572318404b80ce80eb153c2c7406d80ea01b45914075870603ec60c406d80da0e0c60c406d8a0e3184036807518d101b600b8ab92d5601b207dc0170119025e00b8097157101d604c80fd01d2153c07d8c0106f6306403a8bc281f7153c00b8ab901765afc074c0171572118404c40c786ee3002046c0c7011a2de455c807b06960b5c1158389264231a2063cab900f60d2c0fe816718aa031c2768c60811b2ae405d808c818f11841f5408d86962ae416b822b018e2ae416b807b01f6036461e93c1077e04141a584ed18aa03a4046410580f60d2c16b8c610fb6231c0fe92ae81c702ec07140fd87122de2043d53915d9009607e8087004a1fac1ef927481fb016404384f9004a0f5c04d83df00060c042c291690896009c18183050f8617643d184a503bd021e043802681e708342ec408786f2026c07e8025166e25e42d99133004a) (ReplayFast.packedGroup 6 0x17403540d380ba1a52068c05d26d9016e02e805a819b017461640cb80ba30a2062c05d1679030602e8c348157017463e4037806e013c02f403781560f7c016803707c2125205fc68900bd00de9008037000d029602e959280d301740348b12805f000c1ef80bf014a00ba05fc0350b1102ae211800680bf02ac72787b900bd02ae055830d00bd02ae05f80710155017e02f80c1003300642c4405f81820c0402f83df0155030602f8e4f20760a3483680bf87be02fa02fc06107c241247a081a507ca41b41b9810b00be5374838405f80c206044a6902d1c56017c83140bf8b12019405440158cfa000c00a80a780fe01ec302407981ae040a00ac0151cae013c016810c802b029c73080c7017e398c72e84a1014e3984007801509f24e4403c8e42817f0c3c03693fe807b01ec01e40a3a9d2135a04ec61301271ebc95c87ab07d9019e232870526e207f403340518126014408b404181da01047ba9105093e443203ec68100f9026e00a947a812f0094780408d802a08e2037c015017d00e600a886480531414007401b89da003a00bc01700da141c00786a6802f14040cb836106aa0c04036833d0a0e0e2400180190036005c2988107080a025c15d80288037141c036830106c214040018019032e13d400d81070052003c15d8ec10072009a00dc50702a2190c00d833f0721005e007801700521b0c8dd80f304be1de46358bf3087a3072034c64b161d019e2328caf1219012e03382cf011a027201ec465196100d61228020801f00843cb8035001e0054188400f800600d400a802509fe00f4744920b0096140427380c7099a0ba40078389070a0dfc35d867d05460214b458532801f5b9400785e9002a51f40dc9673289612449c0812a807b009404d8090806b00840668389000601643cd8035007a01a42a580c11da501a602c8003015a5ad201ec0350f360e2402c8015000600f40378006807b00542a38ed3014600f422f8006806b0e24001801500d200d40728b8a80d31e6c1c48059002a21940668003004a030476981b50ec601a428484f526ba17248c380d1018901a61c480590f36000c06680c11da600947658015070a155403480ca819b000c00a8093000d032688881f70b1d031e00a916880a325cc02840478dee51bc0884005808e108c02380e7018e00143cc83df009e032414284212215032602380050f3217ac01b9439009e1084743404781ce00b42f5803728720f7c027804701ce00b401b83df000a1e642f59439083e1b1a063c0050f3200b402780c71d62107c75a40c78846013c002879908423f82062cb8d18c5023611580348033000c02c802d03d20062000c001011902fe00089a280d3000403440b5800203ba01cc001007100ee000803a81630004367409d80020272056c00105e1007e00f8230814b00043a440a1800203e204cc0010345024e0008822811700043f340878002077a03fc001102901be00085aa80cf00040b04065800256a202dc001277d016600080cc80af0004540405580022a2a026c00114a901260008a7c808b0004544403f800229fa01ec00114e500d60008a708063000454f402380022a8a008c001158d003655480018002004400180250b3607a4006401180024bfc9e6801106020d942cd8025004e022c011877301ee0dfc0018031064e019c01a80ab083e03ca01ac03f0cf654fc4fc403180020c1418182f3011600a438e825d07be1ad4133811502e9008e13b80310aea016c0114031a79a0e2c13b803f00221fc400092ff06ca022c14f876f2c8e00c419d82bd016100c6008800101161efc2ca80dc8047000c0008019804a02a2008c0010e9600042cd83570052445c05f400180da0004084400d805a02a2002c4c1003200142bc8505292e15dc1eb85eb001a204c05280d2801b006418285eb098200142bc85050dfa15dc93191e3071500162f584c10022141400c8599000a0034a4b802d0996032420080990069004600c8005002200342608099005a01b42f583d70ade52dc01187370e7e13cc3a180db00621b9c1018383007a0cbc10d8045004d00f61ff88b501bd00d60d0817303a5008e00c85eb09821bf435e94970966001400683d7296a4f041ff401980320c1401e401989820264016806d0bd650e401a80190a0a14243a18023016a02b200cc055006a0014008800d09820264900802d00da17aca1c83d709960194a4b82f9060a0134200807f041e482400c804880ab00d42608099240200b403685eb287203144448e78809b015402681ff050a3a1a00cc30507ae0844103859d0f6e113c9a0802d0bd61304a1c92ed0a0e008c00c8026807b130404c9201005a17aca1c83d70996038403786432aaa0bec01e8237272214140499497222604cc225821b018e0284291403d898217ac265802d2aaa190ca1c806f000a0044006806d07ae012427980db007a480402b81408047130404c80050022003401685eb28720f5c265818100b200d432195550046012427980db00ae00f60dd8cbf0079015e29d812e809313042f58065292e021a011c4c10bd6132c01694390132016401a82fb2aaa190c0c08005001a480411b93910a0a0324049949708020294099821b0046148a01ac0050022003c00683d7098217ac39780570a0a00d4032949705f20ffc024807f089e081caa94099802a))) (q (ReplayFast.packedGroup 5 0x22dc8d08661005200c405b80bb015e0114395803916be260c4c286d309ea20d45b08169001100e60168038808b08b402e82db0c26011c049403180ba184c16d822d008e024c02e82db1a8601c400d8023008e00c401cc0130ea61ab2018c61305b61cac3eb80310c262c9c33382db2a6e08b44c18b5f0da613d41d3806716c100c62c781f72a65006e02e87d70046011c01080a1162200e44b2806b12ce0704b66861311a21ebc39586610cca199c36986d70db200a441a8b130a8e0e2456b801b0f7602ec06a8077019204e4004402380ca140402e80210062008c58687a109ce3082018c06500421404050805d008e01143098351032a546c2738030808b019402e86130a0200e402680450cf10136280854f0a9a2b5c1c48b12808b139c280806900ba1914324896700d6259401c802100ca034430980a1008e2c24b66815f008a1cac38288cf11a2199c1c48085116e19842a7801b0f7602ec01481fd01aa01dc05180c8808f0084023808b0199011e045802108c6008a010c005002300840018010808b119404c809d1621009e02880268087184c0694041803a2f7c0ca8bd8807700ec02e403f8c96000c02f403b8072118c013403980260132014c07300f1006e05d8074800b0e24002801b017a013ca6c80c7016900162838389000a159c2988385002600cc013801d0076118c02b804d0ac21414022400589da1f842ce820b000a06dc1c4806e800b0e243f0859d041610dc00d94bd09f200b4014802700b20014021402980b21e74a9e93ad0a7a44ac1de8027005219bc043402980b202b41fe83a9240203d4020803f08aa007200dc38900b21f842ae859d040e014c00d82170a4a1bac27680db008d006e01488250fc215742ce820700a600e427c8637011a006c8f7848d011d01960098bb080bb004c00e40378d2202fa016c027019e0144009c05d004200dc0328037005a004c054408f804a025c04d83148103382c1468f3e806f004c01b405d80ba0e24009806f80b200de01b858880bb0e24009804f00b20912008c05f01ae0292006c06d00c5001e282806f0712008402f800d000e034a006c06f07120e0c06080e50019001e02e84ed0712001c282806f0102089c1a7839b10d6206c97a801101ca02aa02ec06f0712008402f8507018a193c57a400780de00dc282806f0712008402f84ed000e02a427c8589127a106c2af81e5013e100479a85b9292e1224047904b2086411c124805c80df0e0c1c480b0806b01bc001804f00690176b628019806e009400c401d80ba007201dc05d007502c602e80b081030174040408b80ba022a043c05d010d035e02e846680d7) (q (ReplayFast.packedGroup 4 0xc186802d005e0064048400d80aa01ec57a40078026000c00e8389002e0034012805f000e192c57a804100a9001e001800d004a017c009801d0c96001a006c0170022004c0068035000e00fc00e400d80060184009801d001e003400a401780da00440018013003a01f4004850700020e6c00780170037018c34d8440802f000c009801d0a0e003c02f83890086000c283800f00be05440c081c700263cfc00b82f5061240ac04a8fa6802f000c0a88f3f0022004c00e807d0012141c000839b10de003c02f8181038e0e3421c8301002e3e9c04480830326030c00f811b023200aa008c013007219f2004c01b0116004c0248021002200241c4804b0036000c01880290a6a16444688661020604042848022805300c4286801100420e24025801b002607dc0eb80288063008400880090712012c00d8003001e00c42848033019600f458540338dde1d8cb6c85310b222344330810300460402018c009002200841c4804b0036003c00981f70dde2eac3b196d90a6200a62c888cd234250bc019402380f607d200dc0210035002601080090037004c5d6400980ba004c0048065032a0122004c0650012004c02440098046008400485470386153c0594009845a017416d86130036008c02384490cf22c9c46788cd11a2192432287ab0cce) (ReplayFast.packedGroup 3 0x5400191e30001000e0098026800301b40018001005a001c012830100be0064283800500260074325800c800f0004283802d0022004c00e800300161414003867d09f240e430985fc8003005c180800900260004007801d0006007c010801b2d6d00860098009000603641a6805b2d59007e2848017060200b401d800f00260074004800301720d2c031807e802f00b40078013003a000c00c8017006e007c048833d06c2184c220401f80260074007803700060a34053400b8102002a00bc0171f4d006670f801780da095c00a802d0121005600180188023)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36023 : (runProg 6 (evenMask 217) (s36023,get4 s36023 0) p36023).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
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
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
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
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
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
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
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
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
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
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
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
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h84 h86 h87 h88 h90 h94 h100 h102 h104 h108
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s36023 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3327,Z7340,(R u1 Z5 1)⟩,⟨(R u15 Z737 15),Z4544,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1922 u102 102),Z5690,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2624 113),(R Z6724 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u100 Z174 100),Z3644,(R Z7645 u104 104),(R u100 Z174 100)⟩,⟨(R u20 Z984 20),(R Z4792 u86 86),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2115,Z5863,Z2115,Z2115⟩,⟨Z2859,Z6870,Z2859,Z2859⟩⟩,⟨⟨Z377,Z3860,(R Z7831 u104 104),Z377⟩,⟨(R u94 (R u90 Z1325 90) 94),Z4995,(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R u108 (R u100 Z2283 100) 108),Z6148,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R u63 Z3019 63),Z7014,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z565,Z4144,Z565,Z565⟩,⟨(R u94 Z1536 94),Z5180,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6539,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3203 u30 30),Z7176,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3451,(R Z7471 u104 104),(R u65 Z31 65)⟩,⟨(R u15 Z761 15),Z4660,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z1939 38),Z5739,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u100 Z2687 100),Z6752,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u65 Z232 65),Z3689,Z7683,(R u65 Z232 65)⟩,⟨Z1079,Z4854,Z1079,Z1079⟩,⟨Z2153,Z5992,Z2153,Z2153⟩,⟨Z2896,Z6901,Z2896,Z2896⟩⟩,⟨⟨(R u1 Z426 1),Z3885,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1369,Z5038,Z1369,Z1369⟩,⟨Z2330,Z6200,Z2330,Z2330⟩,⟨Z3068,Z7041,Z3068,Z3068⟩⟩,⟨⟨(R u108 Z609 108),(R Z4271 u86 86),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R (R Z1657 u88 88) u95 95),(R Z5360 u86 86),(R (R Z1657 u88 88) u95 95),(R (R Z1657 u88 88) u95 95)⟩,⟨(R u49 Z2515 49),(R Z6576 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3234 63),(R (R Z7208 u88 88) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3525,(R (R Z7524 u88 88) u104 104),(R u65 Z64 65)⟩,⟨(R u79 Z793 79),Z4710,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1998,Z5823,Z1998,Z1998⟩,⟨(R u113 Z2745 113),(R Z6793 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u38 Z267 38),Z3737,(R Z7753 u104 104),(R u38 Z267 38)⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),Z4890,(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨(R u108 Z2176 108),Z6036,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u113 Z2947 113),(R Z6932 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z481,Z4017,Z481,Z481⟩,⟨Z1400,(R Z5076 u86 86),Z1400,Z1400⟩,⟨(R u38 Z2356 38),(R Z6323 u104 104),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u108 Z3111 108),(R Z7093 u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4310 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1782,(R Z5399 u86 86),Z1782,Z1782⟩,⟨(R u113 Z2538 113),(R Z6632 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3258 127),(R Z7250 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3595,(R Z7553 u88 88),(R u65 Z116 65)⟩,⟨(R u87 Z960 87),Z4747,(R u87 Z960 87),(R u87 Z960 87)⟩,⟨(R u38 Z2045 38),Z5847,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6827,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z331 79),Z3774,(R Z7801 u104 104),(R u79 Z331 79)⟩,⟨(R Z1259 u26 26),Z4919,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 Z2224 108),Z6092,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z2991 u26 26),Z6978,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z513 15),Z4072,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u90 Z1436 90),Z5142,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2380,Z6411,Z2380,Z2380⟩,⟨(R u127 Z3152 127),Z7146,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u94 Z713 94),Z4496,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5600,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u113 Z2570 113),Z6695,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3293 127),Z7288,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3395,(R Z7380 u104 104),(R u1 Z18 1)⟩,⟨(R u79 Z743 79),Z4624,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1927 38),Z5726,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2635 113),Z6731,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u100 Z182 100),Z3661,Z7650,(R u100 Z182 100)⟩,⟨(R u20 Z988 20),(R Z4797 u86 86),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z2130,Z5872,Z2130,Z2130⟩,⟨Z2871,Z6880,Z2871,Z2871⟩⟩,⟨⟨Z390,Z3866,Z7842,Z390⟩,⟨(R u90 Z1329 90),Z5006,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6163,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u63 Z3030 63),(R Z7019 u104 104),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4160,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z5186,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6547,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u94 Z3213 94),(R Z7188 u88 88),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3458,(R Z7497 u88 88),(R u1 Z36 1)⟩,⟨(R u15 Z765 15),Z4668,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1943 38),Z5744,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u49 Z2701 49),Z6760,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3697,Z7733,(R u65 Z239 65)⟩,⟨Z1086,Z4858,Z1086,Z1086⟩,⟨(R u108 Z2163 108),(R Z6004 u104 104),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R (R Z2909 u88 88) u104 104),Z6905,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z446 65),Z3902,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1377,Z5042,Z1377,Z1377⟩,⟨Z2343,(R Z6208 u104 104),Z2343,Z2343⟩,⟨Z3086,Z7050,Z3086,Z3086⟩⟩,⟨⟨Z618,(R Z4287 u86 86),Z618,Z618⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5367 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2526 113),Z6599,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3239 63),(R Z7213 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3533,(R Z7529 u88 88),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4718,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2019,Z5828,Z2019,Z2019⟩,⟨(R u38 Z2765 38),(R (R Z6799 u88 88) u104 104),(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨(R Z295 u102 102),Z3756,Z7763,(R Z295 u102 102)⟩,⟨(R (R u87 Z1181 87) u95 95),Z4894,(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨Z2181,Z6063,Z2181,Z2181⟩,⟨(R u113 Z2956 113),(R Z6946 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z485 u26 26),Z4028,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1404,(R Z5082 u86 86),Z1404,Z1404⟩,⟨Z2360,(R Z6364 u88 88),Z2360,Z2360⟩,⟨(R u108 Z3116 108),(R Z7111 u104 104),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z689,Z4440,Z689,Z689⟩,⟨(R Z1789 u36 36),(R Z5404 u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2542 49),(R Z6644 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3265 63),Z7256,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3615,(R Z7562 u88 88),(R u65 Z127 65)⟩,⟨(R u20 Z972 20),Z4757,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2083,Z5851,Z2083,Z2083⟩,⟨(R u63 Z2814 63),Z6842,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3826,Z7812,(R u79 Z341 79)⟩,⟨(R u90 Z1265 90),(R Z4941 u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u108 Z2271 108),Z6100,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2997,Z6992,Z2997,Z2997⟩⟩,⟨⟨(R u15 Z525 15),Z4080,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1465,Z5146,Z1465,Z1465⟩,⟨Z2387,Z6428,Z2387,Z2387⟩,⟨(R u127 Z3163 127),(R Z7155 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u94 Z717 94),Z4512,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1871,Z5628,Z1871,Z1871⟩,⟨(R u113 Z2574 113),Z6704,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3297 127),Z7292,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3417,(R Z7401 u88 88),(R u65 Z22 65)⟩,⟨(R u79 Z748 79),Z4636,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1931 38),Z5730,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u20 Z2662 20),(R Z6741 u104 104),(R u20 Z2662 20),(R u20 Z2662 20)⟩⟩,⟨⟨(R u1 Z200 1),Z3670,Z7661,(R u1 Z200 1)⟩,⟨Z1031,Z4834,Z1031,Z1031⟩,⟨Z2135,Z5956,Z2135,Z2135⟩,⟨Z2878,Z6886,Z2878,Z2878⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3875,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u94 (R u90 Z1333 90) 94),Z5010,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨Z2302,Z6176,Z2302,Z2302⟩,⟨(R u127 Z3049 127),Z7026,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u108 Z595 108),Z4168,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5341 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2476 u44 44),Z6559,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u94 Z3218 94),(R Z7195 u104 104),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3464,(R Z7504 u88 88),(R u1 Z40 1)⟩,⟨(R u79 Z785 79),Z4680,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u38 Z1948 38),Z5749,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u49 Z2719 49),(R Z6765 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z255,Z3706,Z7744,Z255⟩,⟨Z1095,Z4881,Z1095,Z1095⟩,⟨Z2167,Z6019,Z2167,Z2167⟩,⟨(R u49 Z2914 49),Z6913,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3976,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1387,Z5046,Z1387,Z1387⟩,⟨Z2348,Z6220,Z2348,Z2348⟩,⟨(R Z3095 u44 44),Z7080,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4298 u86 86),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5371 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2530 113),Z6615,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3247 63),Z7228,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z87,Z3561,(R Z7542 u88 88),Z87⟩,⟨(R u113 (R u65 Z853 65) 113),Z4732,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2029,Z5838,Z2029,Z2029⟩,⟨(R u38 Z2773 38),(R Z6805 u88 88),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3761,Z7767,(R (R Z299 u86 86) u102 102)⟩,⟨Z1196,Z4901,Z1196,Z1196⟩,⟨Z2203,Z6072,Z2203,Z2203⟩,⟨Z2966,(R (R Z6952 u88 88) u104 104),Z2966,Z2966⟩⟩,⟨⟨(R u90 Z497 90),Z4038,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u20 Z1414 20),(R Z5086 u86 86),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2364,(R (R Z6373 u88 88) u104 104),Z2364,Z2364⟩,⟨(R u63 Z3125 63),Z7116,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z696 u30 30),Z4458,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u100 Z1799 100),(R Z5408 u86 86),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2546 49),(R Z6652 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3269 63),Z7270,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z141,Z3619,(R Z7566 u88 88),Z141⟩,⟨(R u20 Z976 20),Z4764,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2096,Z5855,Z2096,Z2096⟩,⟨(R u127 Z2837 127),Z6847,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z353,Z3830,Z7817,Z353⟩,⟨Z1287,(R Z4949 u86 86),Z1287,Z1287⟩,⟨(R u108 Z2275 108),Z6124,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3005,Z6997,Z3005,Z3005⟩⟩,⟨⟨(R u79 Z544 79),Z4104,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u94 Z1481 94),Z5168,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R Z2396 u102 102),(R Z6467 u104 104),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3175,Z7161,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z728 15),Z4527,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z1881 38),Z5636,(R u38 Z1881 38),(R u38 Z1881 38)⟩,⟨Z2593,Z6713,Z2593,Z2593⟩,⟨Z3316,(R (R Z7313 u88 88) u104 104),Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3433,(R Z7409 u88 88),(R u65 Z27 65)⟩,⟨(R (R u79 Z757 79) u95 95),Z4648,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u38 Z1935 38),Z5735,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u100 Z2679 100),Z6747,(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R u65 Z221 65),Z3677,(R Z7671 u104 104),(R u65 Z221 65)⟩,⟨(R u87 Z1063 87),Z4846,(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z2143,Z5964,Z2143,Z2143⟩,⟨Z2883,Z6895,Z2883,Z2883⟩⟩,⟨⟨(R u1 Z408 1),Z3880,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1343,Z5032,Z1343,Z1343⟩,⟨Z2319,Z6188,Z2319,Z2319⟩,⟨(R u127 Z3057 127),Z7034,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u108 Z604 108),Z4180,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1630 u30 30),(R Z5349 u86 86),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u108 Z2492 108),Z6567,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u94 Z3222 94),(R Z7202 u88 88),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3493,(R Z7509 u88 88),(R u1 Z44 1)⟩,⟨(R u79 Z789 79),Z4696,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1983,Z5817,Z1983,Z1983⟩,⟨(R u113 Z2733 113),Z6776,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z261,Z3722,(R Z7748 u104 104),Z261⟩,⟨(R Z1102 u30 30),Z4886,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2172,Z6028,Z2172,Z2172⟩,⟨(R u49 Z2932 49),Z6920,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z466,(R Z3988 u86 86),Z466,Z466⟩,⟨(R Z1392 u95 95),Z5052,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2352,Z6231,Z2352,Z2352⟩,⟨(R u108 Z3105 108),(R (R Z7088 u88 88) u104 104),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4303 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u100 Z1752 100),(R Z5394 u86 86),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2534 113),Z6623,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3251 127),Z7235,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3579,(R (R Z7548 u88 88) u104 104),(R u1 Z92 1)⟩,⟨(R Z889 u26 26),Z4740,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2038,Z5842,Z2038,Z2038⟩,⟨(R Z2801 u86 86),Z6821,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u15 Z309 15),Z3765,Z7794,(R u15 Z309 15)⟩,⟨(R u20 Z1200 20),Z4914,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R Z2214 u44 44),Z6080,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2979,(R Z6958 u88 88),Z2979,Z2979⟩⟩,⟨⟨Z503,Z4052,Z503,Z503⟩,⟨Z1426,Z5125,Z1426,Z1426⟩,⟨(R u38 Z2368 38),(R Z6388 u88 88),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3136 63),Z7133,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z708,Z4472,Z708,Z708⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5414 u86 86),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u49 Z2550 49),Z6668,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3273 63),(R Z7277 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3637,(R Z7614 u104 104),(R u20 Z155 20)⟩,⟨(R u20 Z980 20),(R Z4786 u86 86),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2108,Z5859,Z2108,Z2108⟩,⟨(R u127 (R u87 Z2847 87) 127),(R Z6865 u104 104),(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩⟩,⟨⟨Z372,Z3847,(R Z7827 u104 104),Z372⟩,⟨(R u94 (R u90 Z1320 90) 94),Z4983,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6140,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R u90 Z3010 90),(R Z7009 u104 104),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 Z555 79),Z4120,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 Z1529 94),Z5175,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R Z2400 u102 102),Z6492,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3194,Z7170,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z733 15),Z4536,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1912,Z5640,Z1912,Z1912⟩,⟨(R u49 Z2610 49),(R Z6717 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3321,(R Z7319 u88 88),Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3359,Z7341,(R u1 Z6 1)⟩,⟨(R u15 Z739 15),Z4546,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1923,Z5694,Z1923,Z1923⟩,⟨(R u113 Z2632 113),Z6727,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u100 Z176 100),Z3645,Z7646,(R u100 Z176 100)⟩,⟨(R u20 Z985 20),(R Z4793 u86 86),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z2116,Z5864,Z2116,Z2116⟩,⟨Z2860,Z6873,Z2860,Z2860⟩⟩,⟨⟨Z378,Z3861,(R Z7832 u104 104),Z378⟩,⟨(R u94 (R u90 Z1326 90) 94),Z5000,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u108 Z2284 108),Z6155,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u63 Z3023 63),Z7015,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z576,Z4145,Z576,Z576⟩,⟨(R u94 (R u90 Z1538 90) 94),Z5181,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6540,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3208,Z7178,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3452,(R Z7472 u104 104),(R u65 Z32 65)⟩,⟨(R u15 Z762 15),Z4661,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1940 38),Z5740,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u100 Z2690 100),Z6754,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u65 Z233 65),Z3690,Z7685,(R u65 Z233 65)⟩,⟨Z1080,Z4855,Z1080,Z1080⟩,⟨Z2154,Z5995,Z2154,Z2154⟩,⟨(R Z2906 u104 104),Z6902,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u65 Z434 65),Z3886,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1371,Z5039,Z1371,Z1371⟩,⟨Z2338,Z6203,Z2338,Z2338⟩,⟨Z3071,(R Z7046 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u108 Z610 108),(R Z4272 u86 86),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1659,(R Z5361 u86 86),Z1659,Z1659⟩,⟨(R u49 Z2518 49),Z6587,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3235 63),(R Z7209 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3528,(R Z7525 u88 88),(R u65 Z65 65)⟩,⟨(R u79 Z794 79),Z4712,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2001,Z5824,Z2001,Z2001⟩,⟨Z2753,(R Z6794 u88 88),Z2753,Z2753⟩⟩,⟨⟨Z275,Z3738,Z7755,Z275⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),Z4891,(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨(R u108 Z2177 108),(R Z6048 u88 88),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u113 Z2952 113),Z6934,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z482 u26 26),Z4018,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1401,(R Z5077 u86 86),Z1401,Z1401⟩,⟨(R u38 Z2357 38),Z6344,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u108 Z3113 108),(R Z7094 u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4312 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1786 u36 36),(R Z5400 u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2539 113),(R Z6639 u104 104),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3260 127),Z7253,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3596,(R Z7555 u88 88),(R u65 Z117 65)⟩,⟨(R u87 Z961 87),Z4748,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u38 Z2046 38),Z5848,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2806,Z6828,Z2806,Z2806⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z3793,(R Z7802 u104 104),(R u87 (R u79 Z334 79) 87)⟩,⟨(R Z1260 u26 26),Z4920,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2241,Z6095,Z2241,Z2241⟩,⟨Z2992,Z6979,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z517 15),Z4076,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1439,Z5143,Z1439,Z1439⟩,⟨Z2381,Z6412,Z2381,Z2381⟩,⟨(R u127 Z3153 127),Z7148,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u94 Z714 94),Z4500,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u100 Z1860 100),Z5601,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2571 113),Z6696,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3294 127),Z7289,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3397,(R Z7381 u104 104),(R u65 Z19 65)⟩,⟨(R u79 Z744 79),Z4628,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1928 38),Z5727,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2636 113),(R Z6734 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3663,Z7651,(R u100 Z185 100)⟩,⟨(R u20 Z989 20),(R Z4798 u86 86),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2131,Z5886,Z2131,Z2131⟩,⟨Z2872,Z6881,Z2872,Z2872⟩⟩,⟨⟨(R Z400 u88 88),Z3868,Z7849,(R Z400 u88 88)⟩,⟨(R u90 Z1330 90),Z5007,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u108 Z2291 108),Z6164,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u63 Z3035 63),(R Z7020 u104 104),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R Z589 u44 44),Z4161,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5187,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6548,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3214,Z7189,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3460,(R Z7498 u88 88),(R u1 Z37 1)⟩,⟨(R u15 Z766 15),Z4672,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1944 38),Z5746,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u49 Z2707 49),Z6761,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z247,Z3699,Z7740,Z247⟩,⟨Z1088,Z4876,Z1088,Z1088⟩,⟨(R u108 Z2164 108),Z6007,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R Z2910 u88 88) u104 104),Z6907,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z447 65),Z3922,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1381,Z5043,Z1381,Z1381⟩,⟨Z2344,Z6211,Z2344,Z2344⟩,⟨(R Z3092 u44 44),Z7051,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4288 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5368 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2527 113),(R Z6603 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3241 63),(R Z7214 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3553,(R Z7530 u88 88),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4720,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2024 u104 104),Z5832,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u38 Z2767 38),(R Z6802 u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3758,Z7764,(R (R Z296 u86 86) u102 102)⟩,⟨(R u20 Z1193 20),Z4897,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2182,Z6064,Z2182,Z2182⟩,⟨(R u113 Z2958 113),(R Z6947 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u90 Z488 90),Z4032,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u20 Z1411 20),(R Z5083 u86 86),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2361,(R Z6368 u88 88),Z2361,Z2361⟩,⟨(R u108 Z3117 108),Z7112,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z693,Z4448,Z693,Z693⟩,⟨(R u100 Z1796 100),(R Z5405 u86 86),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2543 49),(R Z6647 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3266 63),(R Z7265 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3616,(R Z7563 u88 88),(R u65 Z128 65)⟩,⟨(R u20 Z973 20),Z4761,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2084,Z5852,Z2084,Z2084⟩,⟨(R u63 Z2820 63),Z6844,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z3827,Z7813,(R u87 (R u79 Z343 79) 87)⟩,⟨(R u90 Z1268 90),(R Z4944 u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u108 Z2272 108),Z6103,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u90 Z2998 90),Z6993,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u15 Z531 15),Z4092,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1470 u30 30),Z5147,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2390,Z6443,Z2390,Z2390⟩,⟨(R u127 Z3164 127),(R Z7156 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z719,Z4522,Z719,Z719⟩,⟨(R u38 Z1873 38),Z5630,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2575 113),Z6707,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3298 127),(R Z7307 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3418,(R Z7403 u88 88),(R u65 Z23 65)⟩,⟨(R u79 Z751 79),Z4638,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1932 38),Z5731,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u20 Z2665 20),Z6742,(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨(R u1 Z201 1),Z3671,Z7665,(R u1 Z201 1)⟩,⟨Z1032,Z4835,Z1032,Z1032⟩,⟨Z2136,Z5959,Z2136,Z2136⟩,⟨Z2880,(R Z6887 u88 88),Z2880,Z2880⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3876,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u90 Z1334 90),Z5011,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2316,(R Z6179 u88 88),Z2316,Z2316⟩,⟨(R u127 Z3050 127),Z7031,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z599,Z4172,Z599,Z599⟩,⟨Z1606,(R Z5345 u86 86),Z1606,Z1606⟩,⟨(R Z2477 u44 44),Z6560,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u94 Z3219 94),Z7199,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3465,(R (R Z7505 u88 88) u104 104),(R u1 Z41 1)⟩,⟨(R u79 Z786 79),Z4684,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1949 38),Z5750,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u113 Z2727 113),Z6767,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u38 Z256 38),Z3716,Z7745,(R u38 Z256 38)⟩,⟨(R Z1098 u30 30),Z4883,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2168,Z6023,Z2168,Z2168⟩,⟨(R u49 Z2920 49),Z6914,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z455,Z3980,Z455,Z455⟩,⟨(R Z1388 u95 95),Z5047,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2349,Z6223,Z2349,Z2349⟩,⟨(R Z3096 u44 44),(R Z7083 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4300 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5372 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2531 113),Z6616,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3248 127),Z7230,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z88,Z3572,(R Z7543 u88 88),Z88⟩,⟨(R u113 (R u65 Z856 65) 113),Z4733,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z2032 38),Z5839,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2781,(R Z6811 u104 104),Z2781,Z2781⟩⟩,⟨⟨Z300,Z3762,Z7768,Z300⟩,⟨Z1197,Z4902,Z1197,Z1197⟩,⟨Z2204,(R Z6075 u104 104),Z2204,Z2204⟩,⟨Z2968,(R Z6955 u88 88),Z2968,Z2968⟩⟩,⟨⟨(R u90 Z499 90),Z4040,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1421 90),(R Z5087 u86 86),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u38 Z2365 38),(R (R Z6375 u88 88) u104 104),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3126 63),Z7117,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z697 u30 30),Z4460,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1808,(R Z5409 u86 86),Z1808,Z1808⟩,⟨(R u49 Z2547 49),Z6659,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3270 63),(R Z7274 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3620,Z7575,(R u20 Z147 20)⟩,⟨(R u20 Z977 20),Z4765,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2104,Z5856,Z2104,Z2104⟩,⟨(R u127 Z2840 127),(R Z6856 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z365,Z3831,(R Z7820 u104 104),Z365⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z4950 u86 86),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6131,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u90 Z3006 90),Z6998,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z545 79),Z4108,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u94 Z1482 94),Z5172,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2397,(R Z6468 u104 104),Z2397,Z2397⟩,⟨Z3177,Z7162,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z730 15),Z4528,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1886,Z5637,Z1886,Z1886⟩,⟨(R u49 Z2595 49),Z6714,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3317,(R Z7314 u88 88),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3434,(R Z7427 u104 104),(R u65 Z28 65)⟩,⟨Z758,Z4650,Z758,Z758⟩,⟨(R u38 Z1936 38),Z5736,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u100 Z2681 100),Z6748,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u65 Z225 65),Z3680,Z7676,(R u65 Z225 65)⟩,⟨(R u87 Z1064 87),Z4851,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z2144,(R Z5975 u88 88),Z2144,Z2144⟩,⟨Z2884,Z6897,Z2884,Z2884⟩⟩,⟨⟨(R u1 Z411 1),Z3881,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1363,Z5033,Z1363,Z1363⟩,⟨Z2326,Z6195,Z2326,Z2326⟩,⟨(R u127 Z3061 127),Z7036,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u108 Z606 108),Z4184,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1631,(R Z5350 u86 86),Z1631,Z1631⟩,⟨(R u108 Z2493 108),Z6568,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u94 Z3223 94),(R Z7203 u88 88),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3496,(R Z7510 u88 88),(R u1 Z45 1)⟩,⟨(R u79 Z790 79),Z4700,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1984,Z5819,Z1984,Z1984⟩,⟨(R u113 Z2738 113),Z6777,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3724,(R Z7750 u104 104),(R u38 Z262 38)⟩,⟨(R u87 Z1167 87),Z4887,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R u108 Z2173 108),Z6031,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u113 Z2940 113),Z6922,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z470,Z4004,Z470,Z470⟩,⟨(R Z1393 u95 95),Z5054,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u38 Z2353 38),Z6232,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3106,(R Z7089 u88 88),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z648 79),(R Z4304 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u100 Z1753 100),(R Z5395 u86 86),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2535 113),Z6624,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3253 127),Z7236,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3589,(R (R Z7549 u88 88) u104 104),(R u1 Z101 1)⟩,⟨(R u90 Z910 90),Z4743,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2039,Z5843,Z2039,Z2039⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6822 u104 104),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z315 15),Z3767,(R Z7797 u104 104),(R u15 Z315 15)⟩,⟨(R u20 Z1201 20),Z4915,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u108 Z2217 108),Z6087,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2986,Z6972,Z2986,Z2986⟩⟩,⟨⟨(R u90 Z504 90),(R Z4058 u86 86),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1427,Z5131,Z1427,Z1427⟩,⟨Z2375,(R Z6391 u88 88),Z2375,Z2375⟩,⟨(R u63 Z3138 63),Z7134,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u94 Z709 94),Z4484,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5415 u86 86),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u49 Z2551 49),Z6671,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3274 63),Z7279,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3639,(R Z7615 u104 104),(R u20 Z158 20)⟩,⟨(R u20 Z981 20),(R Z4787 u86 86),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z2109,Z5860,Z2109,Z2109⟩,⟨(R u127 Z2849 127),(R Z6866 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z374,Z3848,(R Z7828 u104 104),Z374⟩,⟨(R u94 (R u90 Z1321 90) 94),Z4988,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u108 Z2280 108),(R Z6143 u104 104),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u90 Z3011 90),Z7010,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4126 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u94 Z1530 94),Z5177,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2401,Z6535,Z2401,Z2401⟩,⟨Z3198,Z7171,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z734 15),Z4538,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1918 u102 102),Z5643,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2621 113),Z6719,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3323,Z7333,Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3392,Z7354,(R u1 Z9 1)⟩,⟨(R u15 Z741 15),Z4548,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z1925 38),Z5702,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2633 113),Z6728,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z178,Z3647,Z7648,Z178⟩,⟨(R u20 Z986 20),(R Z4795 u86 86),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2121,Z5865,Z2121,Z2121⟩,⟨Z2863,Z6878,Z2863,Z2863⟩⟩,⟨⟨Z379,Z3863,Z7838,Z379⟩,⟨(R u94 (R u90 Z1327 90) 94),Z5004,(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6156,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u63 Z3024 63),(R Z7016 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z579,Z4147,Z579,Z579⟩,⟨(R u94 (R u90 Z1539 90) 94),Z5182,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6543 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3211,(R Z7181 u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3454,(R Z7489 u88 88),(R u65 Z34 65)⟩,⟨(R u15 Z763 15),Z4663,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1941 38),Z5742,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R Z2695 u84 84),Z6756,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u65 Z237 65),Z3691,Z7686,(R u65 Z237 65)⟩,⟨Z1082,Z4856,Z1082,Z1082⟩,⟨Z2155,Z6000,Z2155,Z2155⟩,⟨(R Z2907 u88 88),(R Z6903 u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z437 65),Z3894,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1375,Z5040,Z1375,Z1375⟩,⟨Z2339,Z6204,Z2339,Z2339⟩,⟨Z3073,Z7047,Z3073,Z3073⟩⟩,⟨⟨(R u108 Z611 108),(R Z4284 u86 86),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5365 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2524 49),Z6595,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3237 63),(R Z7211 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3530,(R Z7527 u88 88),(R u65 Z66 65)⟩,⟨Z810,Z4714,Z810,Z810⟩,⟨Z2015,Z5826,Z2015,Z2015⟩,⟨(R u38 Z2756 38),(R Z6796 u88 88),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨Z284,Z3739,Z7757,Z284⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),Z4892,(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨Z2179,Z6052,Z2179,Z2179⟩,⟨(R u113 Z2953 113),(R Z6939 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z483 u26 26),Z4020,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u20 Z1402 20),(R Z5080 u86 86),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2358,(R Z6356 u88 88),Z2358,Z2358⟩,⟨(R u108 Z3114 108),Z7108,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z669,Z4424,Z669,Z669⟩,⟨(R Z1787 u36 36),(R Z5401 u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2540 113),(R Z6640 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7254,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3613,(R Z7556 u88 88),(R u65 Z118 65)⟩,⟨(R Z967 u84 84),Z4749,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2050,Z5849,Z2050,Z2050⟩,⟨(R u63 Z2808 63),Z6840,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3820,Z7804,(R u79 Z335 79)⟩,⟨(R u90 Z1262 90),(R Z4939 u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u108 Z2269 108),Z6096,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2994,Z6980,Z2994,Z2994⟩⟩,⟨⟨(R u15 Z518 15),Z4077,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1445 u84 84),Z5144,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2384,(R Z6423 u104 104),Z2384,Z2384⟩,⟨(R u127 Z3154 127),Z7151,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z715,Z4504,Z715,Z715⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5605,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u113 Z2572 113),Z6699,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3295 127),Z7290,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3399,Z7395,(R u65 Z20 65)⟩,⟨(R u79 Z746 79),Z4632,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1929 38),Z5728,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2647,Z6736,Z2647,Z2647⟩⟩,⟨⟨(R Z188 u84 84),Z3665,Z7658,(R Z188 u84 84)⟩,⟨(R u20 Z990 20),Z4827,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2133,(R Z5926 u104 104),Z2133,Z2133⟩,⟨Z2874,Z6882,Z2874,Z2874⟩⟩,⟨⟨(R Z401 u104 104),Z3873,Z7851,(R Z401 u104 104)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z5008,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2295,Z6167,Z2295,Z2295⟩,⟨(R u63 Z3037 63),(R Z7021 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4163,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5188,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2454,Z6555,Z2454,Z2454⟩,⟨Z3215,Z7190,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3462,(R Z7499 u88 88),(R u1 Z38 1)⟩,⟨(R u15 Z767 15),Z4676,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1945 38),Z5747,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u49 Z2713 49),Z6762,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z249,Z3701,(R Z7741 u104 104),Z249⟩,⟨Z1089,Z4879,Z1089,Z1089⟩,⟨(R u108 Z2165 108),Z6008,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R (R Z2911 u88 88) u104 104),Z6909,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z449 65),Z3950,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1382,Z5044,Z1382,Z1382⟩,⟨Z2345,Z6212,Z2345,Z2345⟩,⟨Z3093,Z7052,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z622 15),(R Z4292 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5369 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2528 113),(R Z6604 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3242 63),(R Z7220 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3559,(R (R Z7532 u88 88) u104 104),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4724,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2027 u104 104),Z5833,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2768,(R Z6803 u88 88),Z2768,Z2768⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3759,Z7765,(R (R Z297 u86 86) u102 102)⟩,⟨(R u20 Z1194 20),Z4898,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2187,Z6067,Z2187,Z2187⟩,⟨Z2961,(R Z6949 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u90 Z491 90),Z4034,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u20 Z1412 20),(R Z5084 u86 86),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u38 Z2362 38),(R Z6371 u88 88),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3119,Z7114,Z3119,Z3119⟩⟩,⟨⟨(R Z694 u30 30),Z4452,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u100 Z1797 100),(R Z5406 u86 86),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2544 49),(R Z6648 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3267 63),Z7268,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3617,(R Z7564 u88 88),(R u65 Z129 65)⟩,⟨(R u20 Z974 20),Z4762,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2087,Z5853,Z2087,Z2087⟩,⟨(R Z2829 u23 23),Z6845,(R Z2829 u23 23),(R Z2829 u23 23)⟩⟩,⟨⟨(R u79 Z344 79),Z3828,Z7814,(R u79 Z344 79)⟩,⟨Z1273,(R Z4945 u86 86),Z1273,Z1273⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6104,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u90 Z3001 90),(R Z6994 u104 104),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z539 79),Z4098,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1471 u30 30),Z5165,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2393,Z6444,Z2393,Z2393⟩,⟨(R u127 Z3165 127),(R Z7157 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4524,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z1874 38),Z5634,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2576 113),Z6711,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3299 127),(R Z7308 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3420,(R (R Z7404 u88 88) u104 104),(R u65 Z24 65)⟩,⟨(R u79 Z753 79),Z4640,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1933 38),Z5732,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R Z2668 u36 36),Z6744,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u1 Z206 1),Z3672,(R Z7669 u104 104),(R u1 Z206 1)⟩,⟨(R Z1046 u23 23),Z4836,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2141,Z5960,Z2141,Z2141⟩,⟨Z2881,Z6889,Z2881,Z2881⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3878,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u90 Z1338 90),Z5029,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2317,(R Z6180 u88 88),Z2317,Z2317⟩,⟨(R u127 Z3051 127),Z7032,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u108 Z600 108),Z4174,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1627 u30 30),(R Z5346 u86 86),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2478,Z6563,Z2478,Z2478⟩,⟨Z3220,Z7200,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3467,(R Z7506 u88 88),(R u1 Z42 1)⟩,⟨(R u79 Z787 79),Z4688,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1977,Z5751,Z1977,Z1977⟩,⟨(R u113 Z2731 113),Z6769,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z259,Z3718,Z7746,Z259⟩,⟨(R Z1100 u30 30),Z4884,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2169,Z6024,Z2169,Z2169⟩,⟨(R u49 Z2921 49),Z6915,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z459,(R Z3986 u86 86),Z459,Z459⟩,⟨(R Z1389 u95 95),Z5048,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u38 Z2350 38),Z6227,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R Z3097 u44 44),(R Z7085 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4301 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1712,(R Z5390 u86 86),Z1712,Z1712⟩,⟨(R u113 Z2532 113),Z6619,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3249 127),(R Z7231 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3575,(R Z7544 u88 88),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4735 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z2033 38),Z5840,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2790,Z6815,Z2790,Z2790⟩⟩,⟨⟨(R u15 Z302 15),Z3763,(R Z7769 u104 104),(R u15 Z302 15)⟩,⟨Z1198,(R Z4905 u86 86),Z1198,Z1198⟩,⟨(R Z2211 u44 44),(R Z6076 u104 104),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2976,(R Z6956 u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u90 Z501 90),Z4044,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1423 90),Z5116,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u38 Z2366 38),(R Z6380 u88 88),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3127 63),Z7129,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u94 Z705 94),Z4464,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1817,(R Z5412 u86 86),Z1817,Z1817⟩,⟨(R u49 Z2548 49),Z6663,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3271 63),(R Z7275 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3632,Z7576,(R u20 Z149 20)⟩,⟨(R u20 Z978 20),Z4766,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2105,Z5857,Z2105,Z2105⟩,⟨(R u127 (R u87 Z2841 87) 127),Z6860,(R u127 (R u87 Z2841 87) 127),(R u127 (R u87 Z2841 87) 127)⟩⟩,⟨⟨Z366,Z3832,(R Z7821 u104 104),Z366⟩,⟨(R u90 Z1318 90),(R Z4951 u86 86),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6132,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z3008,Z6999,Z3008,Z3008⟩⟩,⟨⟨(R u79 Z550 79),Z4112,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1499 u95 95),Z5173,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2398 u102 102),Z6472,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3182,Z7168,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z731 15),Z4530,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1897,Z5638,Z1897,Z1897⟩,⟨(R u49 Z2597 49),Z6715,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3318,(R Z7317 u88 88),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3437,Z7432,(R u65 Z29 65)⟩,⟨(R u15 Z759 15),Z4656,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1937 38),Z5737,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2684,Z6749,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z226 65),Z3684,Z7677,(R u65 Z226 65)⟩,⟨(R Z1074 u86 86),Z4852,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2145,Z5984,Z2145,Z2145⟩,⟨Z2885,Z6899,Z2885,Z2885⟩⟩,⟨⟨(R u1 Z414 1),Z3882,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1364,Z5034,Z1364,Z1364⟩,⟨Z2328,Z6196,Z2328,Z2328⟩,⟨(R u127 Z3062 127),Z7038,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u108 Z607 108),Z4188,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u94 Z1644 94),(R Z5352 u86 86),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R Z2504 u104 104),Z6571,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3224,(R Z7205 u88 88),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3517,(R Z7511 u88 88),(R u65 Z62 65)⟩,⟨(R u79 Z791 79),Z4704,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1989,Z5820,Z1989,Z1989⟩,⟨(R u113 Z2743 113),(R Z6779 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u38 Z263 38),Z3733,(R Z7751 u104 104),(R u38 Z263 38)⟩,⟨(R u87 Z1168 87),Z4888,(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨(R u108 Z2174 108),Z6032,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u113 Z2943 113),Z6929,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z472,Z4006,Z472,Z472⟩,⟨Z1394,Z5055,Z1394,Z1394⟩,⟨Z2354,Z6288,Z2354,Z2354⟩,⟨(R u108 Z3107 108),(R Z7091 u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4306 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1763 u102 102),(R Z5396 u86 86),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2536 113),Z6627,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3254 127),Z7237,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3591,(R (R Z7550 u88 88) u104 104),(R u1 Z104 1)⟩,⟨(R (R Z913 u84 84) u86 86),Z4744,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2040,Z5844,Z2040,Z2040⟩,⟨(R (R Z2803 u86 86) u102 102),Z6825,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z318 15),Z3771,(R Z7799 u104 104),(R u15 Z318 15)⟩,⟨Z1202,Z4917,Z1202,Z1202⟩,⟨(R u108 Z2218 108),Z6088,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z2989 u26 26),Z6974,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z507,(R Z4060 u86 86),Z507,Z507⟩,⟨(R u90 Z1432 90),Z5140,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2377,(R Z6395 u88 88),Z2377,Z2377⟩,⟨(R u63 Z3140 63),Z7136,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u94 Z711 94),Z4488,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u100 Z1854 100),(R Z5416 u86 86),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2568 113),Z6691,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3291 127),Z7282,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3641,Z7630,(R Z163 u36 36)⟩,⟨(R u20 Z982 20),(R Z4788 u86 86),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2110,Z5861,Z2110,Z2110⟩,⟨(R u127 (R u87 Z2850 87) 127),(R Z6867 u104 104),(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩⟩,⟨⟨Z375,Z3854,(R Z7829 u104 104),Z375⟩,⟨(R u90 Z1323 90),Z4989,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u108 Z2281 108),(R Z6144 u104 104),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3012,Z7012,Z3012,Z3012⟩⟩,⟨⟨(R u79 Z557 79),(R Z4128 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 (R u90 Z1532 90) 94),Z5178,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6536,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3200 u30 30),Z7172,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z735 15),Z4540,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1919 u102 102),Z5660,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2622 113),Z6721,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3324,(R Z7336 u104 104),Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3394,Z7359,(R u1 Z15 1)⟩,⟨(R u79 Z742 79),Z4552,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1926 38),Z5725,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2634 113),Z6729,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3649,Z7649,(R u100 Z180 100)⟩,⟨(R u20 Z987 20),(R Z4796 u86 86),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z2122,Z5869,Z2122,Z2122⟩,⟨Z2866,Z6879,Z2866,Z2866⟩⟩,⟨⟨Z380,Z3864,Z7839,Z380⟩,⟨(R u90 Z1328 90),Z5005,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6159,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u63 Z3025 63),(R Z7018 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4148,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u94 Z1542 94),Z5183,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6544 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u94 Z3212 94),Z7185,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩⟩,⟨⟨⟨Z35,Z3456,(R (R Z7494 u88 88) u104 104),Z35⟩,⟨(R u15 Z764 15),Z4664,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u38 Z1942 38),Z5743,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2700,(R Z6757 u104 104),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z238 65),Z3696,Z7687,(R u65 Z238 65)⟩,⟨Z1083,Z4857,Z1083,Z1083⟩,⟨Z2156,(R Z6003 u104 104),Z2156,Z2156⟩,⟨(R (R Z2908 u88 88) u104 104),Z6904,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z441 65),Z3898,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1376,Z5041,Z1376,Z1376⟩,⟨Z2342,(R Z6207 u104 104),Z2342,Z2342⟩,⟨Z3075,Z7049,Z3075,Z3075⟩⟩,⟨⟨Z612,(R Z4285 u86 86),Z612,Z612⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5366 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2525 113),Z6596,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3238 63),(R Z7212 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3531,(R Z7528 u88 88),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4716,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2016,Z5827,Z2016,Z2016⟩,⟨(R u38 Z2761 38),(R Z6798 u88 88),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R Z294 u86 86),Z3741,Z7758,(R Z294 u86 86)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),Z4893,(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨Z2180,Z6056,Z2180,Z2180⟩,⟨(R u113 Z2955 113),Z6944,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z484 u26 26),Z4024,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u20 Z1403 20),(R Z5081 u86 86),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u38 Z2359 38),(R Z6363 u88 88),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3115,Z7110,Z3115,Z3115⟩⟩,⟨⟨Z671,Z4428,Z671,Z671⟩,⟨(R Z1788 u36 36),(R Z5402 u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2541,(R Z6643 u104 104),Z2541,Z2541⟩,⟨Z3264,Z7255,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3614,(R Z7561 u88 88),(R u65 Z126 65)⟩,⟨(R u20 Z971 20),(R Z4752 u86 86),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z2055 u36 36),Z5850,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u63 Z2811 63),(R Z6841 u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z3823,Z7807,(R u87 (R u79 Z340 79) 87)⟩,⟨(R u90 Z1264 90),(R Z4940 u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6099,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u90 Z2995 90),Z6981,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u15 Z519 15),Z4079,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1447,Z5145,Z1447,Z1447⟩,⟨Z2386,(R Z6424 u104 104),Z2386,Z2386⟩,⟨(R u127 Z3162 127),(R Z7154 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u94 Z716 94),Z4508,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5606,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u113 Z2573 113),Z6703,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3296 127),Z7291,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3412,(R Z7399 u88 88),(R u65 Z21 65)⟩,⟨(R u79 Z747 79),Z4634,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1930 38),Z5729,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u20 Z2656 20),Z6738,(R u20 Z2656 20),(R u20 Z2656 20)⟩⟩,⟨⟨Z194,Z3666,(R Z7660 u104 104),Z194⟩,⟨Z1023,Z4831,Z1023,Z1023⟩,⟨Z2134,Z5955,Z2134,Z2134⟩,⟨Z2875,Z6884,Z2875,Z2875⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3874,Z7852,(R (R Z402 u88 88) u104 104)⟩,⟨(R u94 (R u90 Z1332 90) 94),Z5009,(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨Z2300,Z6168,Z2300,Z2300⟩,⟨(R u127 Z3045 127),Z7023,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4164,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5189,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2475 u44 44),Z6556,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3217,Z7192,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3463,(R Z7502 u88 88),(R u1 Z39 1)⟩,⟨(R u15 Z768 15),Z4678,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u38 Z1946 38),Z5748,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u49 Z2718 49),Z6763,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u38 Z251 38),Z3703,Z7742,(R u38 Z251 38)⟩,⟨Z1092,Z4880,Z1092,Z1092⟩,⟨(R u108 Z2166 108),Z6016,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2912,(R Z6910 u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z450 65),Z3954,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1383,Z5045,Z1383,Z1383⟩,⟨Z2347,Z6219,Z2347,Z2347⟩,⟨(R Z3094 u44 44),(R Z7054 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4296 u86 86),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5370 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2529 113),Z6607,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3244 63),Z7225,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3560,(R (R Z7539 u88 88) u104 104),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4728,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z2028 u104 104),Z5834,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u38 Z2769 38),(R Z6804 u88 88),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3760,Z7766,(R (R Z298 u86 86) u102 102)⟩,⟨(R u20 Z1195 20),Z4899,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2189,Z6071,Z2189,Z2189⟩,⟨Z2965,(R Z6951 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z492,Z4036,Z492,Z492⟩,⟨Z1413,(R Z5085 u86 86),Z1413,Z1413⟩,⟨(R u38 Z2363 38),(R Z6372 u88 88),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3124,Z7115,Z3124,Z3124⟩⟩,⟨⟨(R Z695 u30 30),Z4456,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u100 Z1798 100),(R Z5407 u86 86),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2545 49),(R Z6651 u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3268 63),Z7269,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3618,(R Z7565 u88 88),(R u65 Z130 65)⟩,⟨(R u20 Z975 20),Z4763,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z2095,Z5854,Z2095,Z2095⟩,⟨(R u127 Z2834 127),Z6846,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),Z3829,Z7815,(R u87 (R u79 Z346 79) 87)⟩,⟨Z1280,(R Z4948 u86 86),Z1280,Z1280⟩,⟨(R u108 Z2274 108),(R Z6116 u88 88),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u90 Z3004 90),Z6995,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z543 79),Z4100,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u94 Z1478 94),Z5166,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R Z2395 u102 102),Z6456,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3166 127),Z7159,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4525,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u38 Z1879 38),Z5635,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2577 113),Z6712,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u127 Z3300 127),(R Z7310 u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3432,(R Z7408 u88 88),(R u65 Z25 65)⟩,⟨(R u79 Z755 79),Z4644,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u38 Z1934 38),Z5734,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2678,Z6746,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z213 1),Z3675,(R Z7670 u104 104),(R u1 Z213 1)⟩,⟨Z1048,Z4838,Z1048,Z1048⟩,⟨Z2142,Z5963,Z2142,Z2142⟩,⟨Z2882,Z6891,Z2882,Z2882⟩⟩,⟨⟨Z406,Z3879,Z406,Z406⟩,⟨Z1341,Z5030,Z1341,Z1341⟩,⟨Z2318,Z6184,Z2318,Z2318⟩,⟨(R u127 Z3056 127),Z7033,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u108 Z601 108),Z4176,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R Z1629 u30 30),(R Z5348 u86 86),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R Z2479 u44 44),Z6564,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u94 Z3221 94),Z7201,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3488,(R Z7508 u88 88),(R u1 Z43 1)⟩,⟨(R u79 Z788 79),Z4692,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1978,Z5752,Z1978,Z1978⟩,⟨(R u113 Z2732 113),(R Z6772 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u38 Z260 38),Z3719,Z7747,(R u38 Z260 38)⟩,⟨(R Z1101 u30 30),Z4885,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2170,Z6027,Z2170,Z2170⟩,⟨(R u49 Z2926 49),Z6916,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z460,(R Z3987 u86 86),Z460,Z460⟩,⟨(R Z1390 u95 95),Z5051,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2351,Z6228,Z2351,Z2351⟩,⟨(R u108 Z3100 108),(R Z7087 u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4302 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1736 u36 36),(R Z5393 u86 86),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2533 113),Z6620,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3250 127),Z7234,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3578,(R (R Z7546 u88 88) u104 104),(R u1 Z91 1)⟩,⟨Z864,Z4738,Z864,Z864⟩,⟨(R u38 Z2034 38),Z5841,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R Z2800 u102 102),Z6819,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u15 Z305 15),Z3764,(R Z7779 u104 104),(R u15 Z305 15)⟩,⟨(R u20 Z1199 20),Z4910,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R Z2212 u44 44),Z6079,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2977,(R Z6957 u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u90 Z502 90),Z4048,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1424 90),Z5120,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2367,(R Z6387 u88 88),Z2367,Z2367⟩,⟨(R u63 Z3128 63),Z7131,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u94 Z707 94),Z4468,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5413 u86 86),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u49 Z2549 49),Z6667,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3272 63),(R Z7276 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3633,Z7589,(R u20 Z153 20)⟩,⟨(R u20 Z979 20),Z4767,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2107,Z5858,Z2107,Z2107⟩,⟨(R u127 Z2846 127),Z6861,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z369,Z3842,(R Z7822 u104 104),Z369⟩,⟨(R u94 (R u90 Z1319 90) 94),Z4980,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u108 Z2278 108),Z6139,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u90 Z3009 90),Z7000,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z551 79),Z4116,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 (R u90 Z1527 90) 94),Z5174,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R Z2399 u102 102),Z6487,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3188,Z7169,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z732 15),Z4532,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1911,Z5639,Z1911,Z1911⟩,⟨(R u49 Z2598 49),Z6716,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3320,(R Z7318 u88 88),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3439,Z7450,(R u65 Z30 65)⟩,⟨(R u15 Z760 15),Z4658,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1938 38),Z5738,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u100 Z2685 100),(R Z6750 u88 88),(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R u65 Z227 65),Z3686,Z7682,(R u65 Z227 65)⟩,⟨Z1077,Z4853,Z1077,Z1077⟩,⟨Z2146,Z5991,Z2146,Z2146⟩,⟨Z2886,Z6900,Z2886,Z2886⟩⟩,⟨⟨(R u1 Z415 1),Z3883,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1366,Z5036,Z1366,Z1366⟩,⟨Z2329,Z6199,Z2329,Z2329⟩,⟨(R u127 Z3063 127),(R Z7039 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z608,(R Z4268 u86 86),Z608,Z608⟩,⟨(R u94 Z1645 94),(R Z5356 u86 86),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u49 Z2511 49),(R Z6575 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3233 63),(R Z7207 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3521,(R Z7523 u88 88),(R u65 Z63 65)⟩,⟨(R u79 Z792 79),Z4708,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1990,Z5821,Z1990,Z1990⟩,⟨(R u113 Z2744 113),Z6791,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u38 Z265 38),Z3735,(R Z7752 u104 104),(R u38 Z265 38)⟩,⟨(R u87 Z1174 87),Z4889,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R u108 Z2175 108),Z6035,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u113 Z2946 113),Z6930,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z480 u26 26),Z4008,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u20 Z1399 20),(R Z5075 u86 86),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2355,Z6311,Z2355,Z2355⟩,⟨(R u108 Z3109 108),(R Z7092 u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4308 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1765,(R Z5397 u86 86),Z1765,Z1765⟩,⟨(R u113 Z2537 113),(R Z6631 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3257 127),Z7249,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3593,(R (R Z7551 u88 88) u104 104),(R u65 Z115 65)⟩,⟨Z917,Z4745,Z917,Z917⟩,⟨(R u38 Z2044 38),Z5846,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6826,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z328 79),Z3773,(R Z7800 u104 104),(R u79 Z328 79)⟩,⟨Z1235,Z4918,Z1235,Z1235⟩,⟨(R u108 Z2223 108),Z6091,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z2990 u26 26),(R Z6975 u104 104),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z512,Z4070,Z512,Z512⟩,⟨(R u90 Z1433 90),Z5141,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2378,(R Z6400 u88 88),Z2378,Z2378⟩,⟨(R u127 Z3151 127),(R Z7145 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z712,Z4492,Z712,Z712⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5417 u86 86),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u113 Z2569 113),Z6692,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3292 127),Z7287,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z172,Z3642,Z7644,Z172⟩,⟨(R u20 Z983 20),(R Z4791 u86 86),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2112,Z5862,Z2112,Z2112⟩,⟨(R u127 (R u87 Z2852 87) 127),(R Z6868 u104 104),(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩⟩,⟨⟨Z376,Z3858,(R Z7830 u104 104),Z376⟩,⟨(R u90 Z1324 90),Z4991,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z6147,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z3018,Z7013,Z3018,Z3018⟩⟩,⟨⟨Z562,Z4140,Z562,Z562⟩,⟨(R u94 (R u90 Z1533 90) 94),Z5179,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6537,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3201 u30 30),(R Z7174 u88 88),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z736 15),Z4542,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R Z1920 u102 102),Z5661,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2623 113),Z6723,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3325,Z7339,Z3325,Z3325⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36023 ok36023)
