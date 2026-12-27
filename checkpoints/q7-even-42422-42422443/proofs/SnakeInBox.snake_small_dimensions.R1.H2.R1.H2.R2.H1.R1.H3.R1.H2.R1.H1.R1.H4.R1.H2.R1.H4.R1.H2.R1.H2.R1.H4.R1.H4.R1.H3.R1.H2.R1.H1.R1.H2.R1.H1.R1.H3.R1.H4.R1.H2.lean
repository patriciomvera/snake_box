import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s33747 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8658034753) (lf 828737101985349640) (lf 155653)) (node (lf 1826971) (lf 1116999920441557020) (lf 9002947957855609290808) (lf 1826971)) (node (lf 12953526433) (lf 9150341748868272947224) (lf 12953526433) (lf 12953526433)) (node (lf 1135030266232520916) (lf 1117009263874179148) (lf 1135030266232520916) (lf 1135030266232520916))) (node (node (lf 92919001325703) (lf 3506479) (lf 101164465455116) (lf 92919001325703)) (node (lf 31338833174565) (lf 927848738104918074) (lf 31338833174565) (lf 31338833174565)) (node (lf 99740291233317385855918146) (lf 8265042150715703230492) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16443547845) (lf 860285394758287372) (lf 16443547845) (lf 16443547845))) (node (node (lf 10403094675) (lf 3490139) (lf 8707610890496253411364) (lf 10403094675)) (node (lf 35737416622097) (lf 1008922877850550356) (lf 35737416622097) (lf 35737416622097)) (node (lf 53331750412361) (lf 8265105207707556298792) (lf 53331750412361) (lf 53331750412361)) (node (lf 1990771) (lf 1004413778718703654) (lf 1990771) (lf 1990771))) (node (node (lf 828750302635278472) (lf 107215269134352) (lf 11408900138) (lf 828750302635278472)) (node (lf 66524279136281) (lf 1135002771930857488) (lf 66524279136281) (lf 66524279136281)) (node (lf 12617996332616565440534) (lf 7379562422871689527354) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8389615675) (lf 1062972120760156228) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1335443) (lf 3285391) (lf 111059801817096) (lf 1335443)) (node (lf 6509830161) (lf 981877088682983464) (lf 9002947964452679057476) (lf 6509830161)) (node (lf 97926681079912863791333380) (lf 864774696439644184) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332555735073) (lf 9150548944137946316878) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 5033517067) (lf 3522875) (lf 8707773006888699510796) (lf 5033517067)) (node (lf 12416524425) (lf 963875884313002048) (lf 12416524425) (lf 12416524425)) (node (lf 44535388921869) (lf 8265096193911231774748) (lf 44535388921869) (lf 44535388921869)) (node (lf 1892521) (lf 990868890211549196) (lf 1892521) (lf 1892521))) (node (node (lf 86321931657363) (lf 3178869) (lf 1062939679261065252) (lf 86321931657363)) (node (lf 133603213598867) (lf 1135030264486920288) (lf 133603213598867) (lf 133603213598867)) (node (lf 50033618231379) (lf 7822284274044454305838) (lf 50033618231379) (lf 50033618231379)) (node (lf 2007157) (lf 11409285162) (lf 2007157) (lf 2007157))) (node (node (lf 12550627467) (lf 136352529055760) (lf 1062947375842476080) (lf 12550627467)) (node (lf 12953526441) (lf 954868679756480528) (lf 12953526441) (lf 12953526441)) (node (lf 67626072694859) (lf 1008911876090331200) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792889672658419804) (lf 1062960569982378058) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 10000375941) (lf 3375385) (lf 7305649320498383061004) (lf 10000375941)) (node (lf 1400995) (lf 927848737299611694) (lf 114362765934666) (lf 1400995)) (node (lf 98531217785703672605851654) (lf 8043708241229526974488) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 942183) (lf 9298167937122211463254) (lf 942183) (lf 942183))) (node (node (lf 85771370446980) (lf 3211591) (lf 90169885884436) (lf 85771370446980)) (node (lf 3288686629) (lf 1008916278633300040) (lf 3288686629) (lf 3288686629)) (node (lf 59929625468941) (lf 7379517376979811090472) (lf 59929625468941) (lf 59929625468941)) (node (lf 16846266603) (lf 891817739512496148) (lf 16846266603) (lf 16846266603))) (node (node (lf 7822122132367603810436) (lf 3506557) (lf 115459727441956) (lf 7822122132367603810436)) (node (lf 16443187365) (lf 756690501989793808) (lf 16443187365) (lf 16443187365)) (node (lf 8043744303020015894674) (lf 9298086850338686091310) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023543) (lf 129755190755376) (lf 2023543) (lf 2023543))) (node (node (lf 10537361549) (lf 927848735823216664) (lf 1098987168514752560) (lf 10537361549)) (node (lf 12550824107) (lf 136347495530512) (lf 12550824107) (lf 12550824107)) (node (lf 1810525) (lf 9298276011418640646208) (lf 1810525) (lf 1810525)) (node (lf 16980484317) (lf 15839518828) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 13355786375) (lf 3195173) (lf 7674611223571009454092) (lf 13355786375)) (node (lf 88858040197222780681601030) (lf 107214598144054) (lf 134154378182736) (lf 88858040197222780681601030)) (node (lf 44535120453641) (lf 756690504405811228) (lf 44535120453641) (lf 44535120453641)) (node (lf 1597603) (lf 1004410478170505224) (lf 1597603) (lf 1597603))) (node (node (lf 927837190347636870) (lf 3457359) (lf 7748542319452104507412) (lf 927837190347636870)) (node (lf 91277957943850287122137102) (lf 138551552344140) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912858300559) (lf 7822320299542938452008) (lf 114912858300559) (lf 114912858300559)) (node (lf 1958123) (lf 891817740586237988) (lf 1958123) (lf 1958123))) (node (node (lf 13745439023113) (lf 138549404860483) (lf 990883183661023270) (lf 13745439023113)) (node (lf 93696104730989123407757334) (lf 927833887449874448) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510330785989) (lf 9150449851752004452406) (lf 121510330785989) (lf 121510330785989)) (node (lf 2039929) (lf 1004418177973239864) (lf 2039929) (lf 2039929))) (node (node (lf 270351) (lf 878304192388087836) (lf 1062970465587003440) (lf 270351)) (node (lf 138551351525532) (lf 1117015860944044048) (lf 138551351525532) (lf 138551351525532)) (node (lf 68725987057693) (lf 9298113886230101524552) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105567) (lf 81372987424776) (lf 2105567) (lf 2105567))))) (node (node (node (node (lf 1106053) (lf 17249050849) (lf 990866690986606600) (lf 1106053)) (node (lf 1564815) (lf 819747502097350696) (lf 134152767569976) (lf 1564815)) (node (lf 581699) (lf 7600842268271616311320) (lf 581699) (lf 581699)) (node (lf 1135028616763703452) (lf 1135024762163740748) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 110512261243017) (lf 3309875) (lf 7674728317161321299980) (lf 110512261243017)) (node (lf 31338833174537) (lf 1008908582051905594) (lf 31338833174537) (lf 31338833174537)) (node (lf 129207314800843) (lf 981870486714155036) (lf 129207314800843) (lf 129207314800843)) (node (lf 6912794663) (lf 882782499154460684) (lf 6912794663) (lf 6912794663))) (node (node (lf 14161207443) (lf 3375457) (lf 7305676355290286866468) (lf 14161207443)) (node (lf 35737416572945) (lf 1008923975214694486) (lf 35737416572945) (lf 35737416572945)) (node (lf 44535388905489) (lf 6863008546213539004462) (lf 44535388905489) (lf 44535388905489)) (node (lf 8255332403) (lf 14966636582) (lf 8255332403) (lf 8255332403))) (node (node (lf 3959660571) (lf 13086851088) (lf 7231952432688632627242) (lf 3959660571)) (node (lf 66524279021593) (lf 981884780365135888) (lf 66524279021593) (lf 66524279021593)) (node (lf 135804116164807) (lf 8265105217603160948794) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599003) (lf 13288333382) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1409359877) (lf 3211529) (lf 120955406614536) (lf 1409359877)) (node (lf 15100813469) (lf 1134999476013858856) (lf 129755526299716) (lf 15100813469)) (node (lf 125907571875973) (lf 7600959361861928157208) (lf 125907571875973) (lf 125907571875973)) (node (lf 106390194929471084095471648) (lf 9298140911126400680014) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 13624254603) (lf 3440961) (lf 8117504218126684389388) (lf 13624254603)) (node (lf 7181033515) (lf 1008911880586788928) (lf 7181033515) (lf 7181033515)) (node (lf 59929625469003) (lf 9150548916650155622428) (lf 59929625469003) (lf 59929625469003)) (node (lf 1876169) (lf 1099000914021089292) (lf 1876169) (lf 1876169))) (node (node (lf 117108525670547) (lf 3252619) (lf 101166076067876) (lf 117108525670547)) (node (lf 12416606357) (lf 756688302966505488) (lf 12416606357) (lf 12416606357)) (node (lf 102158438020456222141603906) (lf 9150449847353957941294) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13724936101522781798484) (lf 105015708942384) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1286173) (lf 756694357796782104) (lf 936849882931986480) (lf 1286173)) (node (lf 16711622825) (lf 1116998268757737488) (lf 16711622825) (lf 16711622825)) (node (lf 121510733439179) (lf 7896134310629814681664) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020102025498824900700) (lf 1062972121565462608) (lf 14020102025498824900700) (lf 14020102025498824900700)))) (node (node (node (lf 13221666949) (lf 3375389) (lf 8707601870102859120652) (lf 13221666949)) (node (lf 6778331173) (lf 963877534318641198) (lf 8117513259410799607882) (lf 6778331173)) (node (lf 127008023060679) (lf 7896161310237346398232) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990885) (lf 105012756471820) (lf 1990885) (lf 1990885))) (node (node (lf 10470137988) (lf 3424585) (lf 765693303735009300) (lf 10470137988)) (node (lf 7315218469) (lf 1135017070347386952) (lf 7315218469) (lf 7315218469)) (node (lf 100344827939109294114897932) (lf 9150404808059149271080) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943787) (lf 12819005460) (lf 16040943787) (lf 16040943787))) (node (node (lf 5838921751) (lf 3408255) (lf 9003074047650059616292) (lf 5838921751)) (node (lf 2007189) (lf 864776894657298448) (lf 2007189) (lf 2007189)) (node (lf 1744981) (lf 9298113871936450363438) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 909832140035276850) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805813397) (lf 981891931351760920) (lf 1062960569982206000) (lf 10805813397)) (node (lf 138001260109995) (lf 1008919572671741968) (lf 138001260109995) (lf 138001260109995)) (node (lf 53332555816989) (lf 1008916274136842312) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056879) (lf 16376389748) (lf 1056879) (lf 1056879)))) (node (node (node (lf 13355901063) (lf 3162407) (lf 9002776796880513089548) (lf 13355901063)) (node (lf 100617059377319) (lf 981891933365026870) (lf 129757136912476) (lf 100617059377319)) (node (lf 13490512069) (lf 783712102170083356) (lf 13490512069) (lf 13490512069)) (node (lf 7315693637) (lf 945860934235734024) (lf 7315693637) (lf 7315693637))) (node (node (lf 44533509398537) (lf 3162451) (lf 114359142055956) (lf 44533509398537)) (node (lf 131403384971407) (lf 963883583041880142) (lf 131403384971407) (lf 131403384971407)) (node (lf 113813078204559) (lf 963862685006004264) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943823) (lf 12819136548) (lf 16040943823) (lf 16040943823))) (node (node (lf 10330320810210796666888) (lf 107212852920336) (lf 101166210285606) (lf 10330320810210796666888)) (node (lf 135801968418983) (lf 1134999473395925008) (lf 135801968418983) (lf 135801968418983)) (node (lf 117112149942421) (lf 954863182198439990) (lf 117112149942421) (lf 117112149942421)) (node (lf 1693419988264583224) (lf 990893079265796152) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 778267) (lf 900827138327379996) (lf 7305793459875714990136) (lf 778267)) (node (lf 516151) (lf 702645109854011416) (lf 516151) (lf 516151)) (node (lf 68725718491165) (lf 8265123239698251857992) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056415) (lf 7231862342004387381256) (lf 2056415) (lf 2056415))))) (node (node (node (node (lf 1597573) (lf 17249018049) (lf 101164197019656) (lf 1597573)) (node (lf 2214830105) (lf 878307491728326696) (lf 7674755369545411149892) (lf 2214830105)) (node (lf 1630403) (lf 7084369463003828371480) (lf 1630403) (lf 1630403)) (node (lf 778331) (lf 1117015860944044108) (lf 778331) (lf 778331))) (node (node (lf 7379454317793297612932) (lf 3506487) (lf 8707745985290935238668) (lf 7379454317793297612932)) (node (lf 31339370061833) (lf 1135014320964337722) (lf 31339370061833) (lf 31339370061833)) (node (lf 1053962173398212802) (lf 7822347314543632957468) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1892519) (lf 936825694683004940) (lf 1892519) (lf 1892519))) (node (node (lf 7748434236364146507923) (lf 3490145) (lf 801730896981262372) (lf 7748434236364146507923)) (node (lf 11289668611578869858322) (lf 1008926174237950042) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 12396576851988690042896) (lf 9297978763947629002798) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16443662547) (lf 801734198536060970) (lf 16443662547) (lf 16443662547))) (node (node (lf 3959644171) (lf 116561319460880) (lf 107763548586026) (lf 3959644171)) (node (lf 12416639129) (lf 864793387331960848) (lf 12416639129) (lf 12416639129)) (node (lf 1108007568553951430) (lf 7896107289032050409536) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846250203) (lf 1004417079669555274) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 4630618117) (lf 3408145) (lf 666609713886167052) (lf 4630618117)) (node (lf 1008911880453062808) (lf 878304193596047406) (lf 9003074065242245660740) (lf 1008911880453062808)) (node (lf 8412670170696942895236) (lf 927825091357147160) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1153045214564942032) (lf 8043744303011894837332) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 13624500363) (lf 3547567) (lf 120955675049996) (lf 13624500363)) (node (lf 129205167055019) (lf 1135012670153392192) (lf 129205167055019) (lf 129205167055019)) (node (lf 59928820162629) (lf 6715398561528040243240) (lf 59928820162629) (lf 59928820162629)) (node (lf 1646761) (lf 860280997248581652) (lf 1646761) (lf 1646761))) (node (node (lf 117108525703317) (lf 3449251) (lf 107763145932836) (lf 117108525703317)) (node (lf 2007219) (lf 864774695634010128) (lf 2007219) (lf 2007219)) (node (lf 133605092925651) (lf 8043681231726390607918) (lf 133605092925651) (lf 133605092925651)) (node (lf 16443662549) (lf 108864469516336) (lf 16443662549) (lf 16443662549))) (node (node (lf 85837127537679366701088780) (lf 837759151089598488) (lf 1098979471933243440) (lf 85837127537679366701088780)) (node (lf 136902151184537) (lf 954873077803057168) (lf 136902151184537) (lf 136902151184537)) (node (lf 121510733373595) (lf 9298086860234290741312) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599005) (lf 1062964968028889170) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 1006706695) (lf 3490077) (lf 7674593209172499939340) (lf 1006706695)) (node (lf 1026913085091496068) (lf 1116988376039227438) (lf 129755928952906) (lf 1026913085091496068)) (node (lf 8486466157489772093634) (lf 8043744270026546003992) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1990887) (lf 120959097626716) (lf 1990887) (lf 1990887))) (node (node (lf 3154239499) (lf 3244363) (lf 990873288056373268) (lf 3154239499)) (node (lf 7315267597) (lf 116561319460940) (lf 7315267597) (lf 7315267597)) (node (lf 61028331806791) (lf 864783492532666408) (lf 61028331806791) (lf 61028331806791)) (node (lf 9224444023324234301610) (lf 1062954525352886292) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14429659287) (lf 3539327) (lf 93469628776486) (lf 14429659287)) (node (lf 31339772796967) (lf 1008892084880637968) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135158341) (lf 9298167915131978907694) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130775) (lf 11946156082) (lf 16712130775) (lf 16712130775))) (node (node (lf 14832378013) (lf 1135014318682636312) (lf 990906273405468720) (lf 14832378013)) (node (lf 16980123835) (lf 981901273039798288) (lf 16980123835) (lf 16980123835)) (node (lf 68725718605901) (lf 8043708267617806041160) (lf 68725718605901) (lf 68725718605901)) (node (lf 1007711) (lf 6272523563778688778248) (lf 1007711) (lf 1007711)))) (node (node (node (lf 13745036271621) (lf 3375401) (lf 909804095509233676) (lf 13745036271621)) (node (lf 100617059360903) (lf 1135007172595253302) (lf 100617059360903) (lf 100617059360903)) (node (lf 14027399365) (lf 819740899189112860) (lf 14027399365) (lf 14027399365)) (node (lf 6778560549) (lf 990896930509520904) (lf 6778560549) (lf 6778560549))) (node (node (lf 82209907429036952849072140) (lf 3408215) (lf 134150351650836) (lf 82209907429036952849072140)) (node (lf 1071961176664260750) (lf 1008919579315667022) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8191291231262545068174) (lf 1134999473396219944) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040714415) (lf 1062939679261450276) (lf 16040714415) (lf 16040714415))) (node (node (lf 101715094462601) (lf 107214061027344) (lf 8707800042780114944038) (lf 101715094462601)) (node (lf 9076653869361651826838) (lf 900815587817930768) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134705007206549) (lf 7896134305132256542774) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130745) (lf 1004413780731969604) (lf 16712130745) (lf 16712130745))) (node (node (lf 1319067) (lf 927848736091652124) (lf 108863999754296) (lf 1319067)) (node (lf 1564855) (lf 9297861658262689251352) (lf 1564855) (lf 1564855)) (node (lf 123709890977949) (lf 963883575726948428) (lf 123709890977949) (lf 123709890977949)) (node (lf 1958111) (lf 7231871349203642138632) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 1597575) (lf 3162371) (lf 107761266884616) (lf 1597575)) (node (lf 2214797329) (lf 927848736896958504) (lf 8707773037675025088580) (lf 2214797329)) (node (lf 46734412161093) (lf 9150404799263056248856) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827035) (lf 8043735292514105196622) (lf 1827035) (lf 1827035))) (node (node (lf 2885787659) (lf 3391803) (lf 7674755338759085572108) (lf 2885787659)) (node (lf 12416524455) (lf 107215269232704) (lf 12416524455) (lf 12416524455)) (node (lf 8634058124478159274122) (lf 9150512887853136592924) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577781927) (lf 12818939916) (lf 16577781927) (lf 16577781927))) (node (node (lf 10182981046451145187346) (lf 3309923) (lf 909817289648767012) (lf 10182981046451145187346)) (node (lf 12282388627) (lf 1135026965952036954) (lf 12282388627) (lf 12282388627)) (node (lf 15101206735) (lf 8264979110216524578862) (lf 15101206735) (lf 15101206735)) (node (lf 16846315731) (lf 882798991828877354) (lf 16846315731) (lf 16846315731))) (node (node (lf 12550643867) (lf 119859854393360) (lf 129753781469226) (lf 12550643867)) (node (lf 136902151184567) (lf 1135009369000722448) (lf 136902151184567) (lf 136902151184567)) (node (lf 9076798001593970114710) (lf 9298059838636526469184) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 13556768842) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9463472261) (lf 3178773) (lf 6272631652368769122316) (lf 9463472261)) (node (lf 352291) (lf 900827139535339566) (lf 129755660517446) (lf 352291)) (node (lf 56630687899719) (lf 1008889885857775640) (lf 56630687899719) (lf 56630687899719)) (node (lf 1153045214564843680) (lf 9298167936022699835476) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 5167521805) (lf 3260741) (lf 9003074034455920082956) (lf 5167521805)) (node (lf 1053944579064422562) (lf 927851487487967304) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 59928820162573) (lf 7822203205952626606120) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742795) (lf 828743701672427540) (lf 7315742795) (lf 7315742795))) (node (node (lf 10537312389) (lf 3219847) (lf 111061680865316) (lf 10537312389)) (node (lf 1515685) (lf 981868287690473488) (lf 1515685) (lf 1515685)) (node (lf 133604958691475) (lf 7822347324439237607470) (lf 133604958691475) (lf 133604958691475)) (node (lf 16712114389) (lf 1564720) (lf 16712114389) (lf 16712114389))) (node (node (lf 10478164982626875768844) (lf 900827138058944536) (lf 990899676335603760) (lf 10478164982626875768844)) (node (lf 11584834533905444192282) (lf 113254932774928) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 8191345281055680184474) (lf 8265105220901695832128) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249050845) (lf 14764728412) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 4765048839) (lf 3473695) (lf 6789167508031340363788) (lf 4765048839)) (node (lf 30239321546759) (lf 837769597188259894) (lf 9003074068540780544074) (lf 30239321546759)) (node (lf 8486466157489704943750) (lf 9298140881439586730008) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925315) (lf 860277697908342792) (lf 1925315) (lf 1925315))) (node (node (lf 13892706443) (lf 3457357) (lf 101165002326036) (lf 13892706443)) (node (lf 1433647) (lf 123156241842252) (lf 1433647) (lf 1433647)) (node (lf 100948774286038799349235726) (lf 9150449844055423057960) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16980484325) (lf 1004396186398179364) (lf 16980484325) (lf 16980484325))) (node (node (lf 14429642887) (lf 102265520676922) (lf 882796790993518630) (lf 14429642887)) (node (lf 65424633258023) (lf 837761893560287248) (lf 65424633258023) (lf 65424633258023)) (node (lf 51132995510293) (lf 7379562420672666271798) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781975) (lf 1062972119552196658) (lf 16577781975) (lf 16577781975))) (node (node (lf 14832345229) (lf 878297595318222876) (lf 1098993765584617520) (lf 14832345229)) (node (lf 1581213) (lf 1008923970718318608) (lf 1581213) (lf 1581213)) (node (lf 68725987057749) (lf 7896161336625625464904) (lf 68725987057749) (lf 68725987057749)) (node (lf 115457138689183988937637950) (lf 8707493781512778776584) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 40134926082057) (lf 3457325) (lf 1062926485121531916) (lf 40134926082057)) (node (lf 8486322021408760414342) (lf 900827140340645946) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663051) (lf 7600959364060951412764) (lf 1663051) (lf 1663051)) (node (lf 1876133) (lf 860280996711710732) (lf 1876133) (lf 1876133))) (node (node (lf 3422724115) (lf 3359067) (lf 7231871364596804927524) (lf 3422724115)) (node (lf 4362477615) (lf 1135020368882270286) (lf 4362477615) (lf 4362477615)) (node (lf 1712209) (lf 8265096200508301541416) (lf 1712209) (lf 1712209)) (node (lf 2105581) (lf 765703202493775910) (lf 2105581) (lf 2105581))) (node (node (lf 6789122479188201341064) (lf 102265520603152) (lf 801734195516145706) (lf 6789122479188201341064)) (node (lf 35737953558553) (lf 963865983540641808) (lf 35737953558553) (lf 35737953558553)) (node (lf 1098999269653364884) (lf 9150539923744552026166) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1153058410315284664) (lf 13154115652) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1826977) (lf 981891931620196380) (lf 8117477220718175928376) (lf 1826977)) (node (lf 11806492703664705568816) (lf 7379454317788934766616) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 139103322218709) (lf 1135020364117164108) (lf 139103322218709) (lf 139103322218709)) (node (lf 8658067577) (lf 6789167505832317108232) (lf 8658067577) (lf 8658067577)))))) (node (node (node (node (node (lf 90119) (lf 8657838145) (lf 882780298319101960) (lf 90119)) (node (lf 1237135) (lf 1134996726765027356) (lf 115461069619256) (lf 1237135)) (node (lf 1153027620231119008) (lf 6862972505321892069400) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1008927827197329564) (lf 1135023662652096588) (lf 1008927827197329564) (lf 1008927827197329564))) (node (node (lf 110511187370119) (lf 3522863) (lf 8707691942095406694412) (lf 110511187370119)) (node (lf 22542605918217) (lf 954870335869190202) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291179273090748661770) (lf 927827290380402716) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15369543845) (lf 1004400582834143244) (lf 15369543845) (lf 15369543845))) (node (node (lf 12013707411) (lf 3539291) (lf 765702099828031524) (lf 12013707411)) (node (lf 4362477609) (lf 1117009268907638868) (lf 4362477609) (lf 4362477609)) (node (lf 44535523123217) (lf 8265123222106065813544) (lf 44535523123217) (lf 44535523123217)) (node (lf 8255348851) (lf 1004418176765280294) (lf 8255348851) (lf 8255348851))) (node (node (lf 828750302635262088) (lf 109962102112272) (lf 1062942977795948586) (lf 828750302635262088)) (node (lf 35737953443865) (lf 837769590141796368) (lf 35737953443865) (lf 35737953443865)) (node (lf 12618104422856248672278) (lf 900822185156345914) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8255135803) (lf 936857586962661446) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1597587) (lf 3293443) (lf 114358336749576) (lf 1597587)) (node (lf 6510092321) (lf 981891932425502760) (lf 115461874925636) (lf 6510092321)) (node (lf 97926681115941660810297348) (lf 8265006119719660945432) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12987084341976450695248) (lf 9298122896727891165262) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 9597722763) (lf 3350935) (lf 9002920912068589207564) (lf 9597722763)) (node (lf 828755251310133384) (lf 963877535526600768) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 51132458688581) (lf 9298113862040845713436) (lf 51132458688581) (lf 51132458688581)) (node (lf 16711999689) (lf 1062926485121916940) (lf 16711999689) (lf 16711999689))) (node (node (lf 10268876947) (lf 3277173) (lf 1098968476816900132) (lf 10268876947)) (node (lf 8929061901273685835922) (lf 1135043456478969976) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 63227757764691) (lf 7896071250339426730030) (lf 63227757764691) (lf 63227757764691)) (node (lf 68727597867109) (lf 1062972119015325738) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14698111115) (lf 138549404860432) (lf 882806686598234160) (lf 14698111115)) (node (lf 12953526425) (lf 963875879145439248) (lf 12953526425) (lf 12953526425)) (node (lf 104576584825608357357961242) (lf 1116998268757835840) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020102025499227619436) (lf 1062972121162809418) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 11074117765) (lf 3408153) (lf 7453223273088327909388) (lf 11074117765)) (node (lf 1466531) (lf 954858789453594670) (lf 8117504252211544850506) (lf 1466531)) (node (lf 118211393167559) (lf 8265069170114444247064) (lf 118211393167559) (lf 118211393167559)) (node (lf 106994141370981130044981282) (lf 9298276023513268551766) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9463480452) (lf 3227975) (lf 747678905225494548) (lf 9463480452)) (node (lf 3288686605) (lf 1008916280780783688) (lf 3288686605) (lf 3288686605)) (node (lf 100344827939109294114947140) (lf 819747496258879528) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726091) (lf 909832138022010900) (lf 15906726091) (lf 15906726091))) (node (node (lf 1237015) (lf 3539325) (lf 120957285662756) (lf 1237015)) (node (lf 16443187349) (lf 783712100156669968) (lf 16443187349) (lf 16443187349)) (node (lf 8929188018558074372242) (lf 7896161322331974303790) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121147507) (lf 134153237332016) (lf 8121147507) (lf 8121147507))) (node (node (lf 121506572230797) (lf 954870333587488792) (lf 936859778536783920) (lf 121506572230797)) (node (lf 16845856947) (lf 954876376337989648) (lf 16845856947) (lf 16845856947)) (node (lf 53332555817045) (lf 927851479636213832) (lf 53332555817045) (lf 53332555817045)) (node (lf 9445872513900345131228) (lf 16375513151) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 11208351879) (lf 3260709) (lf 93467883945996) (lf 11208351879)) (node (lf 88859811120685952419553314) (lf 927848737836482614) (lf 120960372670546) (lf 88859811120685952419553314)) (node (lf 44535120437257) (lf 7822176177757792567324) (lf 44535120437257) (lf 44535120437257)) (node (lf 8929278100447367282850) (lf 891817738707189768) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 26939175837705) (lf 3490127) (lf 111060607123476) (lf 26939175837705)) (node (lf 91277957943849737030778894) (lf 954876381639639118) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131405666967751) (lf 8265042157312772997160) (lf 131405666967751) (lf 131405666967751)) (node (lf 1958119) (lf 1004411579561197604) (lf 1958119) (lf 1958119))) (node (node (lf 31337759301653) (lf 89620398407696) (lf 1062940778772693030) (lf 31337759301653)) (node (lf 135802102669491) (lf 954855485616750608) (lf 135802102669491) (lf 135802102669491)) (node (lf 134705007206611) (lf 9298023804341949300790) (lf 134705007206611) (lf 134705007206611)) (node (lf 1693423836756623476) (lf 12819300408) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 778273) (lf 864780749122306076) (lf 1098999263142838320) (lf 778273)) (node (lf 1564735) (lf 1135030259721961488) (lf 1564735) (lf 1564735)) (node (lf 68725718556749) (lf 8043744296414825070664) (lf 68725718556749) (lf 68725718556749)) (node (lf 2105535) (lf 8117233999950018412552) (lf 2105535) (lf 2105535))))) (node (node (node (node (lf 1138821) (lf 17249050817) (lf 1062924286098276360) (lf 1138821)) (node (lf 1826959) (lf 878301994170105896) (lf 7453376426261984362564) (lf 1826959)) (node (lf 614467) (lf 7822203197156533583896) (lf 614467) (lf 614467)) (node (lf 1135030266232471708) (lf 1008926169741606988) (lf 1135030266232471708) (lf 1135030266232471708))) (node (node (lf 756688309476966532) (lf 3326259) (lf 7748515293456293724172) (lf 756688309476966532)) (node (lf 31339370061861) (lf 1008913531397734458) (lf 31339370061861) (lf 31339370061861)) (node (lf 120410416439435) (lf 1008892084881031196) (lf 120410416439435) (lf 120410416439435)) (node (lf 1958119) (lf 891817738975625228) (lf 1958119) (lf 1958119))) (node (node (lf 12013756563) (lf 3408225) (lf 7674611236765148987428) (lf 12013756563)) (node (lf 1466419) (lf 1008923977362178134) (lf 1466419) (lf 1466419)) (node (lf 53331750395921) (lf 7084369475098456277038) (lf 53331750395921) (lf 53331750395921)) (node (lf 7718199347) (lf 1062940778773078054) (lf 7718199347) (lf 7718199347))) (node (node (lf 6107144219) (lf 113260637044752) (lf 7674674290458467172394) (lf 6107144219)) (node (lf 11511308769138242404392) (lf 1008906378532012048) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 118211661586583) (lf 900825483691229248) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980598971) (lf 14966898758) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 2483101701) (lf 3260681) (lf 129751499767816) (lf 2483101701)) (node (lf 12953329817) (lf 1135014319756378152) (lf 134153572876356) (lf 12953329817)) (node (lf 1026937276696404162) (lf 7822320290746845429784) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 12987084341976450596896) (lf 9150593980134220103758) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 11476787339) (lf 3473729) (lf 8707800028486463782924) (lf 11476787339)) (node (lf 3959775243) (lf 1008913531800387648) (lf 3959775243) (lf 3959775243)) (node (lf 51132458688525) (lf 8265123215508996046876) (lf 51132458688525) (lf 51132458688525)) (node (lf 1876137) (lf 860277698713649172) (lf 1876137) (lf 1876137))) (node (node (lf 14295408787) (lf 3375481) (lf 8707691955289546227748) (lf 14295408787)) (node (lf 16443187379) (lf 783709901133381648) (lf 16443187379) (lf 16443187379)) (node (lf 102158438002440724053245970) (lf 9298023799943902789678) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712114419) (lf 122607894986800) (lf 16712114419) (lf 16712114419))) (node (node (lf 15944730714125) (lf 783715955561054232) (lf 12348489776) (lf 15944730714125)) (node (lf 16711622809) (lf 1135012667535654928) (lf 16711622809) (lf 16711622809)) (node (lf 138003542139091) (lf 8043708263219759530048) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067245805) (lf 14094426194) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 13221798021) (lf 3391773) (lf 9002749775282748817420) (lf 13221798021)) (node (lf 10773348921001831055364) (lf 981891932828155950) (lf 8707809069770579001418) (lf 10773348921001831055364)) (node (lf 118210990497927) (lf 8265096191712208519192) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876163) (lf 105015709261880) (lf 1876163) (lf 1876163))) (node (node (lf 1171471) (lf 3457353) (lf 93468420816916) (lf 1171471)) (node (lf 7315218445) (lf 113260637044812) (lf 7315218445) (lf 7315218445)) (node (lf 1695823) (lf 9297978760649094119464) (lf 1695823) (lf 1695823)) (node (lf 16846250187) (lf 9932890132) (lf 16846250187) (lf 16846250187))) (node (node (lf 10268893331) (lf 3441023) (lf 765703199339659302) (lf 10268893331)) (node (lf 16443023509) (lf 900805692213133328) (lf 16443023509) (lf 16443023509)) (node (lf 51132995625029) (lf 8265105211006091182126) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986667575) (lf 1004413779524010034) (lf 7986667575) (lf 7986667575))) (node (node (lf 121506840682645) (lf 1008913529116033048) (lf 1098989367538040880) (lf 121506840682645)) (node (lf 9224227823600260169882) (lf 1117005965339246608) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51133398294605) (lf 1117002666804346952) (lf 51133398294605) (lf 51133398294605)) (node (lf 1056863) (lf 1062970465587028060) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13356032135) (lf 3211559) (lf 801717702841729036) (lf 13356032135)) (node (lf 96218610196615) (lf 1008906383028650038) (lf 134155183489116) (lf 96218610196615)) (node (lf 110514274869385) (lf 7600842270470639566876) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693605) (lf 12818907144) (lf 7315693605) (lf 7315693605))) (node (node (lf 82208726765350394861289480) (lf 3277139) (lf 115458653700116) (lf 82208726765350394861289480)) (node (lf 131403384938639) (lf 981897979403911246) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405532717199) (lf 981877083783921704) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943791) (lf 11006631972) (lf 16040943791) (lf 16040943791))) (node (node (lf 10330428900450345598996) (lf 92369915805712) (lf 9002839861568947552294) (lf 10330428900450345598996)) (node (lf 7010591510958326464662) (lf 819750793317302288) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470319253) (lf 981884780365316150) (lf 134704470319253) (lf 134704470319253)) (node (lf 1693423836756623416) (lf 990896933730746424) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 188431) (lf 89620667269148) (lf 7674728341350577111096) (lf 188431)) (node (lf 516143) (lf 7822122132363240767512) (lf 516143) (lf 516143)) (node (lf 105181121531399715726983244) (lf 9150593976835685220424) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2023663) (lf 90169080578056) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 1138823) (lf 2105569) (lf 8707691939896383438856) (lf 1138823)) (node (lf 2214830097) (lf 900812295390167080) (lf 7748542345840383574084) (lf 2214830097)) (node (lf 1663171) (lf 7379517368183718068248) (lf 1663171) (lf 1663171)) (node (lf 778327) (lf 1135030259721961548) (lf 778327) (lf 778327))) (node (node (lf 900812294652502150) (lf 3522871) (lf 9002893890470824935436) (lf 900812294652502150)) (node (lf 10920724719606218145800) (lf 900825489529700416) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 981897982089117834) (lf 7896134290838605381660) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911047) (lf 1004417075508805644) (lf 16040911047) (lf 16040911047))) (node (node (lf 1220629) (lf 3514795) (lf 828752495148138532) (lf 1220629)) (node (lf 11289920813158002606098) (lf 1008926176385433690) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12396644407632368042000) (lf 7084387489496965791790) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16443662515) (lf 1004400584847409194) (lf 16443662515) (lf 16443662515))) (node (node (lf 6107389979) (lf 117658683621392) (lf 114360618450986) (lf 6107389979)) (node (lf 16711622839) (lf 927843783054671888) (lf 16711622839) (lf 16711622839)) (node (lf 999917328870719638) (lf 8043681241621995257920) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846250171) (lf 945866978798223434) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2483200005) (lf 3440913) (lf 7231790286609372577804) (lf 2483200005)) (node (lf 1335331) (lf 864786796906020910) (lf 114362497499206) (lf 1335331)) (node (lf 1026937276495052932) (lf 954846689524023320) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1013431976714698912) (lf 8265105231896812109908) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1155085) (lf 3178821) (lf 129751768203276) (lf 1155085)) (node (lf 129204361715851) (lf 1135014321366990912) (lf 129204361715851) (lf 129204361715851)) (node (lf 44535388872717) (lf 7084333443002902364200) (lf 44535388872717) (lf 44535388872717)) (node (lf 16711753897) (lf 105013292957716) (lf 16711753897) (lf 16711753897))) (node (node (lf 10268876933) (lf 3506553) (lf 8707745998485074772004) (lf 10268876933)) (node (lf 12013838485) (lf 900803493189845008) (lf 12013838485) (lf 12013838485)) (node (lf 118211795902611) (lf 9150485876150976970798) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104933028053) (lf 122608834625584) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10478164982626875818004) (lf 878304192119652376) (lf 909834881834975280) (lf 10478164982626875818004)) (node (lf 9150449853405433495704) (lf 981894675969933328) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 138003407855819) (lf 7896161332227578953792) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224719085) (lf 1062972121699680338) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 2617319431) (lf 3522845) (lf 91268860657676) (lf 2617319431)) (node (lf 1368103) (lf 1116999921649516590) (lf 134153975529546) (lf 1368103)) (node (lf 7896134315035445444742) (lf 8265105198911463276568) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892547) (lf 129755190755423) (lf 1892547) (lf 1892547))) (node (node (lf 3154239495) (lf 3342667) (lf 1062930883168043028) (lf 3154239495)) (node (lf 7315169293) (lf 117660831105100) (lf 7315169293) (lf 7315169293)) (node (lf 61028197556295) (lf 7600923341861002149928) (lf 61028197556295) (lf 61028197556295)) (node (lf 1941613) (lf 1062972117538930708) (lf 1941613) (lf 1941613))) (node (node (lf 12282159251) (lf 10939293712) (lf 8707628905994274553894) (lf 12282159251)) (node (lf 31339772796951) (lf 1116978477548142608) (lf 31339772796951) (lf 31339772796951)) (node (lf 46734814781461) (lf 9298276001523035996206) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130743) (lf 14966734898) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537312397) (lf 756694358065217564) (lf 1062963868517138480) (lf 10537312397)) (node (lf 1532061) (lf 1008922871206674448) (lf 1532061) (lf 1532061)) (node (lf 51133398229021) (lf 8265069196502723313736) (lf 51133398229021) (lf 51133398229021)) (node (lf 974959) (lf 630578717843881992) (lf 974959) (lf 974959)))) (node (node (node (lf 22541666230281) (lf 3424553) (lf 936825693676109836) (lf 22541666230281)) (node (lf 6715398561535624495238) (lf 1135014320695902262) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13490495625) (lf 837755297698627612) (lf 13490495625) (lf 13490495625)) (node (lf 1941733) (lf 1062954524547579912) (lf 1941733) (lf 1941733))) (node (node (lf 82209907429036952849072136) (lf 3424599) (lf 9003001981259928535060) (lf 82209907429036952849072136)) (node (lf 1071961176664227982) (lf 1117005968225271886) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8781650092566125297806) (lf 7822347321140702724136) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1958125) (lf 1062972118612672548) (lf 1958125) (lf 1958125))) (node (node (lf 88520954912905) (lf 100066497314832) (lf 115459861659686) (lf 88520954912905)) (node (lf 9076653868811560468630) (lf 95662612267024) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704470204565) (lf 8043708257722201391158) (lf 134704470204565) (lf 134704470204565)) (node (lf 17249018101) (lf 1004417079266902084) (lf 17249018101) (lf 17249018101))) (node (node (lf 1319063) (lf 954870333855924252) (lf 8117459206319666413624) (lf 1319063)) (node (lf 1564847) (lf 6420223625954293252120) (lf 1564847) (lf 1564847)) (node (lf 139103053766869) (lf 981897974504865868) (lf 139103053766869) (lf 139103053766869)) (node (lf 1958079) (lf 91268592222216) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 8117450172732132589576) (lf 1204363)) (node (lf 4362346521) (lf 954870334661230632) (lf 9002920942854914785348) (lf 4362346521)) (node (lf 55531042086981) (lf 837753098675372056) (lf 55531042086981) (lf 55531042086981)) (node (lf 1827031) (lf 8265096221399022469198) (lf 1827031) (lf 1827031))) (node (node (lf 5033271307) (lf 3440955) (lf 7748542315054057996300) (lf 5033271307)) (node (lf 11342766217) (lf 927847087293972544) (lf 11342766217) (lf 11342766217)) (node (lf 44535388921925) (lf 9298086840443081441308) (lf 44535388921925) (lf 44535388921925)) (node (lf 15503777959) (lf 9396019212) (lf 15503777959) (lf 15503777959))) (node (node (lf 10182981044251920580612) (lf 3342691) (lf 936838887815643172) (lf 10182981044251920580612)) (node (lf 16308953267) (lf 1117015863829921888) (lf 16308953267) (lf 16308953267)) (node (lf 15101206729) (lf 7379562416274619760686) (lf 15101206729) (lf 15101206729)) (node (lf 16846315699) (lf 936842187357421610) (lf 16846315699) (lf 16846315699))) (node (node (lf 14698127515) (lf 123156241842192) (lf 134151828045866) (lf 14698127515)) (node (lf 101717107875993) (lf 900825483422728208) (lf 101717107875993) (lf 101717107875993)) (node (lf 1794139) (lf 927847081589702720) (lf 1794139) (lf 1794139)) (node (lf 68727732084845) (lf 14966931530) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 10000343173) (lf 3277077) (lf 738667307924226060) (lf 10000343173)) (node (lf 417827) (lf 95668450983982) (lf 134153707094086) (lf 417827)) (node (lf 47834057990151) (lf 1116976278525280280) (lf 47834057990151) (lf 47834057990151)) (node (lf 843877) (lf 8265123247394833252438) (lf 843877) (lf 843877))) (node (node (lf 1946263557) (lf 3293509) (lf 6125057704176870785044) (lf 1946263557)) (node (lf 1053937981793255562) (lf 954873085252239432) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 59929625468997) (lf 9150368779262130241576) (lf 59929625468997) (lf 59929625468997)) (node (lf 7315742763) (lf 882810540257738772) (lf 7315742763) (lf 7315742763))) (node (node (lf 117108525670533) (lf 3375485) (lf 8707773020082839044132) (lf 117108525670533)) (node (lf 1515669) (lf 1008889885857349648) (lf 1515669) (lf 1515669)) (node (lf 133605361377491) (lf 8043708253324154880046) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664461525) (lf 778288) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 86322065875085) (lf 89620398833688) (lf 1062957271447273520) (lf 86322065875085)) (node (lf 11585104751532957909034) (lf 116553870311440) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9224371956933029675162) (lf 8265123235300205346880) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664527069) (lf 14967079004) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 9597689991) (lf 3490079) (lf 7231889365801174908940) (lf 9597689991)) (node (lf 56628540153895) (lf 864791194952532022) (lf 115462680232016) (lf 56628540153895)) (node (lf 1646665) (lf 9150593950447406153752) (lf 1646665) (lf 1646665)) (node (lf 1925283) (lf 860285394489851912) (lf 1925283) (lf 1925283))) (node (node (lf 11745222791) (lf 3359055) (lf 7453367392674450538516) (lf 11745222791)) (node (lf 26941189349415) (lf 123158389325900) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644900102929465358) (lf 9298023796645367906344) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 138554371817700) (lf 105014366699556) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 14429905047) (lf 105564055560256) (lf 936839987327270950) (lf 14429905047)) (node (lf 65424633258007) (lf 864783491727163408) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327672045589) (lf 864791189114060854) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577781943) (lf 909832140437930040) (lf 16577781943) (lf 16577781943))) (node (node (lf 8117288054694580748428) (lf 819744752848519196) (lf 14764703792) (lf 8117288054694580748428)) (node (lf 2072769) (lf 1008926169741606928) (lf 2072769) (lf 2072769)) (node (lf 53332555767837) (lf 8043735289215570313288) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105595) (lf 666607514862911496) (lf 2105595) (lf 2105595)))) (node (node (node (lf 79790579942186610048679940) (lf 3359023) (lf 1098955282677366796) (lf 79790579942186610048679940)) (node (lf 8486322024707295297670) (lf 102265520750650) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50033081294923) (lf 7822320292945868685340) (lf 50033081294923) (lf 50033081294923)) (node (lf 16443613413) (lf 765688908842614796) (lf 16443613413) (lf 16443613413))) (node (node (lf 5570207763) (lf 3391835) (lf 7674593222366639472676) (lf 5570207763)) (node (lf 3288719377) (lf 963886881576763476) (lf 3288719377) (lf 3288719377)) (node (lf 44535523156041) (lf 9150539916047970631720) (lf 44535523156041) (lf 44535523156041)) (node (lf 1941713) (lf 1004396186532397094) (lf 1941713) (lf 1941713))) (node (node (lf 720660063086346376) (lf 102259078152208) (lf 828755793683021866) (lf 720660063086346376)) (node (lf 66524816023607) (lf 981880382318559248) (lf 66524816023607) (lf 66524816023607)) (node (lf 1098995421161226388) (lf 8265105215404137693238) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056315) (lf 14966882372) (lf 2056315) (lf 2056315))) (node (node (lf 1269911) (lf 1008895937198424092) (lf 7748569360841078079544) (lf 1269911)) (node (lf 11806492703664705568800) (lf 756688305382555672) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 123709890928797) (lf 963886874261880908) (lf 123709890928797) (lf 123709890928797)) (node (lf 8658067553) (lf 93467615510536) (lf 8658067553) (lf 8658067553)))))) (node (node (node (node (node (lf 155655) (lf 17249050873) (lf 936823494652854280) (lf 155655)) (node (lf 1564823) (lf 1135014318951071772) (lf 120958627840056) (lf 1564823)) (node (lf 1597507) (lf 7084333434206809341976) (lf 1597507) (lf 1597507)) (node (lf 9298167940976811344028) (lf 981902372551442508) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 92919001325701) (lf 3162419) (lf 7305793435686459179020) (lf 92919001325701)) (node (lf 31339370061863) (lf 981886984287633466) (lf 31339370061863) (lf 31339370061863)) (node (lf 99740291233316286277107722) (lf 954848888547278876) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7449927719) (lf 860288693293219852) (lf 7449927719) (lf 7449927719))) (node (node (lf 14161191059) (lf 3277149) (lf 6789167521225479897124) (lf 14161191059)) (node (lf 3288670225) (lf 1135023667417153620) (lf 3288670225) (lf 3288670225)) (node (lf 53331750412305) (lf 9150593959243499175976) (lf 53331750412305) (lf 53331750412305)) (node (lf 7852679251) (lf 12819152934) (lf 7852679251) (lf 7852679251))) (node (node (lf 1269787) (lf 109964249595920) (lf 1098971775351783466) (lf 1269787)) (node (lf 66524816023593) (lf 864791188308672528) (lf 66524816023593) (lf 66524816023593)) (node (lf 12618104422856248573974) (lf 1008908577555447866) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599027) (lf 1004418178912763974) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 7158066364012550996100) (lf 3326211) (lf 115457848393736) (lf 7158066364012550996100)) (node (lf 10805813401) (lf 1008898686447255592) (lf 9002956971651933814852) (lf 10805813401)) (node (lf 97926681115943859833552900) (lf 9150449835259330035736) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 12986944728738600452128) (lf 8265123242996786741326) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 10403029131) (lf 3375425) (lf 7748569336651822268428) (lf 10403029131)) (node (lf 1400875) (lf 981890282822516800) (lf 1400875) (lf 1400875)) (node (lf 59928551710789) (lf 8043744272225569259548) (lf 59928551710789) (lf 59928551710789)) (node (lf 15503794345) (lf 1062972117002059788) (lf 15503794345) (lf 15503794345))) (node (node (lf 117108257235091) (lf 3309941) (lf 97867541135396) (lf 117108257235091)) (node (lf 1515699) (lf 1135043458626453624) (lf 1515699) (lf 1515699)) (node (lf 47834460741651) (lf 8043645202929371578414) (lf 47834460741651) (lf 47834460741651)) (node (lf 68727597867093) (lf 1098983323848310826) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14698373275) (lf 138551552344080) (lf 891813885987192880) (lf 14698373275)) (node (lf 16711688377) (lf 981890277923356688) (lf 16711688377) (lf 16711688377)) (node (lf 104576584825608357357895706) (lf 1135012667535753280) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020102025499227619420) (lf 1099000918181838922) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 13221601413) (lf 3424537) (lf 7674584201973245181964) (lf 13221601413)) (node (lf 1351717) (lf 954870335063883822) (lf 8707800062571324244042) (lf 1351717)) (node (lf 127007486189767) (lf 9150512885654113337368) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892581) (lf 9150593986731289870426) (lf 1892581) (lf 1892581))) (node (node (lf 10470137994) (lf 3260743) (lf 6789149498030877360148) (lf 10470137994)) (node (lf 7315267627) (lf 1117002671837872200) (lf 7315267627) (lf 7315267627)) (node (lf 100344237589254090412032012) (lf 7822239234749645635624) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726059) (lf 909808494965243924) (lf 15906726059) (lf 15906726059))) (node (node (lf 3691192343) (lf 3359103) (lf 129753378816036) (lf 3691192343)) (node (lf 1351829) (lf 819740897712504848) (lf 1351829) (lf 1351829)) (node (lf 8929206032956583854226) (lf 8265096203806836424750) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121147495) (lf 860288695843356722) (lf 8121147495) (lf 8121147495))) (node (node (lf 14832345243) (lf 963859940656201752) (lf 13556596784) (lf 14832345243)) (node (lf 12550758555) (lf 963883575726948368) (lf 12550758555) (lf 12550758555)) (node (lf 53332555817037) (lf 954873077803089992) (lf 53332555817037) (lf 53332555817037)) (node (lf 1056891) (lf 16376127604) (lf 1056891) (lf 1056891)))) (node (node (node (lf 13355835527) (lf 3309861) (lf 8117333081340843999244) (lf 13355835527)) (node (lf 88859811084653856798556166) (lf 963877534855512118) (lf 134154512400466) (lf 88859811084653856798556166)) (node (lf 1477224663142154248) (lf 6715398554930970476572) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1876069) (lf 909801897895477256) (lf 1876069) (lf 1876069))) (node (node (lf 44531361882121) (lf 3211601) (lf 8117477200926966628372) (lf 44531361882121)) (node (lf 96218744414351) (lf 954876383787122766) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912858267791) (lf 927833887450169384) (lf 114912858267791) (lf 114912858267791)) (node (lf 1958095) (lf 1004413778584485924) (lf 1958095) (lf 1958095))) (node (node (lf 31337759285257) (lf 107212584452112) (lf 1098969576328527910) (lf 31337759285257)) (node (lf 101717107859607) (lf 1008898681950502928) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330785941) (lf 900819986133090358) (lf 121510330785941) (lf 121510330785941)) (node (lf 13872528070710259515448) (lf 12348809272) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 221207) (lf 878307490923020316) (lf 1099008059235991600) (lf 221207)) (node (lf 532543) (lf 1135043453861691408) (lf 532543) (lf 532543)) (node (lf 51132995575837) (lf 8265105225299742343240) (lf 51132995575837) (lf 51132995575837)) (node (lf 2056439) (lf 6272631650169745866760) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 1204357) (lf 2105593) (lf 1098953083654111240) (lf 1204357)) (node (lf 8191210140627507527822) (lf 837761900606865448) (lf 108864805060676) (lf 8191210140627507527822)) (node (lf 680003) (lf 8264925054926368129048) (lf 680003) (lf 680003)) (node (lf 1826911) (lf 1117012562409111628) (lf 1826911) (lf 1826911))) (node (node (lf 900803497552822404) (lf 3359031) (lf 107761535320076) (lf 900803497552822404)) (node (lf 26940786647049) (lf 1116994973108994106) (lf 26940786647049) (lf 26940786647049)) (node (lf 129206509461643) (lf 1116978477548535836) (lf 129206509461643) (lf 129206509461643)) (node (lf 2023655) (lf 909804096918732812) (lf 2023655) (lf 2023655))) (node (node (lf 14161240211) (lf 3440993) (lf 93469494558756) (lf 14161240211)) (node (lf 32439284424723) (lf 1117010368419266646) (lf 32439284424723) (lf 32439284424723)) (node (lf 53331750363153) (lf 7822239238048180518958) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577896691) (lf 105014769352746) (lf 16577896691) (lf 16577896691))) (node (node (lf 3959644179) (lf 113262784528400) (lf 101166478721066) (lf 3959644179)) (node (lf 12953526455) (lf 1116992771199516688) (lf 12953526455) (lf 12953526455)) (node (lf 135804116164759) (lf 7600959383852160712768) (lf 135804116164759) (lf 135804116164759)) (node (lf 16846315739) (lf 990900782491205702) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 4630585349) (lf 3293449) (lf 134149546344456) (lf 4630585349)) (node (lf 15100813465) (lf 819750800632234030) (lf 8707854102468317904964) (lf 15100813465)) (node (lf 954873085387358340) (lf 7896107267041817853976) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 141302345474257) (lf 9298167932724164952142) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 13624270987) (lf 3506497) (lf 9002947933666353479692) (lf 13624270987)) (node (lf 7181131819) (lf 1116998271643877440) (lf 7181131819) (lf 7181131819)) (node (lf 59928551710733) (lf 9298140883638609985564) (lf 59928551710733) (lf 59928551710733)) (node (lf 2040009) (lf 738671709124853780) (lf 2040009) (lf 2040009))) (node (node (lf 86321931657349) (lf 3408249) (lf 9002839860469435924516) (lf 86321931657349)) (node (lf 1466533) (lf 819738698689216528) (lf 1466533) (lf 1466533)) (node (lf 102158438020455122562727954) (lf 900815588086579246) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104664576213) (lf 107764957872176) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 18143888187405) (lf 878297595049787416) (lf 990893079265738800) (lf 18143888187405)) (node (lf 106115288604825) (lf 109956263641104) (lf 106115288604825) (lf 106115288604825)) (node (lf 121510733439131) (lf 8265069192104676802624) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067180253) (lf 14093639762) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 7231862348606289805445) (lf 3440925) (lf 6272640659568023879692) (lf 7231862348606289805445)) (node (lf 11342749829) (lf 1008901984982138926) (lf 9002956974950468698186) (lf 11342749829)) (node (lf 127008023109831) (lf 9150539907251877609496) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876131) (lf 107764958093380) (lf 1876131) (lf 1876131))) (node (node (lf 3154255887) (lf 3162443) (lf 882786895388868628) (lf 3154255887)) (node (lf 3288637453) (lf 113262784528460) (lf 3288637453) (lf 3288637453)) (node (lf 44535523139655) (lf 7084387486198430908456) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846250155) (lf 14966489108) (lf 16846250155) (lf 16846250155))) (node (node (lf 10268893319) (lf 3473791) (lf 6567806593440074252326) (lf 10268893319)) (node (lf 1098979476094877844) (lf 85767007469584) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 64327672045651) (lf 8265123225404600696878) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130803) (lf 1004417078058942514) (lf 16712130803) (lf 16712130803))) (node (node (lf 10805813389) (lf 1116999920173121560) (lf 945870276460675120) (lf 10805813389)) (node (lf 1581243) (lf 1135020364117164048) (lf 1581243) (lf 1581243)) (node (lf 68725718605909) (lf 7822347338732888768584) (lf 68725718605909) (lf 68725718605909)) (node (lf 1007735) (lf 1099008066416705644) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1122313) (lf 3309863) (lf 828739301008605196) (lf 1122313)) (node (lf 100616656707719) (lf 1008913531129298998) (lf 134156257230956) (lf 100616656707719)) (node (lf 14027399367) (lf 7822203199355556839452) (lf 14027399367) (lf 14027399367)) (node (lf 7852564549) (lf 9127583752) (lf 7852564549) (lf 7852564549))) (node (node (lf 82209907356971112272592904) (lf 3424597) (lf 120956211920916) (lf 82209907356971112272592904)) (node (lf 855780147877691534) (lf 981897981551394894) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 131405532684431) (lf 1008898681950797864) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911055) (lf 14966620196) (lf 16040911055) (lf 16040911055))) (node (node (lf 10330428900450345598984) (lf 107213658325008) (lf 107763280150566) (lf 10330428900450345598984)) (node (lf 9076653869361651925158) (lf 837765192095219728) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134705007206597) (lf 1008906378532192310) (lf 134705007206597) (lf 134705007206597)) (node (lf 1693423836756607032) (lf 1062954527768805432) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 778263) (lf 107212853313564) (lf 107764488110136) (lf 778263)) (node (lf 1581247) (lf 8043483061248158040088) (lf 1581247) (lf 1581247)) (node (lf 123709890978005) (lf 9298167929425630068808) (lf 123709890978005) (lf 123709890978005)) (node (lf 2023647) (lf 8117306057544056471560) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 1204359) (lf 2105537) (lf 7453367386077380771848) (lf 1204359)) (node (lf 4362346525) (lf 900827139132686376) (lf 111063828348996) (lf 4362346525)) (node (lf 1728707) (lf 819738700165857304) (lf 1728707) (lf 1728707)) (node (lf 778319) (lf 1135043453861691468) (lf 778319) (lf 778319))) (node (node (lf 900812294652502148) (lf 3178809) (lf 108861046964236) (lf 900812294652502148)) (node (lf 11342766245) (lf 900827140743299136) (lf 11342766245) (lf 11342766245)) (node (lf 1053955576127045770) (lf 8043708243428550230044) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040911015) (lf 945860934504169484) (lf 16040911015) (lf 16040911015))) (node (node (lf 46731190542357) (lf 3539297) (lf 882795691481890852) (lf 46731190542357)) (node (lf 11289920815357025861650) (lf 1117012567442522202) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 123709085573321) (lf 7600896323561772761134) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577880275) (lf 860288695306485802) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537361555) (lf 117660831105040) (lf 8707800044979138199594) (lf 10537361555)) (node (lf 106115288719529) (lf 1008908577555300368) (lf 106115288719529) (lf 106115288719529)) (node (lf 1108007568553951382) (lf 8265042170506912530496) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846119099) (lf 1004418179181199434) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 4630683653) (lf 3457297) (lf 81373255860236) (lf 4630683653)) (node (lf 303139) (lf 878307492130979886) (lf 115462009143366) (lf 303139)) (node (lf 1630279) (lf 963853888912982040) (lf 1630279) (lf 1630279)) (node (lf 1153045214564941984) (lf 9150548947436481200212) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 1946296333) (lf 3195205) (lf 134149814779916) (lf 1946296333)) (node (lf 129205167022219) (lf 109962102145096) (lf 129205167022219) (lf 129205167022219)) (node (lf 59929625501773) (lf 7379481348182792060968) (lf 59929625501773) (lf 59929625501773)) (node (lf 1117019166727536808) (lf 860285395295158292) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 117108257235077) (lf 3539321) (lf 108862657576996) (lf 117108257235077)) (node (lf 16443138213) (lf 83567984181264) (lf 16443138213) (lf 16443138213)) (node (lf 133605361361107) (lf 954858784151928878) (lf 133605361361107) (lf 133605361361107)) (node (lf 16980582645) (lf 114355585286192) (lf 16980582645) (lf 16980582645))) (node (node (lf 10478164982626875817996) (lf 878307490654584856) (lf 936856480001851440) (lf 10478164982626875817996)) (node (lf 1531963) (lf 1008916274136809488) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 9150539929242110165056) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224719069) (lf 1098993770618060882) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 4764803079) (lf 3359007) (lf 765688905688498188) (lf 4764803079)) (node (lf 30239724216359) (lf 1135002774548742190) (lf 8707854105766852788298) (lf 30239724216359)) (node (lf 8486430125394151096454) (lf 9150548914451132366872) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892515) (lf 860264503768612872) (lf 1892515) (lf 1892515))) (node (node (lf 5301985295) (lf 3375437) (lf 1098959680723877908) (lf 5301985295)) (node (lf 1351106279309082636) (lf 119857706909772) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 43435743043599) (lf 7822284270745919422504) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389501005) (lf 1004393987374891044) (lf 8389501005) (lf 8389501005))) (node (node (lf 14429642899) (lf 89620667195420) (lf 801731996492890150) (lf 14429642899)) (node (lf 31339772698647) (lf 783718697226534928) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135158293) (lf 7084387493895012302902) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880279) (lf 990896933328093234) (lf 16577880279) (lf 16577880279))) (node (node (lf 121506572181645) (lf 878294296783290396) (lf 1098992666072973360) (lf 121506572181645)) (node (lf 2072763) (lf 1135023662652096528) (lf 2072763) (lf 2072763)) (node (lf 68725718605853) (lf 9150512912042392404040) (lf 68725718605853) (lf 68725718605853)) (node (lf 974943) (lf 6789032397843495747592) (lf 974943) (lf 974943)))) (node (node (node (lf 40133852274697) (lf 3375405) (lf 9395634188) (lf 40133852274697)) (node (lf 8486322024707362447522) (lf 864793393975787578) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14027399305) (lf 864776895462899740) (lf 14027399305) (lf 14027399305)) (node (lf 2007269) (lf 860268902083624972) (lf 2007269) (lf 2007269))) (node (node (lf 82209907429036952849055752) (lf 3490135) (lf 6272640672762163413028) (lf 82209907429036952849055752)) (node (lf 8781505959233624260750) (lf 1117005970372755534) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781650092566125265038) (lf 8043708250025619996712) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040960209) (lf 1098983323445657636) (lf 16040960209) (lf 16040960209))) (node (node (lf 101715094446217) (lf 107214597963792) (lf 129753513033766) (lf 101715094446217)) (node (lf 1515577) (lf 927837185984806928) (lf 1515577) (lf 1515577)) (node (lf 1098999269653364932) (lf 8265069186607118663734) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712114361) (lf 945863680263340100) (lf 16712114361) (lf 16712114361))) (node (node (lf 1319055) (lf 963877533110681628) (lf 7674755362948341383224) (lf 1319055)) (node (lf 1581121) (lf 6715371531134182948888) (lf 1581121) (lf 1581121)) (node (lf 121510733455517) (lf 1008919572671742028) (lf 121510733455517) (lf 121510733455517)) (node (lf 9445859000902036996286) (lf 8117315064743311228936) (lf 9445859000902036996286) (lf 9445859000902036996286))))) (node (node (node (node (lf 1335435) (lf 3219847) (lf 7674737322161552801800) (lf 1335435)) (node (lf 6509830169) (lf 963862690173468712) (lf 114362363281476) (lf 6509830169)) (node (lf 97926681115943860034904130) (lf 7822257240352062128152) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1827023) (lf 8043744299713359953998) (lf 1827023) (lf 1827023))) (node (node (lf 2885804043) (lf 3473723) (lf 111060070252556) (lf 2885804043)) (node (lf 12416524453) (lf 927848738507571264) (lf 12416524453) (lf 12416524453)) (node (lf 51132727140427) (lf 7896161312436369653788) (lf 51132727140427) (lf 51132727140427)) (node (lf 2040039) (lf 14966423564) (lf 2040039) (lf 2040039))) (node (node (lf 10182981046450943836164) (lf 3285391) (lf 11006246948) (lf 10182981046450943836164)) (node (lf 16308986035) (lf 1117015865977405536) (lf 16308986035) (lf 16308986035)) (node (lf 123159329751240) (lf 864786791067549742) (lf 123159329751240) (lf 123159329751240)) (node (lf 16309182643) (lf 1004418177033715754) (lf 16309182643) (lf 16309182643))) (node (node (lf 12550627475) (lf 123158389325840) (lf 882803388063301680) (lf 12550627475)) (node (lf 136901614297257) (lf 105558217064464) (lf 136901614297257) (lf 136901614297257)) (node (lf 51133398278219) (lf 954868679756578880) (lf 51133398278219) (lf 51133398278219)) (node (lf 70926889558125) (lf 990902975072010314) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 11074084997) (lf 3293461) (lf 6789140486433576091660) (lf 11074084997)) (node (lf 1351843) (lf 107214061273134) (lf 9003002008747719229510) (lf 1351843)) (node (lf 98531217821735768226848834) (lf 1134990677303197720) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 942181) (lf 9150566962934502342742) (lf 942181) (lf 942181))) (node (node (lf 5167620109) (lf 3342661) (lf 738671705970737172) (lf 5167620109)) (node (lf 1053944578863022218) (lf 963880284506996808) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51132458639373) (lf 9297942731852075089960) (lf 51132458639373) (lf 51132458639373)) (node (lf 7181262891) (lf 882786897200971796) (lf 7181262891) (lf 7181262891))) (node (node (lf 14295474325) (lf 3391869) (lf 114360215797796) (lf 14295474325)) (node (lf 2007225) (lf 1116976278524854288) (lf 2007225) (lf 2007225)) (node (lf 120410953375891) (lf 8265069182209072152622) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980549845) (lf 1826864) (lf 16980549845) (lf 16980549845))) (node (node (lf 10537361557) (lf 107212584878104) (lf 1098986069003108400) (lf 10537361557)) (node (lf 11585104751532957909018) (lf 119852807847952) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9224371956933029609626) (lf 9150593972437638709312) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980549869) (lf 15839256684) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 10134560903) (lf 3522847) (lf 7305676342096147333132) (lf 10134560903)) (node (lf 56628540203047) (lf 878307492667850806) (lf 9002956978249003581520) (lf 56628540203047)) (node (lf 44535120453701) (lf 9298167903037351002136) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990851) (lf 882810539452432392) (lf 1990851) (lf 1990851))) (node (node (lf 13892706439) (lf 3408207) (lf 107762072190996) (lf 13892706439)) (node (lf 91276186993368266130636814) (lf 136352529055820) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100949364644900102929432590) (lf 900812289551695912) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 1004400584444756004) (lf 1957999) (lf 1957999))) (node (node (lf 7896026202252887867526) (lf 117660831105059) (lf 945847186716229670) (lf 7896026202252887867526)) (node (lf 65424633159703) (lf 900812289282998288) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135043605) (lf 7822284278442500816950) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577650871) (lf 1004413779926663224) (lf 16577650871) (lf 16577650871))) (node (node (lf 270363) (lf 878301993364799516) (lf 15838576688) (lf 270363)) (node (lf 16980123805) (lf 1117012562409111568) (lf 16980123805) (lf 16980123805)) (node (lf 68725987057741) (lf 8265096218100487585864) (lf 68725987057741) (lf 68725987057741)) (node (lf 2105591) (lf 7231790284410349322248) (lf 2105591) (lf 2105591)))) (node (node (node (lf 79791760605864921497911300) (lf 3408175) (lf 97865930522636) (lf 79791760605864921497911300)) (node (lf 1384489) (lf 107214866579514) (lf 1384489) (lf 1384489)) (node (lf 58829979623499) (lf 7896107269240841109532) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906676933) (lf 1004396184787566604) (lf 15906676933) (lf 15906676933))) (node (node (lf 5570453523) (lf 3440987) (lf 91270471270436) (lf 5570453523)) (node (lf 35737416622121) (lf 981901280086278228) (lf 35737416622121) (lf 35737416622121)) (node (lf 53331750412365) (lf 9298113868637915480104) (lf 53331750412365) (lf 53331750412365)) (node (lf 2105553) (lf 882796792805621798) (lf 2105553) (lf 2105553))) (node (node (lf 828750302635278484) (lf 107214866432016) (lf 882798990016774186) (lf 828750302635278484)) (node (lf 31339772715033) (lf 1008901980485435408) (lf 31339772715033) (lf 31339772715033)) (node (lf 9003002017000365523092) (lf 8265123229802647207990) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389615723) (lf 990899676537126980) (lf 8389615723) (lf 8389615723))) (node (node (lf 1269903) (lf 1008913529384468508) (lf 114361557975096) (lf 1269903)) (node (lf 11806492703664705503264) (lf 7822176175558769311768) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 139103322218653) (lf 981901273039798348) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067521) (lf 8707628889501600137224) (lf 8658067521) (lf 8658067521)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 2105597) (lf 9127198728) (lf 77978150488493595035746308)) (node (lf 1826967) (lf 783718705078321192) (lf 129754720993336) (lf 1826967)) (node (lf 565315) (lf 783709903146827800) (lf 565315) (lf 565315)) (node (lf 1135030266232520860) (lf 1008923970718318668) (lf 1135030266232520860) (lf 1135030266232520860))) (node (node (lf 110511187370117) (lf 3195187) (lf 7453367388276404027404) (lf 110511187370117)) (node (lf 26940786663433) (lf 981891933633462330) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291233317385788735498) (lf 963856087936237596) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986798631) (lf 882810539720867852) (lf 7986798631) (lf 7986798631))) (node (node (lf 12013723795) (lf 3318163) (lf 7231889378995314442276) (lf 12013723795)) (node (lf 4362477585) (lf 981902379597906006) (lf 4362477585) (lf 4362477585)) (node (lf 53331750395977) (lf 9298275998224501112872) (lf 53331750395977) (lf 53331750395977)) (node (lf 7852679219) (lf 11140849702) (lf 7852679219) (lf 7852679219))) (node (node (lf 1946378259) (lf 10939367440) (lf 6789203553321033809962) (lf 1946378259)) (node (lf 66524816023577) (lf 900819985864507408) (lf 66524816023577) (lf 66524816023577)) (node (lf 103367511432038389123694614) (lf 8265069188806141919290) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980599019) (lf 13289119814) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1089541) (lf 3350935) (lf 8117513223126915891208) (lf 1089541)) (node (lf 12953329821) (lf 1116999921246863400) (lf 120959433146436) (lf 12953329821)) (node (lf 117111478853765) (lf 900803493458673688) (lf 117111478853765) (lf 117111478853765)) (node (lf 12987084341976450695200) (lf 9150566958536455831630) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 11476770955) (lf 3408193) (lf 114358605185036) (lf 11476770955)) (node (lf 3959808043) (lf 981891934036115520) (lf 3959808043) (lf 3959808043)) (node (lf 42336231399437) (lf 8265105201110486532124) (lf 42336231399437) (lf 42336231399437)) (node (lf 2040037) (lf 1098983321835044876) (lf 2040037) (lf 2040037))) (node (node (lf 10537312403) (lf 3342709) (lf 7674674287159932289060) (lf 10537312403)) (node (lf 12416606373) (lf 702645106632753168) (lf 12416606373) (lf 12416606373)) (node (lf 50033618214931) (lf 8265006131814288850990) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724918087124272316500) (lf 122607492284464) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 8043618171440365453450) (lf 878287699444989976) (lf 909828284765110320) (lf 8043618171440365453450)) (node (lf 12416524441) (lf 1008911876090232848) (lf 12416524441) (lf 12416524441)) (node (lf 104576584825607806998102042) (lf 7822347334334842257472) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14020102025499227553884) (lf 14966980688) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 11074183301) (lf 3490073) (lf 90169349013516) (lf 11074183301)) (node (lf 2751766533) (lf 963865988708352046) (lf 115462277578826) (lf 2751766533)) (node (lf 113812943986823) (lf 9298086838244058185752) (lf 113812943986823) (lf 113812943986823)) (node (lf 1925349) (lf 9298167939321234718810) (lf 1925349) (lf 1925349))) (node (node (lf 85771370446980) (lf 3293511) (lf 91269397528596) (lf 85771370446980)) (node (lf 2885984269) (lf 1135017068199903304) (lf 2885984269) (lf 2885984269)) (node (lf 100344827939109294114947084) (lf 8264961092519480180776) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943819) (lf 945837291984273428) (lf 16040943819) (lf 16040943819))) (node (node (lf 5838675991) (lf 3383707) (lf 134151425392676) (lf 5838675991)) (node (lf 2007205) (lf 837755296490422288) (lf 2007205) (lf 2007205)) (node (lf 8929206034056095482002) (lf 9150539919346505515054) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147479) (lf 1004411580500721714) (lf 8121147479) (lf 8121147479))) (node (node (lf 88521223348365) (lf 963877532842246168) (lf 990902974870536240) (lf 88521223348365)) (node (lf 16845856939) (lf 981897974504865808) (lf 16845856939) (lf 16845856939)) (node (lf 68725987057755) (lf 981894675969966152) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056887) (lf 16375513183) (lf 1056887) (lf 1056887)))) (node (node (node (lf 11208417415) (lf 3326245) (lf 8707628891700623392780) (lf 11208417415)) (node (lf 88859811120682653817520134) (lf 981884785264377910) (lf 9003002015344788996178) (lf 88859811120682653817520134)) (node (lf 114912455614661) (lf 7084333436405832597532) (lf 114912455614661) (lf 114912455614661)) (node (lf 7852630117) (lf 936853734980976648) (lf 7852630117) (lf 7852630117))) (node (node (lf 44533509398541) (lf 3244369) (lf 9002920916466635718676) (lf 44533509398541)) (node (lf 131403384971431) (lf 963883580894396494) (lf 131403384971431) (lf 131403384971431)) (node (lf 131405532717255) (lf 954855485617045544) (lf 131405532717255) (lf 131405532717255)) (node (lf 1958063) (lf 1004418176631062564) (lf 1958063) (lf 1958063))) (node (node (lf 84626873552489231146975240) (lf 89620666875920) (lf 7674674288259443916838) (lf 84626873552489231146975240)) (node (lf 135802102669479) (lf 1116985074618007568) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470319301) (lf 9150485880549023481910) (lf 134704470319301) (lf 134704470319301)) (node (lf 13872528070710259515448) (lf 14966784056) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 221199) (lf 900809546141335580) (lf 108863597101106) (lf 221199)) (node (lf 516155) (lf 6420169582758764707864) (lf 516155) (lf 516155)) (node (lf 68725718556701) (lf 9298122893429356281928) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056431) (lf 738665108900970504) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 1335429) (lf 17249018081) (lf 97865662087176) (lf 1335429)) (node (lf 1318945) (lf 864783498371137576) (lf 9002902928456405270596) (lf 1318945)) (node (lf 1614019) (lf 9297942723055982067736) (lf 1614019) (lf 1614019)) (node (lf 794719) (lf 1135026961187029068) (lf 794719) (lf 794719))) (node (node (lf 900812293645844612) (lf 3424567) (lf 8117450174931155845132) (lf 900812293645844612)) (node (lf 31338833158153) (lf 1135009371618508858) (lf 31338833158153) (lf 31338833158153)) (node (lf 129207314768011) (lf 1134992876326453276) (lf 129207314768011) (lf 129207314768011)) (node (lf 1892551) (lf 1004413776973873164) (lf 1892551) (lf 1892551))) (node (node (lf 14161436819) (lf 3473761) (lf 8707628904894762926116) (lf 14161436819)) (node (lf 63225878470707) (lf 1135024766928781398) (lf 63225878470707) (lf 63225878470707)) (node (lf 12396644407632502292552) (lf 8264961095818015064110) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16846332147) (lf 860285396771553322) (lf 16846332147) (lf 16846332147))) (node (node (lf 6107127827) (lf 116559171977232) (lf 8707691958588081111082) (lf 6107127827)) (node (lf 12416639145) (lf 1135007169977434128) (lf 12416639145) (lf 12416639145)) (node (lf 135804116066455) (lf 7822320312737077985344) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846315707) (lf 1062958376529264710) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 2483134469) (lf 3375377) (lf 6272559594774731063308) (lf 2483134469)) (node (lf 15101075617) (lf 837765199141748782) (lf 9003002007648207601732) (lf 15101075617)) (node (lf 1026930679425286276) (lf 9150485864056349065240) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 141302345474209) (lf 9298276019115222040654) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 11476885643) (lf 3522881) (lf 115458116829196) (lf 11476885643)) (node (lf 102816082649227) (lf 1116999922857476160) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132727140421) (lf 9298167905236374257692) (lf 51132727140421) (lf 51132727140421)) (node (lf 2039977) (lf 1004392886789505044) (lf 2039977) (lf 2039977))) (node (node (lf 10537345173) (lf 3424633) (lf 7453367401470543560740) (lf 10537345173)) (node (lf 1466517) (lf 837753097467133968) (lf 1466517) (lf 1466517)) (node (lf 120410953392339) (lf 7822320302841473335342) (lf 120410953392339) (lf 120410953392339)) (node (lf 16980549875) (lf 107758515421232) (lf 16980549875) (lf 16980549875))) (node (node (lf 10477894764999764770828) (lf 878301993096364056) (lf 1062950674377408560) (lf 10477894764999764770828)) (node (lf 136902151184553) (lf 927851479636181008) (lf 136902151184553) (lf 136902151184553)) (node (lf 138003542139083) (lf 9150512907644345892928) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599021) (lf 14966997074) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 1105927) (lf 3473693) (lf 747674507178983436) (lf 1105927)) (node (lf 15369314469) (lf 1008913530592428078) (lf 120959835799626) (lf 15369314469)) (node (lf 118211393151111) (lf 9298113859841822457880) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925351) (lf 1564767) (lf 1925351) (lf 1925351))) (node (node (lf 5301739535) (lf 3195211) (lf 9932505108) (lf 5301739535)) (node (lf 7315267621) (lf 116559171977292) (lf 7315267621) (lf 7315267621)) (node (lf 61028331806795) (lf 7379562412976084877352) (lf 61028331806795) (lf 61028331806795)) (node (lf 15772246187) (lf 990896931314827284) (lf 15772246187) (lf 15772246187))) (node (node (lf 12282175639) (lf 3506559) (lf 6789167522324991524902) (lf 12282175639)) (node (lf 1499191) (lf 954848888546885648) (lf 1499191) (lf 1499191)) (node (lf 51132995624981) (lf 9150593962542034059310) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130791) (lf 12819251250) (lf 16712130791) (lf 16712130791))) (node (node (lf 121506840682637) (lf 1134996726496591896) (lf 13959299120) (lf 121506840682637)) (node (lf 12953542813) (lf 963886874261880848) (lf 12953542813) (lf 12953542813)) (node (lf 51133398294557) (lf 7896134315027861192776) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007727) (lf 6051162634893771505672) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13745036271623) (lf 3326247) (lf 882782497342357516) (lf 13745036271623)) (node (lf 127005875314855) (lf 1116999922186387510) (lf 127005875314855) (lf 127005875314855)) (node (lf 13490512009) (lf 8264925057125391384604) (lf 13490512009) (lf 13490512009)) (node (lf 7852564517) (lf 14966390792) (lf 7852564517) (lf 7852564517))) (node (node (lf 82209907429028706310520840) (lf 3359063) (lf 129752305074196) (lf 82209907429028706310520840)) (node (lf 1071961176664260774) (lf 1008919577168183374) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8781650092566125297862) (lf 1116985074618302504) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040911023) (lf 990896932388569124) (lf 16040911023) (lf 16040911023))) (node (node (lf 84122774184073) (lf 95668450738192) (lf 108862791794726) (lf 84122774184073)) (node (lf 9076653869361651925142) (lf 864786790262095888) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510330671253) (lf 1116992771199696950) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130805) (lf 909834883244310596) (lf 16712130805) (lf 16712130805))) (node (node (lf 86441664369572614215221262) (lf 927831143905607708) (lf 8707746009480191049784) (lf 86441664369572614215221262)) (node (lf 1564859) (lf 8264843990133075312664) (lf 1564859) (lf 1564859)) (node (lf 139103322218715) (lf 954876376337989708) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023615) (lf 8707601867903835865096) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 1335431) (lf 17248821441) (lf 7748515291257270468616) (lf 1335431)) (node (lf 6509830173) (lf 107213658619944) (lf 8117477227315245695044) (lf 6509830173)) (node (lf 1613893) (lf 7822239225953552613400) (lf 1613893) (lf 1613893)) (node (lf 1843423) (lf 7896161339924160348238) (lf 1843423) (lf 1843423))) (node (node (lf 1006739467) (lf 3359035) (lf 8707754992490189996044) (lf 1006739467)) (node (lf 101716168335497) (lf 105564055633984) (lf 101716168335497) (lf 101716168335497)) (node (lf 1053962173196812426) (lf 8265069172313467502620) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577781959) (lf 1004418175020449804) (lf 16577781959) (lf 16577781959))) (node (node (lf 10182728842672787832836) (lf 3162467) (lf 891802890870849572) (lf 10182728842672787832836)) (node (lf 12550856883) (lf 1135026963804553306) (lf 12550856883) (lf 12550856883)) (node (lf 14027448521) (lf 7822257252446690033710) (lf 14027448521) (lf 14027448521)) (node (lf 16577880243) (lf 828755796300333098) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537361547) (lf 119857706909712) (lf 115460130095146) (lf 10537361547)) (node (lf 106115288719513) (lf 1116994970222805008) (lf 106115288719513) (lf 106115288719513)) (node (lf 1108007568553853078) (lf 9150485886046581620800) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9298289549712696230074) (lf 13557555274) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 4630814725) (lf 3490065) (lf 6125057699778824273932) (lf 4630814725)) (node (lf 319523) (lf 900815593925050414) (lf 120959567364166) (lf 319523)) (node (lf 47834058006599) (lf 981868287690899480) (lf 47834058006599) (lf 47834058006599)) (node (lf 9445746397716005126304) (lf 8265123246295321624660) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 42333143965709) (lf 3227973) (lf 8707854071681992327180) (lf 42333143965709)) (node (lf 837765199679471754) (lf 109964249628744) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51132727140365) (lf 783718699239850024) (lf 51132727140365) (lf 51132727140365)) (node (lf 1925227) (lf 860288693830090772) (lf 1925227) (lf 1925227))) (node (node (lf 14295441557) (lf 3187075) (lf 8707755005684329529380) (lf 14295441557)) (node (lf 16443138197) (lf 954846689523597328) (lf 16443138197) (lf 16443138197)) (node (lf 120410819158163) (lf 1116988373153185838) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712114405) (lf 115461539381296) (lf 16712114405) (lf 16712114405))) (node (node (lf 10478164980977407000588) (lf 900809545872900120) (lf 13153894448) (lf 10478164980977407000588)) (node (lf 32439015923739) (lf 1117002666804314128) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956933029675210) (lf 8043744292016778559552) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224653533) (lf 14765514844) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 2617368583) (lf 3408159) (lf 6567806579146423091212) (lf 2617368583)) (node (lf 56628003282983) (lf 1135014320159031342) (lf 9003002010946742485066) (lf 56628003282983)) (node (lf 8486466154191170060422) (lf 8265123213309972791320) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990891) (lf 1004384089891045384) (lf 1990891) (lf 1990891))) (node (node (lf 11745222795) (lf 3391821) (lf 97866467393556) (lf 11745222795)) (node (lf 1351139265060618252) (lf 119859854393420) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 61028197556239) (lf 8265006128515753967656) (lf 61028197556239) (lf 61028197556239)) (node (lf 16980484331) (lf 860280998322323492) (lf 16980484331) (lf 16980484331))) (node (node (lf 12282159239) (lf 92369916026920) (lf 828753594659766310) (lf 12282159239)) (node (lf 30239992635415) (lf 819747494782369808) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327672045637) (lf 7822257256844736544822) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880247) (lf 1062954527366152242) (lf 16577880247) (lf 16577880247))) (node (node (lf 14832345237) (lf 783715955829489692) (lf 14093533232) (lf 14832345237)) (node (lf 16980074653) (lf 981902372551442448) (lf 16980074653) (lf 16980074653)) (node (lf 53332555767885) (lf 9298086864632337252424) (lf 53332555767885) (lf 53332555767885)) (node (lf 909407) (lf 76974940848136) (lf 909407) (lf 909407)))) (node (node (node (lf 40134926016521) (lf 3391789) (lf 990868890009862156) (lf 40134926016521)) (node (lf 8486285992611741450374) (lf 878307492936286266) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 936859236700815496) (lf 900805692481929244) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1876165) (lf 860277698176778252) (lf 1876165) (lf 1876165))) (node (node (lf 1204243) (lf 3539287) (lf 747687701318516772) (lf 1204243)) (node (lf 3288719401) (lf 1135020366734786638) (lf 3288719401) (lf 3288719401)) (node (lf 8781650092016033906830) (lf 8265069178910537269288) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1958097) (lf 1099000915631702052) (lf 1958097) (lf 1958097))) (node (node (lf 101715631349897) (lf 102258473984016) (lf 134151559610406) (lf 101715631349897)) (node (lf 35737953558569) (lf 954858784151683088) (lf 35737953558569) (lf 35737953558569)) (node (lf 990909030104334484) (lf 9150512902146787754038) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17249018041) (lf 13154902084) (lf 17249018041) (lf 17249018041))) (node (node (lf 1564833) (lf 981874339434151964) (lf 111063023042616) (lf 1564833)) (node (lf 11806208975238511067168) (lf 7084306412609045069848) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 139103053766813) (lf 1117005965339246668) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105473) (lf 765686706665242632) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1597579) (lf 3260675) (lf 108860778528776) (lf 1597579)) (node (lf 4362346513) (lf 963877533915988008) (lf 8707800059272789360708) (lf 4362346513)) (node (lf 97926090784102505085681668) (lf 7379562404179991855128) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1843297) (lf 8265105228598277226574) (lf 1843297) (lf 1843297))) (node (node (lf 5033287691) (lf 3506491) (lf 8117477196528920117260) (lf 5033287691)) (node (lf 11342749833) (lf 954870336271843392) (lf 11342749833) (lf 11342749833)) (node (lf 59928820162635) (lf 8043735265026314502172) (lf 59928820162635) (lf 59928820162635)) (node (lf 1892553) (lf 990896930777956364) (lf 1892553) (lf 1892553))) (node (node (lf 10182981046451145187332) (lf 3482023) (lf 990882084149395492) (lf 10182981046451145187332)) (node (lf 102816619585683) (lf 1135030262339436640) (lf 102816619585683) (lf 102816619585683)) (node (lf 1728595) (lf 7600923345159537033262) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 12819185706) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14698111123) (lf 136350381572112) (lf 11945787440) (lf 14698111123)) (node (lf 136901614297241) (lf 927847081589604368) (lf 136901614297241) (lf 136901614297241)) (node (lf 51133398212635) (lf 981890277923455040) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727329366109) (lf 1062960575552520266) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 13221568645) (lf 3326229) (lf 7231862344203410636812) (lf 13221568645)) (node (lf 1368227) (lf 927837191689322542) (lf 7748569370736682729546) (lf 1368227)) (node (lf 98530627489893313900199942) (lf 7896134288639582126104) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 827427) (lf 9150593984532266614870) (lf 827427) (lf 827427))) (node (node (lf 85771370446980) (lf 3162439) (lf 6789140490831622602772) (lf 85771370446980)) (node (lf 8633913991695749628042) (lf 981894683016511560) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 59928551661581) (lf 7084369471799921393704) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 1004410478975811604) (lf 16040960235) (lf 16040960235))) (node (node (lf 14295408773) (lf 3416479) (lf 8707800041680603316260) (lf 14295408773)) (node (lf 12416491669) (lf 1134990677302771728) (lf 12416491669) (lf 12416491669)) (node (lf 8929206034056162730178) (lf 9150512897748741242926) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9298276040563618513108) (lf 120959097602096) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 121506572230805) (lf 927831143637172248) (lf 13288128560) (lf 121506572230805)) (node (lf 11585104751532957843482) (lf 123151745384464) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9224371956382669815962) (lf 9298167925027583557696) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980549853) (lf 15838576735) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 11208302727) (lf 3178789) (lf 7453250294686092181516) (lf 11208302727)) (node (lf 56628540137479) (lf 900827140072210486) (lf 129756331606096) (lf 56628540137479)) (node (lf 40136939708425) (lf 6420223628153316507676) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990819) (lf 882780300131205128) (lf 1990819) (lf 1990819))) (node (node (lf 13892968591) (lf 3440975) (lf 108861583835156) (lf 13892968591)) (node (lf 91277957943850287122169870) (lf 138549404860492) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912858300615) (lf 7600959370658021179432) (lf 114912858300615) (lf 114912858300615)) (node (lf 7449731119) (lf 882810541331480612) (lf 7449731119) (lf 7449731119))) (node (node (lf 1253401) (lf 119857706909763) (lf 11140464678) (lf 1253401)) (node (lf 93696104730989123407855638) (lf 92364077334544) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544200348022960848916) (lf 8265006136212335362102) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 9150697582724241866934) (lf 945860937456959544) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 270359) (lf 837759151358033948) (lf 16375513136) (lf 270359)) (node (lf 2072733) (lf 1135026961187029008) (lf 2072733) (lf 2072733)) (node (lf 53332555702301) (lf 9150539933640156676168) (lf 53332555702301) (lf 53332555702301)) (node (lf 2105583) (lf 7748299118475156291592) (lf 2105583) (lf 2105583)))) (node (node (node (lf 79791760605869319544422404) (lf 3457327) (lf 7674674273965792755724) (lf 79791760605869319544422404)) (node (lf 26940786663461) (lf 927843788759089210) (lf 26940786663461) (lf 26940786663461)) (node (lf 50033081278475) (lf 8043681221830785957916) (lf 50033081278475) (lf 50033081278475)) (node (lf 15906676901) (lf 105012756086796) (lf 15906676901) (lf 15906676901))) (node (node (lf 10134659219) (lf 3473755) (lf 8117315080136474017828) (lf 10134659219)) (node (lf 26941189333009) (lf 1008922875703066708) (lf 26941189333009) (lf 26941189333009)) (node (lf 44535523155985) (lf 8043744278822639026216) (lf 44535523155985) (lf 44535523155985)) (node (lf 140753462198480) (lf 1004411579695415334) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 828746454143238280) (lf 105564055535632) (lf 936842186350526506) (lf 828746454143238280)) (node (lf 66524279136297) (lf 1116988373152940048) (lf 66524279136297) (lf 66524279136297)) (node (lf 1098999269653250196) (lf 9150593966940080570422) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8389615707) (lf 1062957271447494724) (lf 8389615707) (lf 8389615707))) (node (node (lf 1564827) (lf 1116982328255512604) (lf 8707800052675719594040) (lf 1564827)) (node (lf 96718788228421268019740704) (lf 8264898033328603856920) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 139103053717661) (lf 1008922871206674508) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658034785) (lf 801715503818473480) (lf 8658034785) (lf 8658034785)))))))
set_option maxRecDepth 524288 in
private def p33747 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e4612487190f621c29d2c83d12494e8e33e8432a7431b5c36c866285d71fd4175820ca73f01ac34d8458a73b036c06b80248847101c21140c98022192c064539b8ca6006413b539987e21d4c0a7836ea72f183c4018626a72b17e431a5357a6ae15542a890dca6af43ac2ae922299834e549ab8bf906f233029abc38326ad4e5660f8d5906fa333a2a1c4150a854e4e0a89370a72308f43489329001209e29c7c1890365077e3ff86132712148447c88fb128e24fc48488f10c4e077c2c1538d8ce61ad29c5c7ff0bb6304410b89150366214e4588852a6db088c9b6538983261e0c29085a28c57183c31553878d221ad29c2c6e30dc2198a9c1c3f1029e0daa9c0c2170bb64dfe30787ff0c4e4df63b18cbf921a24be498892e9823183c10b85db0c4d2fd66088cbf17ee0dec5fa4cbf870e0e0465f4c1187120dfc1c28c10a6f700ec04553798cc640149ad5377894a12fc851533b8d064cea879d0f3245e154c93353758fba1f943e14c25880e00d408d933d0845150e38e8542980330946005373882a103c2bd53718c361d642248596a3b346f486a855323b1150e0878542a6df201c9ad93610cc54db630788030c4e4c149414d6188261b3c3314cc98ca6006413c4c25984a0e0c1bc8cc8984b33641be8d609833012c2194c01983230041bb8c24a6d704142a25369802200640455367a6c24d8a9b2c03b02820054045536380be09e229fc6190c3614fa9b0c6990d2a1fd2189c23b06254d7e2a99018a6bb10540828542a6b7201c97d5359882a150a9abcc1306ee307a8e5c67f019120b6483882ca38347048e584cd23a94886907921b099a488213ac23f0d2209d29aac0cd05c14d4e36780b105790bce1f982f2a6a30bbc377c6ef0dd6198a20fc407083d18e628d88130c714d3e5d680b518ed4d3684081652069100e40b8402a16f4d349a7908f094a42da9a7d34d269e128c848534f89524d36850909f0976421a9a5c4b70966128490b5349a6924004072906ca693039c0748fd4a68f05442ca522d8956129c916534580624d029a1c1f103f605ea9a0c669084922ee48388ba907b241c41e533f87121c9a99ec8bd107f228c41f533b80960322943c69b250d0ff63fd83e504460ff299cc7fd07f54cde20384b10cd2108299ac88510714cce80288050fe94cc640b93308eef1dc43bb87f4910b24dc44253318c2e08bc31c532f851a0a1c87c4183a22a0a0c8ac417f82fe07cc0c1532d826e15fa995c10f0a8d0d7e1f4835e905320a445a53298cf20322981c3e526054c9e208806501be1162992c6792647010c06453218152124a98fc8a510f7251c43d531da17a0a0c861531b8c1e18a40d893199216212e49f884aa62f05440c050058f0e1e143314251a236456c1419004819308f412840c5818a002c0644277847e09da98ac0a909294a1e11f9286a61f474c25291c2a48b0fb440883990805487e922921f261e4842922d245094e12948555245a48a12fc84c531387da100a988c18b0b494c3e25684a5211113ce30e80df09e54c360548496a6171e3429a85baa6131b2c33153078c1e088c9818629260b22b4488c91312214c0e11183fea603010407f8024a5ff1e0c0c983bca5fb0fbc3c992fb8dc21fd297cc049085d4bde2ae80f902394bd61c1837d1ab54bce03e886190c220a649c8828a5e311d404752ef8dce1bfa96bc679225219cc96b52ed80720302975c04103aa0322125c23504954ba60ea80c0a5cf206c45952e58f3e156c39452e38352047241dc22502f9208645c882110760472970c1d3017d4b7e05f81bb038e083296ec3c504194b6e0e080bea5b3073405f52d7a40e0b3c8d552d583aa4b4e02080c0a5a320844918728a59f0b4c89452cd8eba056c1b748cd919a24dc45952cb803e002c21752c982e605bc10652c78cda00d42ae8424a58b1be437987f4a587155407d811ca5831d740ad8594a57f085c0f7862710aa251c48452bd823a4aee43192b9923a20ea95bc76f0ee61fd295ac045085d4ace0a38747256305b4957c76b255b211c4898932a5571b9437f52a983ea07cc17987eb06e14a9e37382f2a54b0fa40a2874906c21dac446894712554a8e3c485baa5434a8416782cd1fb14a867e782d11fdd025605380be812702540048092a53f07e40f985950fea14c43668662a53b185c31c41018826040246cc69105320d94033827882031b3c058849481ff040407f820c89e71bc427942f187e60bc2437c61d09e5209e413886e918f241c46348bf926e233240dc81b117d233e48f88d88ae7103c2b9481d903a233a94cc4a9237123ae41088ea918319dc94c481d903a2302435c86b1272221a94dc93910d54a662078471085d15ce340857308650bb61f982ec90d324dc434529781ea4a564878835923e20d2949c15502b200920a9c15702a60092948c14d02960092947c789033616ea946c0cd060203ca945c6d5098f02e426352898ce61bfa943c06b04f14a1644b894712754a0e1f283fca50302d40755183a4fe41541699182a4ff0b3c16682c120cd49f681d91210596440a8a4d145223a0b44823504ba292448c168904aa4f70b4c167907aa4f347b42a59202a4ef08fc00c865304f549d6283850909f62f22939c06300ce0832938c045086549a693890b3097a49a2938c4bf097642c2937c22307f5) (ReplayFast.packedGroup 6 0x35426e543989f218c2a1bc7950b7d0eb611583ad262550d62df85bd0a5e182aa19c4370e9605242c25431829e0dbaa17d04520c20b04839542d86020334a15d28327f203c2190c78f033a0c841e55429819e03b2a13c7a7284b214c4a1542385a64182a10c1930f060efa18fc31f06d5507e0fa820302f550760a78370a837017c13b54198592452aa0bc7fb0bba1b549e0d3c10c5150563488276a82719f42155411828e05b2a07c2290bfa18daa06c2292539502e0cd85bca81301dc07954078d36115aa02c2250262076aa01c1a50f2a16f2a00c11503654ffe22184f527fb1fac2cb53fb877e0a9417853f9906e22b29fbc5fd27b14fd64019282a7e74c640da53f190064a0c9828628a7df053c0be53ed831206d29f5c0a9018d4fa6258906ea7cf06d498c8628a7cb10dc26e53e38f8a4a0a9f0c81911654f7e4258842a7bb0e0c18483f6a7b7211c45653d9845218d29ebc43708c94f5602e808ea7a7062c3bf85210b454f4637382f0a79f1bc417853cd8dbe0b829e5c69126c547669ab91d8a79319dc21553c7906a213a9e2c8eb1171207e48e881ea787080c0c053c18f4e4efe491890aa7674a5407953ab87da100a9cac12502f94e2648b8908a6df20944845367844e4c4a94bc2210a1602e494b862880bb016c02e820ca6b7208c42d535584564c4a9a8c1ef12354d16009808aa68319b49d553398eba4cbe2218596a6371dfc4945311819e03ca983d1150cda448a97bc5e127794b9637382eea5bf228448a529f84824a7a96cc23f26dd0bae1f982eaa57f010496f52a98c1e4afa952c23f2765077e3a381dea51b0fcc9a85281847e4d9a937c217263548b69ab922a83074cbc0c146278ffe189a333c66725c930061f2930697eb0e04952495184264a024a7c617272925363089388929712b49164947897e4d123c3c78726b524fe1f59354927b2fd4600493987ca4ce249bc407268124c640a86fe92531844988491f83ee4aa2489c03925b1241e01a92f6890f00e4978431184760c421ffc3e507fd0b7e1f582de8817102c2434901843e4a32314c60f0c5110f6204843c86c30fa41b04267846e099a131c23704c5099611b826484c308dc13042e187d60b8216ec3eb05b9120e205848287770f9c1dd42e387d60b8a18ac23b062922c61f2926e87f70f941fd43f987ca0fe21fbc3e507ed10862038420883b101c20e4425880e1092295c40d0a5510fe204843e888310242204529881a14a22d2c6110b49136e30a84da90ab22c442a48af916222ba450c8b11141224e4588892910722c444141ef922607ba428c91310a1238e48988e29147244c4804837922620da423c913108d001e451800690cf228c433488b9146222a411c9071045238648f88e09197247c465487f923e21fa43cc91f10f123b649888ec91e724c447948c992622322491c93f127923ee49f88fa91af24fc46b4899927e226243bc93f10ed245e4a38916904b251c41248f9928e23e2477c94711dd236e4a388da912f251c44b488d928e223248ec91d1245241648e890491cf24a447348d192522342472c93911c9190e49b8642903324dc40c48e9926e23a23ecc94d0fb125264a887d8928b25243ec491b929e1f6248cc94b0fb1245e4a287d88c87245c321485d9236190a42dc9190c8507be42d81ee90b321640f7485590ba07ba412c85503dd001e41280069047208c003481f903e001a40cc819000d15be024856f08650ee61f383b8877b0f9c1de43bf87ce0efa2d3c6110b4d168e30885a28b07184c2c145878c26161a2c0c6130b011616309858489b3185426c44dd8c2a1372242c40b0909120620584808a5b103429653bd8c1e189a311c60f0c4518963078624a747103c9d1539784464e5a9c8c29527214a8e30c92a28c73185c31c4403845e100a9b1c23f26c549c620792709833103c60c53478c364d1a6b0c2411ac14dae20a936aa777200c981532188264c82995c71d26554c36209930ca58f101c96352ff87ce4bfa98ac41326294be620792f8a56b103c95a530b8c324c2a953c3f3254d4a3e2fb928e85df0fcc17742f587e60bd227bc61d09ed0ade12082b68577090415d42b984820ae29cfc41324e110c62078430885f103c21745b78c3216da216c40f085910ce20784328857103c215449988261262249c41309251246209849089e3187427844ef8c3a13ba27ac61d09e90db61f8836c86e30fc41b8437387e20dca1e5c3ef079509e611f827884f708fc13d42bd84820af22a3c4150a8d150620a854084e708fc13944578822115a2ccc61b0b31165e30d85968b2b186c2ca436b87e20daa1b7c3f106dd0c8e1218322857f090415f44598822116222ac41108a91146208845088a7104422944958826125224bc413092d151620a85448b23186c2c845938c36164a31ac6170c6916fe30c85be8b7718642dd45b98c3216e22dec6190b7918ce30b86328c63185c31846378c2e18da9a9c411273d4c8e1cf93988cff19fc991453f882a14fa664c24126a519863308cc8a583186c96052cd87e24b32460c0451181236611f88d88ae701242b953b982d64ede4868845926221129dac2a722054ece348827890af215c0f753b1806a108a9d7d33d084521ce498887291eb244c47a488f9262223a9d6c06304194eae39393a98846249645d8924a74f)) (q (ReplayFast.packedGroup 6 0x4ba479855a5805a5692798c66d1e623b8476d8e591cee00b422f80e32b4b108c414807c9e6319b401b824b10ca22ec2118e6b08be3e1a0ebc54903ae3cc2745ce8b00fd3cc610281f72b493a2e03d845f1e62038c74555a583020502463c3f107e609d414c8f6290b7231c42d55a38c9e1b6aabfc3ef07e20fcc15c957f056d5686956816a9af30ddc6bc559f8d864c52acec67b0f761cfaacdc91d0e4d56662ae93a6ab2f015403f5535806605941479534a92f525c1255595814e0afaac9c6cf01620afaac8c8f51235561633b9584ab1f1af42415585ab0a3c12ac6c0090865562e61d88eb91d635baac2c3f107e6562cac2842eab170fc41f986b104e923ae1bc83811b45231647588c4ab1319bc12555878c2a03540f7482b80fe20ac95c811a965b2cb41bd8b30ab0b0024348827a975f2ebc93a8dd309fe2ed2ac1c3f107e6560634d806b04f555fe327801304f555f6046957b80260302986c5a9261955e60308456aaef028435e8484aaeb1f040ec83e0aae706a43cc83e0a4e31a042b69270aae30fbc1f8956f821e1c74191556d807e10baab5c3ef07e65592ab4c3ef07e651a2ab3c70701f2559c1898889110a20f4490933fa67e046aab3c37d06fe046c9d2d3a50e4d559605382b6aac700cc08d9561a576092aaafc68f08ad5576393955b923a218aaacc03f08e610baaabc71126d5555694a951aaaa70eac09b817caaa30fc41f9954f80be09caaa6c5192929552e1f38781122d552644688a4aa8f090411f82eeaa8b20541d6471b8a4211ec2e592488e2f1c6c38b55438f021e9aaa0c0b7042606d23b1c7470ec554fe36986feaa7b07ec2df547981aa51e2a9dc15102f554e63a381470b09534611080cf29a218aaa9bc02b051e19bca9ac07f10c321841254805834a1e542dd4733900a1ccc3bc53bf8ff64efaa99c80f0ef154c62fd880f27b14fe69fc83feaa5f06243c083bca98308bca60552d8ff6171c314552b8b8a11ec27e9242aa53200ca8d549984421414a4c551b8442143431543af875e546aa93c2a728d554962f081b4aa47051c3a38582aa43044c937551f8ce2108aa8ec3a52a37204498954e183125382a8cc5c71c195386a70946aaa2f4b7c9de551582120092a89d2cf1126245218cc153004a0c641b75301814e090498055118e920e043b2550f842e062c2e493f3a7e64ef2a86c81526254b3e1c081450e920d82934d2cf20da0b3c81e50b7a1060b34895494ba16e252c9349214a6ff1c949bf5149a292543416982cf20e954368ee82cd2165542e0ad859897e3171c5f855098efe4f02a83c21d02d904363a3876682130434084820caa0b14dc30355038f02505a928d2512166129c9144cad8bba177c2e28cacaa0314bc2c854ffa9fe17742f08be8a9ff30f42ef8bf0825704ac01254fda862053ca7dc32f02f9328e2ee85df0bae328aa26c21d289953e611485fb0c65100e1f88395080553dea7b8be109fa2f2aa7bc50b09fe38aaa7ac3ef03320832a79c5f10c6d4a263ed878f0f264a2433154f180ea5222a77c13102f54fd611188a527e953b637880df09e9530e0a494c2a8430a9ca1054eb854e1e0c0c993f5077e226445354e9814e539e36282baa9cb4c7c16f487984464fd243ac2a705ae21d443c887b11560b7c3e49282975f13f42858507175d538e18280b520755386a5b81b4a9bf033c109850528da4a54078413581b609c41794125824a04d4012485990b203c2a22c221288a03caa6ec52f0b29536e307814726de18aaa62c6f12989536603a816c902f205c31a54d78d9a0af2448c77f0f4d211e4238890a9ab52dc0d954d380760232a68c4db299f238448754cd82b6165a9dfd3bd277e1e92a65c0cf019a34fa9e0c7fb278153269ce82f2a98f105420985b8a98b037c17954c38e960d7a9cac4f319924f3a040c081030205fc09a9290810302040429291272a0092a2ad3df035d237ea2a88dea983205c31b54bf8fb61f7ca5ec5bd297707f443754af872a4c4c3ee87df295d52e6a1281b4a96f214444f542783121e04a1381b4a96b010404a54b3a84a1e92a58c1fd0b7952be13482f304060dc2a56c52f25814f3e06f93cea95708a431954a98076017401254a780ba022aa52d3bf2779528e01f842ca7e3088c9f8530fa61e46d2a50c1150361527e941949d836a526e42888aca933033c0785497a892108aa07c809281d5256409929ca92707d494e5491814e523e37082baa91b23bc484862aa7ef20249fb4195832a065c012548b82a2165aa44c14502d9216641a885891bb23ec46e5487886a1372a42c7fd28b9520e83b906f094641c2a40c8db09b551fe25391baa8fb1d543fa547b88f651e636f84da8e2f1c5c3fa54778dbe0b7aa3ac8ad122218aaa39d473097a12ac8d95473a372129c8e35471844a0602a37c0cd060203c2a36c5e10ff618a2a35c1890f020efaa34c6c50571519e1669060a8cb1ff4a31d2830f4e518649188a6a8bf228c2d1545d843e0c1c05c942a9197232c487545b853605e2a2cc12d02420092a2bc2a7077d51564798584a8a701d407954518196079c9fd544f844201d4a26c62b276e05b2a25c04508591bae17682f30dd60af2a24c8671179511e03a80f5288b4a54315544390f620baa20c20302f150fe2f78634a87b1e0c23d85a4a7b70fec9ed816ca877) (ReplayFast.packedGroup 6 0x501a5f8c51709e92fbe30785d90e4a189c65f876697db2fb45f88bee9dbf0e6c1b84edb81f21c1c08d933506293b461da82bc84cb01641324ecf858e3ff2761c68f08a93b0647488389d771e242db4eb78b3a37f275ac6c50db53ace05a8bba9d631b0c24a4eab8d9e125a04bc09703dd3a7e300819b0c153a56300860b1d17066c2df4e8181361ae425684829cef20fc08d4e758eba542a68bd3c5084921ae2d4936a905305ec150817c85573ddc1558ee900fa20a41a68e990ce200dc2a48e5d10ca22ec2128d171d163b3c43584a31d0a3b0a68bd56b1a2e3d3a72ec6711cb9345e01b804f1ec60d4414080f9009e098c0278e771e3d20a677482ab0a9201f474f8e811cea3a5438380f9009e20a468b4e9f9dd20aac74f833d0afe3a9e1f783ed2ae93a7e7de956b1b2d21ae76784bb1da10aae1558f768657221442f42638656217c125863d0c760c4c4358262865721a4442832a9a2f00cc3378d1704950aae774807d05563a6274ac33d1d4d0aae1558e950ab23b2274ac2ab1d923edc2ae8fc51d1707641f783ed0f7e0f821acc215293d0aaeab582ab1d6255ac78780f90ce200dc02783591e2a0cf479287071a2e092c13f8f0c9a2f0fbc1f6886510c620f448e811d2ae61ca21acc04f07e20fcc1f683511a1a357417c8f0c85570aac7a742ad85420d32155ce9505563a2c1608f42855703e43388037080e013c11b83ef07e61c1c1ac824b1aae096412d82551a2e0aac156935a86b31c1c07c885f10ca218c442883d117624741898315120e046c21287290e4e0d441ac83b7042217a43fc81b50ed624bc4264e9585823aca745ce8b1d2a3ad40278d5706a20cf475b4e958ce200dc02783ef07da0b2474a80f91aae0d4419e8f6d0f7a0f840d481d9023a3dac95c84a3117210926abc3ef07e20fcc6ab82a71a193a563388037009e0fbc1f68f570f7a0f8419e81d91e8a3d5414084a31ce6092a745ce951e923b0c07c8e8b05923e7a745c671006e013c1f783ed0f7a0f8419e81a91d163d6a74ac2c91d0a3d5c02783f107e63d0416d8d0d067a0d447b64e8b823a0a04ab04e858f7a3a12743c0fd0e1614b2742c67b1cff1b0c36d4e7785b63ce2739c86511761092738c76707fe398e45789349cb30c54445885c9cab20041ff4057846e027402b80069c9322141894d558c8e195c39f45a581f200d408d933506250cae131809f8c820c4a03ec07d065a3ba203ec07d0ce23dda03ed571009e0fbc1f8832f1eee00dc03e8e951cea03ec2a9809f1d4e1c4c19583231d0a003400a82810496219441e88bb0236108c0af816508b6023472a409f9eee0cbc03e8e752ae23a542a980fb1c9200dc3828d550496027c4328863107a247408d811d0e4e08442d24d55809e20a613f8e7e80fb3b2402788290ec239c403e827f1cc60cac7a1407daae2355403e803707de0fc41258865107a04740d48e5906461c4c7e24e71806e55c41f783f10aba39c4125886510c620f448e87270e020c8c07b92e31cb139c62ae8037009e09fc0628f3703521c149d292c29cbb00dc731824a905339742a9855d105239a600d800d0185397601b9571064a398c72e824b10ca20f445d842308b603140d492c3023e3d7c0af81651cd2399e01c882d011939767318037048a013c12983ef07e201f41258865107a22ec08d811d0846057c0d4845b1cb20c8c32886491cba00e4abe4e639cc6013a6aac5531f5501f607b807c8e071f0436d45a58e4255c418583ef07e20fb41c083871aaa35740c4857d0b8206d44248897077a54bc3818728813f092c382855501f61034027823707c6217c432886311d220f448e852b0a5a4b0c08d87270e521d1c0a3877f0baa062c10887f90ed64acc4998053114607bc40c809f0b49398e13f82811e51397615186b49cb715443934e59801a006c0604d97859e0b24786481d85f253aa0ebc81d090501ee12594490841013e782958500f6013c1f883f304ea0a540eb83491de9231e004882d8026030a0ebcf3907e20fcc348827b0026002416682c12afe4b8473c407f9ab20e046cb404f80f6231c0278f7680fb03ec414404f87e20fcc13a829b0d2209ec00a8013009e002413e958300fa3b2401b86710496219441e882d00fe396408d811f01f203ec0d4882903ae396a03fc07f1cb30594735482987de0fc4ab883230e263ed203fc0370ce2092c432882d0ab201fc7358e8b03b2075e0608e8a80ff3e34738845f2b2d01f61f883f304ea0a54774407b918e0fc41f9869104f6004c027800904ea09f414d82952b0601f403d866d00fe3b8472c8eab08be00b40b2855d2b2e20a4211407f80fe39ac0b28ec880ff19b401b824b10ca20b441e8e6b00fe3a2c22f80c11d8206a42ae811e80f73b7c72e8f2d1d7619bc015816504962194416807b01c6030c743407d918e3ddc1f883f30d2209ec00a8013009e002413a827d05360a54ac1866d03ae398c2a485571dde39c479f8f8d006e117c125953710ca057c416814100fa038c0e98e9e9cc719b4731802d1cce108cad288bd10ce030c1258edb01c639da733c02d0cda117c2318ee11f1a3e0c12588651176109425d86fb1f1d398e3368e591cc639c401b824b10ca22ec211842508ba12ec73386fb1ce5075e1f883f30d2209ec00a8013009e002413a827d05320a6c14a958303ae))) (q (q (ReplayFast.packedGroup 6 0x832b39c5012c2959c601b8424acdf1d241c0876a8f53178c3d45233a466117c90e566d894a24dab35c16d255a1d9ab34c15b06e1599e1d093aaaccb00dc12556638e4a1db2b30c3d90189597e94a80ec84cb1a24132565d83e64a72b2dc225018959664468360acaf10649145655a05648a422f92388373148493241b7836e07740dc565389f24a72b28c1e50365593e9a9932705d9593622a80db05d9592e6138d8b070e372ab24d07f05a247fab23c3c106994f6e40093daac8b47fc162918aac870d4438385a4ac63019c13c510fac62443a96dc0a525b544ee05480c2a267590c8995049a2664124253913aac870b4481f513785a244dab20d13f05a24112b1fc7ff2c1158f67f5913d08c644c2b1dc1a5079558e60358276ac47019cb1156379fd60a1c87e5635a28a0b148865633ac1a4f6406252af8e924abca78510fa21e0b0c824563185a20b1481c55499002086caa4562fa27e0b14885560f8fce1f7cb07562da4da12949154bef8e922fbab0ec1fd2c3a0bb278acf1507f54d463a4814526a158ae46c820cac531ffc10e862aaaf70024abd562789fa5842b12c1d3018951360a2944cac470d9413c5621845a4a72afec00b2bf9587e7f5913108be44d2aa4d2cf2a920fea465c8cb0c554f6e10d93daac3b0f1405786eaac23086cb08561b8a2a4a72b0cd3b90c55585e21b8584ac2b088cb085613a72e4c144585611900651d4458560f8bf21f0ab06c1d90189582e0848546a4ab174423d9254ac13168c315560784d20dc2b02c2691dbd580e3a4876aac0311bc0308ec2a25f11d40495043a08644bc256903ea08712fc2529042abff029c06155fd80260232918d23124b2129c85c55fb8072030aafcc06108a957de38380f9062957d607c9596aaa3245c495876690eb0be443a52898fce4a22a6dc21d29b5511e10c9446a857087ca154bef8ff22fbaa84c5c72a11534628294d0aa4b085ca9254fd872253f2a78c21929e150b610f942ca89f1434a275281aaa24a02af5c2fb2bd5271e10b89c6ab5f1724ad74f8f80623e3aac3c3eb2b0d51ee06a947aa87b064ca1e546f843e51ba9e9c5cf27a54f7610c93dc8c4f183c31355f38ffe2fd2af6c6712bd909b60ab826ca66b179499a4edf829e3b7a5f8c6e517e153ce11494f2a8db085ca3655f1845a4c5aadec809129d251e20389469163200c4585557807a56f22b5c56b2aad4a3e30c928eabdf0e841f055ed806e1082af5c2f712d506660cc83caabd3003c0089384abcf33942828cecabcb16a424b55e38dd60adaaf0c0d909e153363ae94cc8d171a2c34687f4aab319dcaac55df8cee4ad2aeac5f52ba957763a4835eabb717c4a5555d9814e028c17855d78c52533c26e55d58a5e574e0cd85baa9df0894a7755d18fd61f9c38f9384ab9f573c23184612419573e80f845d203157360fd81f303b5572e1508092ab931a4c22a55c780ca083293ad2752b8e2efc2818df4ab8f14342808bb884db09b41b855c5819e141426c55c1ab82570eae180e501d241d2ae1cfd701ce401aae0d1cf2b7f408c07190a6a57b03e495e55bd853e4ca29d6d36104f205349d649c78b924ef24e2c9c5138e198aaddc215043e086c59355b98c1e184c71f55b7843208745f055b58dd2198aad9c7e710dd30064018c00902f08bc40b55b1814e0af2777c8111ddd4fee0c281fd27f556be0c595aaab5b085c0d955ab842e06d2ad4c21527d9569e1bd837918b5568e3ff810cab2f1c1c189548d8ffe0874a469522ab0b185c30d8619190e32942e28ca6ab07171c61e557fa6423e6aabec7110a8d4af601992bd049539f61648e7caaeb23bc495550f8ffe543a969c1d325a555ce1ef80c4aac300e404a4ed1910a08ec32183150d6e3b42aadc2f104f554deaad824aaa1707543014297852e4d8aa75c6570c921b6aa4bc037292d3ade2a584a31d6d539633e92b49ebb16747ae453f8ac614fa791c2d3058e3c8a60cc68318313c162668f04a93f0d2c7e6460583521e6430254838d8a0af27a4c5651e9151de35e8642a5c3088c40183ff260a4e5a293c6170c3215b4970443b8a4e10ec40c54738a0a033ca2254639f4e501e30b861d0a394e9630d861d1e124d4c7c553a3807605d414b805f01214d6e02493a2a66b185c30c85cf0bb6382a743c59d1d0d4cae410841ea607186430e9320a5c7185c30c87bb0c0d4b863df86009e0b016434484408b4732fc3b540578e0e20fc3368407120e03e439487270422062c7828315062617542d1814511fa240c44788a110aa4b3c02b946aa5a30e24959486190c2565a7fed2d111713ed632295a29eab185c30c8f549f3f19f42b74f8f894e10927c6c6570a8d39de73b88bc8933186430e80b10d9e12627c1c6170c321e643034f6d8f9218a27b5c61b0c323d027afc5c9186d31761b78371063609bc3314bed97da317462b85e118b131762e485d518b93d6e06a94769c13186c30c8e050b8e38227abc80326063a5e06a86df29c93a0e30d861901ee03ec07c8e971d061c742a34f558f7618027a4c61b0c323d1229fc7110a7d3d1608285409e873a5c7418f41882a4caa79fc6190c3a3cde36184909e6301842294f2d8ff61ea2792c3ff1e2b22a4497876a9e1f1ff43bf94629e1b51cca414f058e121e0418a4ef58ece32fc9de4eef84560ec49894ee180d6) (ReplayFast.packedGroup 6 0x4c6465e47098e122dfc1838d288e130bec17c8ba8830f1b9c0c393ab0dc2317c1ec83cd06725c6436d80c5221d07965b883051969061e1ed8b43030e1b9417d82f707d6317c3ef86dd0fd62f8c4ce899b17922d943fc93850c2a0f641d083cd16a24c4c5ca81f32a4e1e04b6d889917161d244a2418796860bec17b86e718be061c1e697190fbe0f643f58967168225a45a3938507420a9c98981f32db62d141c0918c830f2d0c37387ff043a0bec62f87df079a061c1ba8381262607cc0f28b8f17061784a8b952683cb1facb6d836f2df24e1418589a512fa54bc2f09516830f317c1e686e50ffe0bec17b83eb0fbe1b740f295e9030e2da45ea89a3134a2f345cc8b8f07424e1406a8189028a4c4c63292a903e24e2c5ef41878ffe087430783eb0bc24ef44868909111e24bc44b952712ee25ec5c18b930e9259fc06a89170ece1c24391818698cb17240c592a896870f6c3738c5f0fbe1fac5a1837507024c4c0f9822718d631944ec89d72dfd31ae3ef931303e607c41078c5f18d6343c5b58d110ffe02d41e6952503123422635c6e10fe61f9c3f887df0fd65be41b7837126c252bcb6d9385082625c42df80b51496543c5274b438dce57a468a8b4307b231ba5a1c6e507b22d0c6328cbf18d53456af486dd04221b941e68d1516fa354469e8d0f1a321fe43c08615019e0fa493f4d158422183c3ff8d1517022dac5b685e10f020fa43a49389277934563ff8211016a34540c495251a2232fc6a055258bc25a4ca924d159a12345465fc505197d57a61ec8c5f0fbe1fac1e6838d2e324c4cb7c81f306de5b6c19695e9270a007c05f9690ae3708845f741e58ffe0792b8cc6c90571568606290b2a77356843b54b3bacce2cea9c5c5c1261542de93490b683cb4ee40f2938aadd717d4b75538b822a4e2ab8bc9b5070229722d1ccbd0e8e168ab8ac3a52755533e28084370c56533ca1d57138dc61b943f5876d02a25b7c2cb9385002e1152b72c0892dc95c4606a850111bd5c3e3dd86daae1b08fc11e82a2ae170e44b0c56518442141431555dd851a3fca967c1f30c71223637a863084bb08441fd88a9115a21144289650830f1d240a283eb0ff208444468825122e4b3caee818704b95c260a287492d415c1e0f98594a5ff11ec0c9878325fe169c28f830b2ba15c160d981af096e12aca3c57038a764a3ab80c36f06da055c13b4cbf843a32f465f96038ffe580ab7fd6db27095bf613d82a2adcb0e9cb7241b1822606c2b7dc1152d41583e39e960eadf308fc121836caca359440b556f792761e92b7ac1850b7d5356a97818929a95bce22196d2ab6b1bb4ada56f18ff21c943b356efadbe198ab76c011003e031a07fc7f30fe203fc0a056eb8a6a574ab74d48b2bf257c2b0bc1492c2d160e49785830e420432b73c7e70fd614c4398871ea93b52741fd56e5826e05fab71c5312dc316542c8815908a95b7e20a84110b2152be12184150e3a198a9fec1f327f90e561ca94af04d2247ab6ec39128615b6e18d836e8b071d2c0a487e70fd623cc4478582ac330c6ca1853b9843a04549dc8c10a91b051ca46810d0aaa5862b6cc5032987033c46f45838b06530c28f96d786161c7a3b6c531268d1da63b687c70ed15b563a3876aada714c42c856d1886a575ab66d6cd060e0be4b5496b72d9f08b431c56cdad8e08b431c96cb9a360bec5cd4c5f98be1b9c3558b54ad9302dc84a5635883210dc906562fac6a58bab63d6a905f6349ab62c0b721195ad63fd96b4ad87140468d55a9817a56a2b60c19b03b55afe3c096bd8e4a1e92b5dc91111c6188c60894790b862d2423c940b17495ae6070820cad6f346c1838b7098bf317c3ef9696ad6b17743114cbb99760c1417b8b7e997732ec17d8b66ad67085cb5955abab561892b59c625121602f442595aead6302ac15d48dda87a2374a3d56ad8b7e07ec2cc5635859e5ab23bec77d2c695abe06a88df8292237aa12d4250365215ea93818910ad5ab68ca82c1227d215e44c8856ac230b0489e54a5870e24e29a8d4a52a8539661c3961091bf10dc3a588de8efb0b04167919884bb1df412e8e58a4ff06249a847a98ff21c943d4510fa4fe443a264c5e308321322b55cb9f09fa2e72b54cba72d4f0be45be56a596560be4598540b8bee502a62fc6ab18bd5a8ea7b8bc0a7bf4f7c0b356a1ab421d9ab4dc3c10571540e1e783dd1806540c6074cbd8ffe18aa659c22f0c71317e3738c5f16ab32cc5aa830305ee2dba5aaccb316aa0be45ad4cb3860a0c1c17d8cb298bf1b9c354809307b2317cb4f8cbd05ee2cac03c80c50ce619e49504cbd8dce317c35383d916822d9c594821116be02f41ed8cbd0daa17a43fc969aad3f2dc417b8b5c98bf0f6435480930dce0bec1828bf3196a317c03a80b5018a3f5ab4ec15b06e55a6ea1383cd16b15a6627e9502997b32f417d8b68abcf187c28595e69e5b5294796569787464d5298cd3192cf95a560a48582ad274c649de55aba63256aab48d691207a0b0482c5691859a0b0c882568f858640fa46fc8df09b95a362f09612ad170decb015689859a429ab43c47b24295a1620c908cad0710642f2908eacf3051cb3c56818bbe59f2b3fc1452bb959f610b93ecacf716f42db819f26b159e621b87470b095156108945502d55966b2c8840acef17bc2de5675ac3a)) (q (ReplayFast.packedGroup 6 0xb9c1749674821b04340c387df2d2e2d522c1c7f30fe25c64b5892dc89bb13f45af43bb96ca14045b043ad80ca11520f2c1e505f65a7a171c0b52a4104363ef8187075a317c3f586e70dc61b841718709021a0e6cb7c84dd05f20eea26ecc5f0dc21b8c3f596f90dce13741ddcb2f077513763f596f90dc21b8c62f82fb13020eeeb0c8662821b1c8c37387df075a187cb6686e10dc61b9436e84dd07ca0c1c17c83bb10022dac5978b7512de2de43a486630c2a0524b0b858311ee23bc48c889312560d7c086830b0e42574446f8b810efe5bc45bd853516ed237e37386e516ea1c8c5bc8437045a18e437184510fbe253c5bb8b73085610641d391e889bb1b9c30f96cd0dca1b7426e8b6f1a16347cb6c8d2289bb1b9c30f96cd0dca1b7417d8b9f170a2e8c06a84dd11bd1c8e11686390dc61b943f583a72dd1137627d8b9c85c71b9c3ef8187075a317c3f987e70fe21fac171870909ba3b7c1cd8945165e1c8a4a2c7eb0fe61f9c3f882fb05f22604391d61925b1137637386e50fbe0eb459d894509ba0c1c1dd8b752ce61c8a26ec7df075a1b9c59d8b2f0dc21b8c62f8a330cc60f5468986b10dce342c3a483e9128a2dbc3728d1f0a0a033c3ff860f0dba1facb5b951b12f624240a888db122e13743c184351a4a14ec2cc4b3b8dce1f7c1d68c5f05f60be4b548b8507aa2e4435887490dca2e7c06a86e30dc226044bf86630ffe183c1f587e70dba1fac5cd85012e222e8c0a8971317425aec48d8783174a5c0c29d8b490b32085c2ed96d0964f1b9428e497b96de347c6858b3f1a4e5b0c68f42e38dc21b8c37387df030e0eb462f87eb074e1c241718b2f12f65864b7c866292f71f7c0c383ad0dce1c2459d86f718be1b9c1e987df075a0e9c17189450dc21b9436e897b018a1b6c35896b72e2649d45a1964892f71b9c59383bb1a56342c6338d210e9225ea59dc7df030e0eb437383a70e120b8c4a286e50dba2cec5a296e50a392d1636e87df030e0eb43738c5f0e120e9c171894516765c6437086e50db61ac4b5b971324ea59145a1c3bb16de347c6858b3fa986348a59dc7ff0c1e2c9c1dd8b6f1a56342c6898d2104421d24aa585d91212189a593cb3b060e088c5934b3b96de34ac685971b1a412cbe51a830712e12c9e5c08b6b17de2dda4a2cb7d060e5b1a1ddc30706f62daa171c6e10dc61b9c62f87eb05f60be44c096c7175625fc3319619170a0b8c5938b4885c71d243728b9f01aa1ffc30786e30dc225fc4c0866307d61f9c36e83d317220a9c3c087d9128a21fc44c82e307760efc1a881dd03262fbc5d296eb17412c9e3a482fb05f21b943ff86e318be1b844bf89810cc62eac2f087a917220c744bd8ba10e625744b558b9d0a6a5acc5d2497b8e4a4e024bbc415081e15d2446d4af0af51cbe5558a9909fa2a7237ac24104862a94b1d8a74830f1b9c0c384c907b61bd40c382fb05ee2ca437384c9167e0f645938b3b030e1bd417d8b3d0dce13243978b348f531784a93888d113e0b44428967c8e5f17843fc86d5111a0f3459746f58dce061c2648b2b060a2fcc37a966718191bd659584c907b608843728c090a0a303c37a8be72a06301a37ac6e51812141405a85e128da242c425967d079a300a264d6a505f60c1c60241878dce1bd426481871976599c37a86e70992061c39782fb0f522f92446d527250a550a3d4cbe10ff656dc3728bc12d46177436a86291216248c3d48b53079e550c5cb47a997821b545f085dd0ff656dc05e9427079a2e5a397c6e70dea13240c38cbb16fe599c3738d4f0dce354c3fd86e51a7e141410c94cb1a6e177405c8629121e20d407680750d6234ca264cc5f16aa1c2426482fb05f21ea45d3897f13024e145d586e50dc21f9c5ce86db0daa1ac45cd872f169222345d0842b2cad22365ce8b9f2dd617ec5d2849124a91ea662f82fb05f225fc4c093850dc21b943f3821d17562e7c5ce86db2d561b5465e89091216236c491947b174a22345a496eb0f522e82446cb9d0e5f1b540d480bd2b41132637186e50e12317c3f584c912e225bc9c28b6f04362e04a5288a7124622a44798b7516aa2dcc35886d52d6e1ea4b3c8b772dc62de2264c6e30dca1c245aa8c5f0fd60c1c5198a35270a347c0678d2b0432347427f86d501721ac468d807501da20cc41888f311ae59e42648d232dc63482391c6b12d6d1bd63738c5f0fce1b741ed86e50e121c8c44683071a3e1bd4b6387ff2ca25344485884b07aa344c68e8479017211ec692940b2d02319a37ac6e51a3e033c10c8d1d09fe02e437a83df18cd1bd65198a35270a0f5468983e70e5e34743728d1f0c2a1f9c36e81a90312031437a8d21022a06bc424889711b623e441292ff09b6051c69284791a4617bc29d85b68deb34743ef85f92c1e1bd431b90a903e2174c9858d24911b1c8c37383db0e121b9462f8b7516de0e1c44696a92c4e2dca446c3871002086c4b78971270a1b945ba87e70fbe1cbc1ea8b6d16e60fec45688a51146225c97f8b7b0bde22343e147238dce0f6c38482fb05f21c8c5d383d517225c64153897718be25fc4c09385173a1f7c0d480c5017a25ec5d085f92c1e419437a85d30c6e2e940f8930a92f702f408a85e5205e41941a287c1221d1c8e17c82fb07aa2e44391897787be2d22391c21d0dca2e74b5585df017a) (q (ReplayFast.packedGroup 6 0x36c13c55d18026035c13c92a68e331c6438a87f4ab9f19f421755c98ac2504aadfc0d7057922deaf6850f916e143aadbcec30d1e0eb403592a6ab570bbc178806305321a44ad5839904f14a1694283be91cf309c5d6807319b9144e28988b791ce22daad6c70f0e1a1fd2ad5c299270d569e10980b5036950263c583caa79b0c2410f85032811224e5858b0900da01cc4498c52824f049c09c939c9ecf087c18392829ec703549e64f2b9ece3d8c10643618dbe095449f4167828a06cc426884b108a223c453816707f60fdc14387c706c13ca67958f2925891d3e3a7874d0cc553661ff81eb11522114a6c55a190220e949b353f9843e4fe2ac7c14f045a1d4c991839f02fa0cdca99557d873e5072ab1c5f90c61551e3a8952f88864cbca90c20309e94fe69fc80f2a9b30864a6c5517888653b2a81c3872775536e00e8496a9a3162ca65c06908ad530e3a88596a95f1a5c3fa54a5a686076a218c6830861237e77082f30de2237a0cbc12d02420fcc9ce820d032e5162a3ad547004a4e7402f82f2a877003c00b808ea84f15fcabe8576a84b087c94152bb829e05e28f1c03304964aec08b4541843e150286ac6510759434686a91b923c61574868405b811e016c03084f4a1e7173439290f2a847115c032886ea8170184047442d809210b2a00c69f0d5240129f3c8011a4b088c692538b8fce1f6c37f53818d4e1a7480253519eb651e44718880a63308b408fc80f25390466338855301f6558a000c11f00020462985d50d03ea4a9a91bc411246d2076111881c83bf170c0ef503f83aa40fa5a2c7ff16894c1e3c49676a5ff0e04b3f52f78eaa5b4a979c6df28754b7e3ab970aa5bb1e34b7552d98f12502a94fc75d2cd1420e34d9638887707dc94f4409881210ea6d1d08325ba4b646d152dd86ee0e146b752d986fe356a34ac6950dce506a271c4e32b9149fe3de834ca4fb45b41409130a46f1a4c331521fa43e428685084b10972127c8435175a2ea49f491b8da2a4fb0e141c48c20a4ab489c85884a7249d48de1c18c3aa39700f48e5518f81aa02f443a513f895e12748d950aba36e473c22e91be9aff463c6bf90ab058e44fa90cc6c70921428685084a109664862850d09109364282919d21d237b12f4853519982e208328cad0a72482129c90e5145a6d617dc59d40ff807603fa882c5d30bbe38da03dc671006e01ea86ad10521aa155c86651058ab615648de50b3a28a42ca81ed03d1fc9316e1c28c5a9aff463c8ca4cc586f633126afcd5f06ee0e146bf503da20a0b2c81e518fa31e0b24a11518fa08a0b2c885512b97f633441bc8cc284bb045412e508399de33441bd8cc29fcb44ac84182c7231d39c6738927c9dbf3f9476f51459ce2443416590469fcb0b2c1698fe4a167466485982c72289357e6de837f1abd331e66b8cc706f634128f4c07902d9460e050958ea2d70a3c141916aa2eb2fec677838719a143a607d8553184909de34a8276a1334c1c337867123793ade1418eb6a0cb460416491dca0a746dc8ef855d219d40fe0208565167540be3828728a01723342414fe7a0163f9c1648ff6a053401c8af9023850644727f7d1bf236e117c8034e639cc6473a7ecd1d3059245fa78acd8b0706309a76fcfd105923f3a767cfd91d9e3fba75bc0531b1939c616491829cc7401c23191b69b7f43040b291289b1b00ac979824a9aa700d42ae93408e3b40fc22f9040821f1c74087466b8cd6092a6a8d641059e42ac16696409a9f446c16990729a83127c25891b29a7f0a9c82d4d3d842e2d4269bc5c91bf934ce11e824d00491da644e887f1eb51506400876907fd04260848540968f0a9c7ad4a6f968e29ba695c18b0b9256b2694c37b070e30525a3cb47070e5c5a693d1db236e471475b91d69a4b51d49dd4d2390f60b8268fc2231a37200c315930510f1346640087610e92569c7384c5d871e5be462e4d158822103c23b4d138f020624688d4250f4d343ea3692df28d5253e0cf894e94df29bc4e64d09845a586a65fc5350c151db63b696ee98df117c8464c678442319a635c7250bb24efa633c0b70bbe4f9a62fc5051b191da67318768981f11ec84c4c098316536a603c05904cd30162f3940097df1fe497b4be5822605aa5f1c99b15520c045264b4590022d125efc51b0c612f561108cbc9757088c3154ba392461e825ccd65f0c512e5eafc82a2972b4a440c045a38ffe168a118c1cd04612e4e22194cc821f043c2a24b91975e49d45d64b8fa9362d0a5c1c74906f625ea59ec03901192cb659e8b2d070e0e045c24b3d97522cf41bc8b8c97031fecaeb4b7f84421ffc286960896fb07c431b4b7baaf611525bcc851036d2dd63f596f32b692dbe7f5846122692db6007801d01812dae82982db20c523de81188f723f92d86ae195be96a71f9c3f596ac96a30624ad54b47ae2e0dec4d74b458ff236fa537caaf06f229ba465c5e126a111964658464968720041fd4b3f8b92367a59dc10502812cbe3498458929f253c2df497b90023c524a7c5bd0a6e182a136c26d06312516913902908be48da495d17505b6466248cd5cf2466408a47bc16521d1237e3498450911b1c4c4464893824a05ea391c725245d1b8e2f485d51c151376303857c85d31fcc3f880a5814a028c10642e7abce13745b0410d8dce04320c3c7f30fe2) (ReplayFast.packedGroup 6 0x5252620c4f926621f743f587510c62503494e85c103ea08b4628886f1881314605684f90fba4a740f9859308221d643aa87eb0a1e2e3c36186fe9883185430881e903c61f2c6d58c95178e37cc6208e27070e2f76aa0949b07f52e3ea6d866291db30dc2848b38909b38342848bdc88774e8437f40ad89f202b421d8d311026157e99886130c2236dc30a8e1d0c62503468485c117ae3294628855f1096229c9ee86b119fd157e308861303d25504702443b89f202b469893311f8e185430881e903c62e3c22185891b5610ec70c855f1f26047c40793192a6608a43188c4106ea1acc64a85c1022a33d41c981671ae5157e30886151a6213e47e3850f015a4c245c784430876386457585890a3e105430681e903c6503c4049005192a18c494e85c1178e07dc1168df30fea310405b9219022a5284746884d11da157a21dcd3109f23f1c0568b8f08861854308843b1c5214c640495628877185469884f91f8e02b45c784430c2237cc30a8d3109f23f1c28780ad26122e3c221861129f232549988dab0c722f1c0fa853115d6162420a81e90f9602dc2f4835910264e14180843b27a234ea5c7d5210c7253e499886150c2207a40f181f303ea08b42cb94c30fba1fac31884f50b8237cc6d58e27188232545e38387171e5502a90d3310c2a1844a9081f303ea08b4114859729861fac27a8e191b56389c6208c952cff0454b3f5521823e4a743ee87df1012165ca908f92a61318e430a86110c2607cc0fa93711c3a111437684f49a6302b440980ad2d5a13e499884150a1e184430686130c62503494e85c103ee31fcb5986e50e3221bc27a93090a12381456a8d30a613183438c84150c22184c4cb8bd71a63162422693090fe931fe30a861103d21f2c6e88d931b8e31fc5d986e5016e21bc1ac8eab06024f3c69856b38c2a18446f98509178d5ab627c81f529293e4e30a86111f2638627bacf751bd1551e2158f789e17184430786150dca3892056c60f0c2202b46f48b758c1e18447ba40ad8c1e184458886151c4a184c71d84150a1e13e445b94cd29da35f46a695471c6e14cc5ba84ef09ea080c05680dd2c1e125c012827b1c161b0c21386b11a06095477e84b11e15551e27c8fc70a9222dc30a86110c1e38943098e3b0dca2fc42779547040602b424b8e45265e1b0c3928e4726ea0f7c3014f7597b63b1e2848e0a9d7b3af47ba855d1d8d3af62a88ebcad5713bc27887eb2d53080c2cc56a589de13c43f396a383fa16fa7cecf9d1bc952ee3c485be9d7b155475e54b189de13c43f394b08b7316dc2dc87e7297550de0d29436a78b183c30a8c970a92310c74681151ede3af4250814100823a22983cac1207f266c2848ad89f3b142470348c58c2a184c4624b7d90122df27c9c6150c224f125bec5ef16fa4c1a762c49f1efd3a3625785510966126c2ae8f9d1d1a3b1481f8f929bab37543928dd696a72d4c277478d8f1a1e4433156938dca21bab40c6130c1e5a046dc96932d3f0dd4a8656938c26183c9588bd900e61ac468056818faa078c3e586130c1e0e1c3b592b1126a22bc1ff80e917b159fe1c393b8acfb15742ad8f7ca7731f540f181ed0f964ee2462ce171c421c94711452980aa14a4462843eacef184c3078e071bca14245ec4dd99bb214245e752b18faa078c0f687cb256159d63f584e70b31595e34687550cc5545640386fea7d737e43928df6a78b389c3928e28a61b12d425c8433008a3a827d8c0dd00493bc640786309dd71b0436185b69d5b156c76549378d86198a482c4b71d45102e30a861101421af420548b78c2a1844309860f1c76110c712450f8cee143a435c4b91d35143e2878f788ccb01049f5450f9f8e24dc28745eb8aca4daa287c6791de212c428788b32bda3baa287c8e90a1e1544294450f9de212c445f96570c921994287886b083a17ac45c486b8a92155c7dc8fad10d63e622f5c9050bd63ee47d68f990aca21aa287cef1096219e430a860f116e3ab428792c68bd7184430785ea916f3bc425888b69de319947788037261a22dc2578fb0a61b15449864fb18966126c7d8530d88464f142944fb18c8e19cc7e58ea31f424c347d845298c22184c38285289de319cc33c8ef0967702a401249379ef219e4339845b0c9a192c32486650c8a1834231845d2cd259dc7368f891c9e3bacb008061006e24dc7d694d12a2a109496385490aae3b2c9b58fb9007604142d6802501b2083496481cb1675545603088b3117e595c7cc84e91c9e1934325860d05a63a6c01c80a91226545249bc6110c2615443829675126d17ae3cf85eaacef19cc7df5675a78a14a2b34c4b11f7d1a0e341842e8147028c054886eacaf185430886b90901592601f84730542023ab22c105004959064098630ac731d449a353eb83a64faa45bc6150c1e22da6e1c70b06252e465c88baf1b9214146e1562bae32564c437562787e21d4c3fa52d1843201cc9684eab81623aaa34dc06b0d35586e353869d0cc55866007801d018549ce939827aac2f196432586da8d371a6c22a560f8eb2165aaf3c4150a664e72ad5c3cd2b55535e1e394d6ab7f1b9c95395bf05dd56ae117863927561b9c1d283a12c12579c32286912b5656fc95356098c9e191c35a54b7831251aca5b9540abd358ac95355e7a7561b9c1c683cd2ba20af4aebc2ef05e2))))) (q (q (q (ReplayFast.packedGroup 6 0x143c30686130c1e13e420a848108ee14a45848e330a6e14d4ada84ef09ea122c2da85a903ea0824a54857e890310542358159171602b428786130c1e13e42218447088a2c2471985352b6a198c244886f03ea080c06c843f1c0e11bc3588d011126399424d8e5e88d705645c580ad0a1e184c30784f9081e11ac24086a50886111c5848e330a6e14d421380252b6a122c06c886e8d4b103c309860f0a522c2471985370a6a109c2b095b5296213d42458fb08a5314ec2978aff1b5512062358b8b08b63f1c30a861308e611a47368fad0a523e22235cfc70a1e02b40ac840b171613e423484ef0dca056221fc6130c1e266c5ec84430a7636aa205c549086601247568fb90b520c7676585551f5905665c581590b160c745c584690c2a183c28780ad0c26387c5778af102b211ac22d86110f1a1a9429d86630d6e3e247368f9900aa10fc46188d10902102c24f8f210d8a3efa352c5bf03f611a42c9446b863a18543078af115de184c70f8b8b015a143c2358e1b084e11a45f0419f833e00922c5c6130c1e185470f93930d4a310c67b8bc900e639b2235c50f063a15249cf81590c2a183c5e48e6d01ca3a6a18ec1590c26183c30a8e1f171602b42878fc709f211dc347844b063a386c235853d9ef215442ab8fad0b523ee2235c6150c1e3f1c28780ad02b22e2c27c84770d1e184c70f844b063a386c7c98fc70e3e1854307850f015a05645c584f908ee1a3c3098e1f08960c7470d8ead1f722bc4577846b0a76198c2c4858b0a7a18347138d8702f51c7e30a860f15e22e2c0ac84f908ee1a3c577850f0c26387c056846b0a76198c2c4858b1f8e112c18e878d0e3e002c0d185bd129e38b48a2833b1bdb18340c08d8783ee1e1a4a7c6150c1e386470d471f8c2a183c5788b8b02b213e423b868f15de143c3098e1f015a11ac29e8fc708960c7470d8025026604e470e448f99ee1acc715446b8c2a183c7e3850f015a05645c584f908ee1a3c3098e1f08960c7470d8aef15e21e3475e85b70b7e07ec0d1819f0b2a00943a88e2b0e4a38b40998e26863b183c30a8aef15e21e343098e1f0a5e15d42bd95d50be60c742df894f034604fc012431d8c2a183c2f98e2d0b820c7409f86150c1e2bc4577812a863b183c30a8aef15e21e343098e1f2baa325c089852f03c6123c33196570e3e0c2c18e94d51b0d056630a860f15e22bbc3098e1f171602b4287846b02b214bc2bd803b08de2f820accfc70a1e02b45c5846b0c2a183c5788aef0c26387c3068e1b2c0237b40ac85930b223af40fd81f3040a0554b2b85bf091e52a20acc6130c1e185470f80ad0a7a386c7e3850f171611ac0ac808700763ab47dc85a91c4e3e4e7168e198e4a1ab471541599f8e143c0568b8b0c2a183c70d846b1bda184c70f94cd1aea14ec5788aef1c3207ec0a8929318860564b3e85bd091e198c3518cff1c5537b630a860f15e22bbc3c4878d1c5a1a8c6f641598c26183c30a8e1f1c3638640a881591f8e143c0568b8b08d614f42d48e271c5a1c9471586b30115389e0568fc70c2a183c2fb8e1da78a37d270ccfc70a1e02b45c5846b0c26183c30a8e1f15e22bbc2cb94c326e21f743f287eb2cae38ac3928e2d1bea38642d485f70dae428404a86d09c33185430780ad1f8e38ac3928e2d0c26387c29d8af115de4e843e1446b8c2a183c5788aef0c26387c235803f17c210ca6f6c7251c552f8629792f72a02164c3f2875903f64a4c331848f0b7d2e2e28786150c1e2e2c6e98be11bd72f8cab68f8908c239b26dbc53b1b6d2f863478be09b6f1d54b704be18c1e18545c58dd30a1e1154afc8db6971702b42878fc70c1a183c27c8b8b082a59dc297853b17c22b046ee95b51b561624226878d0cc6122443782090fea18343078787101a37b43928dea9b5756d427784f50912080cb07866297c32e2c05696770a5e143c5f0842b17c73de422e8f8897c32e2c05696770a7614bc20a850f0c1e11345f184890856198c5f08ad897c759dc5c580ad0a5e143c21584f909e659dc2268b8b0b1202b420a850f0c1a183c7278f7908c639b4372886f03ea386435a82a10536543494f8f3b17c61e346d587f49c33203435787f528761e32702c68f2af235ca5c5cb8b2ced36de004842f1ae73de42318e6c990307ec10195b30b7d2e2e05684f91a622e2c3f587e709ce3106a9e8594971713e4698844d082202b4287860f1882080c4378b8b0b5e1e340078ac115b210bc2ba8be195fe10647bc4b8b89f234c4620858f0c1a08143fa80ad040621bc2458155089e1044960850f1f8e183c6b9802517162f8440688071bd637b43928ddd027e15ea5f0c60f1b9210ac95a95d519022ed405b8e9a9717143c30682050fea078c3078db7256a55b440688151c0a14245f08b8b17062e9a702d5c3177d36de4068dab83c6183c40a86f91a7636846b68b831c2135ce287860f001e2b6421786f91a7759a47bc4c4189f234c42268411015a143c30785950fca1d5445b886f0912198c56084f91a62143c2ca80ad09121044307903f2cad22de0fe84e90b7d02b630a86110c26183c27c80ad188238ec7128d31116e3dd2698c5930b22080c3f584f499ff0e049dc4cf587024aba620cc410abf204c308861309f2157c5eb8de3194b14247024c51823e1d44b834c4189f202b4620859503e6) (ReplayFast.packedGroup 6 0x24de223860f087e184cadc80ad0e421f440f187cb09f21cd472095a11b7223144a188af25060f4c9ca82f91a9523163d285e31c0d111e21f80ad0e421f4430881e903c61f2c30984f9088e3424318940d0d5a38f462a8ca90bde1bb47214447887e15240568447085613e4a7980ad0e421f440f481e30f96184c94e8631045a17bc29a8c7d185a1bb46f345359c0a2f8a223c43f0c22184c6f18bd7087e18443098ca4887f13e421f81f50406111c29a929d0c22183c5ed8e45118a3b1c6f448c58ea24cba29ac4f90c1e1844056843f088e231449b8de90886037c6a68bdb041207d40fe860d0a6a4e4c69894cd24e635f42b58f072a7609540448d028a6b152405687210faa18440f181ed0f96183c62b894f1afa0e04b3596a100e603a408a8d031a3214d4655494f8e4239d408792cd06ea0e3cb3580731a0524de2238b75118b10fc0fa9652888f10fc0fa84f9253a111a276c4b31d45111e21f84ed0b66231427c88c309de16a42448759015a183c49b8675088d24de2a488d09127104c05684f9112636aa468c0ad1f7212bc25b8f791d361a049cf48c589da13e421f85b31a62230e3f28589116d16ce10482030c1a13e43fa85b30822113422180ad0c1e4c1c33a878c8b6716642d984ee89db10fc10187eb09da165a449c4810d021ade35b88928b5f183435b871f0fea16bc449cf7d09623f2a38fce4d0962394a376c5e72966301235bc4af096a3dfa359c0ad0c1a1a96ad686558cea1cfa2a1c6ed089a13d229acdbb07424d9a21fc6e5087e02b430684f910de13d4287844d0a6a1b4c27c92aa88571a042154535882602b47df867b0d862e3a240c4130cf624da21fc549015a183430784f90dca21bc27a84130912110c226831d0856120421f8fbf0a1e198c6b0823f05ea14d478c8efd0a86293416d8f2e8a8718c42d48c512b3914d63e881e30c1e13e420c84af15824cc431885ef146e2a4c4c18ac706025192287d5ad0e22143a21fc6e509f213d4221831d0a9210ac24084b1087d120627c84f5089e1134221886f0912104c056860d0c1e111c24086630a7a143e38682050b291206307800f15b22ad4aa6822d011a35ca223c4130e2216a4331863115b110fe27a84430a92551a18ec675015904ae056867b0d02041629a8fa109363dfa056c4f91f8e143c0568105088e4a740fa831d025610fcb49412b863a041427c8447253a07dc0fa81f3015a18c42f6812b0a1e18342da848115a22b3c2a145b59322263c2a1c1590a7a1facada853b0b2914f63c687f510de1d54244866289030c7408284f9088e4a740fa80ad0c6217b42f785c1281a04ac284853d081612046f0453d98f612062218bf088171f440f487cb2a8221444a087a70da64aaa18ec105015a13e422386310bda1704a0693310c2a07a43e5831d1b4e32445e18def016e14241ac8dcd06121ac4679431d820a13e4223929d045a07cc05686310bde1704a06812b26623f1c30a831d299a530c24093eb081636c47178c9b2cfe311a205c61503d2078c3e587251b5e32646228d7706f22f7218ecfc70a1e02b408284f9088e18c418e929d03ee07cc0f885ef0256185430684110a86102c24085091baa4dc42da878d0b7e14ec2c4853c8b6b2bcc3928af68817041427c8447253a07dc05686310bda04ac287860d0ea231442d58537258a102a2a1d29d03ee18c42f786150c1a4fac565875118a216ac29d853da70a1fd229bc4690855102e7e3850f015a041427c84470c620c7494e822d08150c762d4853d0ade0c7229ac49f09623dba240cbcd0e4a2f2a235c7df0fba54ba0acc6510caa11346d5412b820a204c27c8105015a3f1c30a86130c6217bc2f6812b118a2f146f885090d5a373a095c105015a13e431885ed0256184c0ac8e351bf61ab46ec4159820a13e494e81f5015a18c42f6850f1f8e056429e969288173a347628f6e82b310ac205846909e104ae08280ad0a1e3f1c30a861309f204ac0ac8725088e18c494e85ef03ea388c21f886e888f204c082443f881614f20b3c1671c2d056608280ad09f205640b3c5ed2c81056608284f90c2637ec4098613266236cc0f481e30f9618c4a06929d0b822f3c64e822d016e31241c3949c82571d8408280ad1f8e13e43ef86310bde17b437288c4820b02b47e384f902b211ac095853d2d2610fc0ac80d90c26183c5c5853508862c242408415088e041401284ed0c1a0824095854926ba1c6438a81130a1e02b4222878d1f8e11ac29e81fd0b7a17042a184f909e607a40f181390266329c62985372b721acc3bb88111a025c046dc838302ce35ea29bc159171614d422181f52d0110fe27c850f015a2e2c0ac8481082a10fc095853508d611bc73680e920a514d627c81591f8e02b4235812b0a7a14a637284ee89033f1c056846b025614f40ac84f92d4a13e47e380ad08d604ac29e81591716143c309860f0822110c2228b090f1a22dcb49412b88d605645c580ad0a1e184c30784f9090214a42088443088e11145848e330f1a15d42bd88b70b8217cc2fa81131c82329c29a848b027e04aa29ac6130c1e2c240f1943710de36243f595b52dae5352294c48102b202b4309860f09f234c4719852909165782294c4f91716056423584771a6215ec5f8803b0c26183c5848b0b01ba0494358808a890311ac0ac8b8b015a)) (q (ReplayFast.packedGroup 6 0x2aa45c18a6a889b113c013812b015a1134245c80d100e1cfa226c12b100e04ac21f86130c1e381c245810f09f252fc3ed80ad089a574c2b38e850d6d1136226848b889e184c21f860f16122c2c087802702561f7c3ed80ad09f215b42b184450912198c34f85351bc9113e21f86130c1e02b433d86811a76381a226c60f087e184c653853d1c81043e095881309d20dd430886130c1e38ec22684eb1afa4b3408792c0889b183c30884f90256122c274850f063a2c4458986131c760dd43b087df0fba02b429b8c5702a2522c9a3844d089e15ac299876d02fa05fcb0481f5010a21bc24680248a6f183c3088387102a36ea275c60f0c22122c274837b09d636ea287c6110c1e184c2358e3a89d3122c2748935115e10fc30881e30c1e13ac5a18dba89d7205409544e9815a1c843ea87cb0ecd122e095881302561844307880d1c89009e0958813004d102e3d294611685009e30780270c2213e409587dd0fbe02b438886131c7613ac2054027815a1c4409587df0fb613e4222802709162344274812b0fb602b438880270b7607ec3ee86130c1e165470344e9825613e43ed80ad0e22009c273c5bb03e218ca245c7310159009e0568731025602b43da87d103c61f2c309860f004e10fc7208e330e42203440a8e3f1b7223144a188af16860e1c1bd8c5325be35ea222c4ef116e21ba21fc8130255009e09580ad0e22197c32e87df0fb61f7427c840b088622dc437848b0b2a4a4c40980ad08561ed430581a9004e1c4438987010c2604e47a88fad1ef23b2c07c85530a563b0408e440bad5213d2095c0ad09f2102c222812b0e221c3421f84e719021652273c0ad0c1a3c2c287443f815a04ac38884450c1a13e428784e71a6104ae056867509f211140958537081610fc306860f09d22bfc2978d3108864c1a29bc415082610445a944e9ab6a05646d5878d0cc61224437820911861fd2095c12b088a102c21f80ad0c22183c27c8e370ac613ac698412b888a102c05686110c1a183c27c84e9162204ac29b844d09ce143c24092aa8a6f111405684f90a6e1c44698453789f21844205860f09d22c4c5888445087e38dc18e95b509ea080c09580ad1a62583c2b384810d6e382a095c40b0c1e18442748b111626111405684f9025614dcb5584ef0e2256d2095c6110c1e04ac70545378c1e13a42058611088a13ae2218f7489d31114205843f015a183c27c84e90b7252c4388852f0b122bfc27585b310dd13ae05686e90cea48da274c445081610fc056860d0c1e14dc0fe820909d613a4ad685b30fca1d642dd852f15fe224c6ff45378912111420580ad0c1e13e42a185370fca1f9c387878909ea110c2af800f0c9a2b6421786db0b5d157e20980ad0cea198a29bc60d015a11142af84f90a861224209840b087e183c38f86a50cc61a0429b86b71bfd1a96205843f0c1e1a9238fc60d015a11142af84f90a86102c21f860f09021a9629b8afe8abf1c442dd81fb03fe59d4ad64537888a02b4306852f0b7607ec0ff96752b5a19d422284f909ea110c2a184890826102c30793070cc51116205843f015a1844309860f09f238ec5858b091c6614dc2228e410e5a1e2439d95b5297a1224331855f0d1e13d22afc60f0c26102c5858b09087e38cc05684451c821cec39686111c7613e429b87892b6a52f424486630c1a082434544458f3214dc21f840b0c1e184c7198b091616184471d80ad0cea157c65392dd033616d409e844503b6193c05686750a6e102c309860f1c0e1b6c35b869f25691116372860f0c2613e40fa84f517b211147ce45b58f1a198c24485bc8abf14dc205853d8352184c3078e070bd202f40628ea08a6f02b4205843f0c1e184c71986111c7617cc2fa8ca71c0e39042e087210fa207a43e587a512822144aa08bd8881750e420585370bda157a29bc4f9015a1b94309843f081618447188dfb287217bc3068dd90a7a14dcad6453d8cea111e356873e881750e42e084f9253a4cc4a0681f303ea14f49ff840b0bda31fa205c4f9253a07cc0fa93ff0a7a503422394390b8210fc3088c7b1bb617bc6e2840b1bc114f627c929d03ea150c11681f7088e50e421f80ad0c1a14242da86a515a22b3c37286750a791a96a1c844709f24a7411685b50a1210fc3088dfc8b6b142405686110f9613e42b185ed25823144476884d19ea35aa223d439015a184427c84470ac615b42f692c11a624a749988b89088608b459c8ba517660de46b995cb1ec9111e21f80ad0c22183427c929d03e607d40fb8bd10cea16d221fc4f9087e18c422380ad09f21eec9554447815a15242238761063a1cfc386870f087e13e4372860d0fea14de0fb929c887f111c3b0843f0a9202b430886130c1e38ec49b85370d4a329c359873f0d0219ec35b8e068d671c3c38895d28d4b184c3078e410a9218342f38e510dca1a9229bc937088e1d842a480ad0a6e567432b867b0db514de0568675087e184c3078e07015a152449b84470ec21cfc30684f90d661b94ad68537041213d2359c937088e1d842a4871f0dca1aca49bc43f0a92184430786131c761e2405684f90f7e1ef449b8e070d6e1a049cf8905a61a24147e54937acf61c442dc4447888e184c21f860f126e329cadc80ad0e6a39042f386130c1e02b439a8e410e421f440f487cb0f4a250442895a717b1) (ReplayFast.packedGroup 6 0x414087802703da1a04319863103e2203c09f87110ace1cfa013c4f9007e043caed81ed015a04143409331004e1f4430a81e903c61f2c30985ed024a36a46498167063a08b407f4125815a0414340803f021e17b4219800b004e13e4092929d01fe1f743ed86570e2212546204125820a02b4340803f021e17b4219800f001610ac93884f92bb607b420780270e421f4430a860d03d2078c3e581f103e607dc116862f26e2049421f8158824b1e3475885bf0e22567433187510d7e1fd2087c0ad020a009c30a8611025649c46f9810f0f7610fa087c105015a04ac2b687cb03c607a430886150fa2009c01f842b0e42043a082c03f004e02b439087d10c2a18440f481e30f96122c0928dd102560414087ce29021e18e2082c027015a185430887bb1be604149908426821f08a464a8bc70b82043c05b8df2825713e4b20803e824b02b433a84f9007e576c2458027015a1f4430a81e903c61f2c309812b0ca203fc09281f3045a068c649937118f1068e27c803f03da009c05687210fa218540f481e30f96059c29793711b9a375c3768c2882cf13e401f81ed004e02b439087d10c2a07a40f187cb0c26388c61f86ed02cd04ae27c803f2bb607b49988027015a1f4430a81e903c61f2c309812b0e1e1c440d18da919260c742f684e6863b388c70b87210bce1bb461f93191c424b7c205837b1ae1068e056870d0e2200fc0138595259e36da0acc1a3190504ae27c803f03da009c05687210fa218540f481e30f96184c07f822d045204940958ae715ee27bc4df852f0dda2b8a095c4f90c261f2c0f181e90c2a1f440568027007e049420a80ff03e207b43c6866302b217b4297812b0d6e37c20f6c8090bde18c20acc4f90c261f2c0f181e90c2a1f440568027007e049407f822d03ee1c84306873f101e18c42d481590346041435f87f50ea2385c71186ed187d068e6fc8c310dda37ba0acc03f101e08a40fb80270c2a18343098c930ea24bea092c0ff045208b40f88721024a04fc2f6873f18a2385c7118c3f0dda324a09fc5bb0fb618c2092c5ef254503fe94e8633023e1ed42f6873e807f009c05686150c22184c3078e251c3e2bbc578831d02b200fc07f844b089258042348125027e310c0d1819f02664d0a0d1c6150c1e009c056831d02b203fc3098e1f007e1124234844b2c02049409f8c4302a2068c2ca870d0ea21cfc5778af10c2238943c687bf0b75068e309860f0c2a009c70f80ad063a056407f803f089211a42259601024a04fc621815115e22bbc30687110b12198c0d1873f1bda0d0c0bd81f726f1068e35680fe827f18543078e1b192e1c843e881e903c61f2c0f686ed0e6a38b2092c6150c22183c7128af115de1e343098e1f0fa2078c3e5812518861cc409f41258a5e2bc4577872102a24d1c3a88e2b024a16ec2e085710be605ec0bf8e2d04560dd42058dac824b068c0929342827f183c30a8aef15e2198c3098e1f0c22389429792c11aea1e3439087d10f96123c21d8e2b2a2224b44918447033e1cf409f8e2d0aee17043d2444795e22bbc3c685bb0b8217cc3d28e2c887714bc30687510eea537472581fb256e1b1c2df41ed8c2a183c70d8e2b0c26387c39087d503c607b43e581152df60dd42478ecb1aea0cdc9664427890213b47bf419f8346067a0aac039167503fe30780270c2a49d46e9403f863a18543078027007e37ac6e9403f8c1e009c30a86131c3e02b401f87110e1a164201fc60f004e18540ac831d15e22bbc3098e1f0c22389405680ff084e05542198049007e0cf40bf41558c2a183c3088e250c26387c5778af1084e386ca668d75192e1c843ea81e303da1f2c6218155091e5bec7154427884e2f820aac60f0c2a184c70f94cd1aea310c2478c970c2238943a894c32a02055470d811508761dd475c443b8092050207fc60f004e18540ac8c97063a2bc457786131c3e184471280ad09f211dc22380ff02a2522c04394c30fba1fac5f0843b0e7d03fe18e80270c2a18443078e2515e22bbc0ac8c9709f2111c3c6847700da184c70f94cd1aea02b4621848f01fe1d449588e2a81ff18543078c43192e184c70f86111c4a18342cb950103e6080c1028e1b022a4ee47158775256e03fc75c448f87020df424744478c2a183c3098e1f299a35d43088e250eb24e4c3519501188638ac70d811519fd05660ac865109d1056627584470c2a183c01386111c4a05646fa85f7063a2bc457780ad0f1a198c3888e8b262a120436d8fbe89d7195c274c6150c1e009c05686111c4a05642fb831d0bea1cfc223848b0d5a374a245c0271ae658045f14481897212c47444447863a009c30a86110c1e38940ac85f5086600fc00580ad085649c46fa85f715e22bbc2c5878d087e3ac47458711088d113e0a8844d844a05ea21fc86b1f7d056621f831d0c2a183c0138af115de184c70f86111c4a056495a8045086657545f084490f190566056843f0ae6185430780271bea1844712831d15e22bbc3098e1f2b9a2ebc0ac93710f1a575448241598d66066c5788aef02b110fe05680270c2a18443078e250d66066c18e8af115de37d435b81598256193c3de86da82571e3424085bc821f52e43d24027815a19d427c812b0fba1134b6f810f02b210fc01387df0fb602b40f1860f101a2054245852f295a111424486631636))) (q (q (ReplayFast.packedGroup 6 0x442098bd101822cdc55385c508f6493a5e8cbc5153a13fc2098bd1154e171423d80b9213d2f462098415286e2cdca6385b714ee27940fe878927a22acc1528d0e979f04f42be4bcd9532260400f80110826503c5be89e501822a9c05b8c0e979717c459b4bc58de22f125e4ca770efe2f1ea1b8aa6978b104420980df09ed2e3e2078415171d2ece3a896de9743104420986e509ed2e3e93192270aa249aa5c5c411082a2e260a8859296eb103c20a9263244e154c8764b53854e2b8a59dc9a708b60064207801112d2023403a8b3b16a6406c2a98fe296a7153c2a58fdc9677103c20a8fdf204e156480b4b3990262f7a59bc19b298d2cbe2f185cb16312bfe4c082fb14692bce18382f912e12b9e207841312962b42571d49928863d6a563c5c515a12ad600f8011018507a633681e8952f0e643a9836f03e6491251bc77f27a61fe439288f92ded23ee47d8b64937f0894a7a49bdaaae45224a7c30506062e724a3d0432091250e01c940a872f20541cb93128f6f0894b6047ad8f6e1eb43fa4937902a5a5a2a2c7190a89249640993d8815b06242ef80bd0159246e2e285df0bae327a398c5dd0bae33f235fc6bf0d821fd225bc731246612dc8464905828a0e04a8348fb860e335a478d68d168123b605296b891a30c1c668468787221a1c11587dd2625231637786630d8a0bc2461c305060e336245bcba906062d9a449c80f281921ae89891410aa64302246c0d909192166091817c832f08940cb817c909b07d40be47d5a15e154485a4421896600c421047d1a7521ca23e5c7cb05fe0bf45d047cb9a420c245bb47bb8c16181c2d4857a8f6b5414305479f87a6025236ec6c50db91db627f8dac8e7719b4acc473589fe33da16dd16905b64632380d5d901851bb638086ec8e6312bc8de472d96b60dec5ab471f8e3e0d1c1a290f08e3f451c1a490c08e03126c25390a68ddb4904259909c8dbb520c15c80ab05e51236246886e8d6f19c4a4b46b3a1064a1c9e792cd26a51a1e11594fc8d0b1b9459746658d8a56c22d0c14f2c61132e9d7800089171d74b4e448589164d4a204c6a70e9d09d613c827500c60bc21f1c03b00be4e8c14d93cb01224e6435a426384d20bca12fc7532af9082615b80d92c5507fe1bc9488831f128c254922880fb01f477481ff1d32097c0ff818f1d3107feab58f1f00fa3ba41608f3880fb01f47bb820504121f8c0fb81ff07e21fbc1f68347068a0ce4795817d0ef224f41318e992ad63c7c3598fbd0d625392131c2631e3e55a47de818f85a23ce203ec18f1f7a55a478f807d04c70b0c79c407d882e01f47a78263031e3ef474c95691e3e013c102820903ee07fc1a3834506723a9c7e28ec90afe3cac2ae83511aad098e774818f1f7a00dc1f184091e9e0d2476480f92ad23c7c0278205041207dc0ff8f3904fe0b6c1318351067a3caa1f1cee91f8a0f8c77480370ce2063c7de84171d320aac753866506763edc7cb8e5d0aae128c7394409882e01f41f1c18f04bf3ef4ab482c71e3d063e0c78fc504be365c0c78fc52ad63a64169825f868e3ba20c7c18f1dd2097c78f956b05a63a6212fc18f05923ba20c7c18f0aba0d14764418f8cd2101c1f783f30d663c7cac98f970d721294ab58e990062251c04d88b3117a22e445f883f123a121474084cb031e3b2447486b9009e08dc72783e304be3d3cab88fab0e0a03ec295902f0b421024321872702361d1ca9c879d0d0a564212fc885046e1c1c07c86431032097cacb418f809e08dc72783e305a63ba41998f4f0e0e190c34486870d0a3e1cb008e6b00a6001c07e818f0e4e1ca43fc879b0f3e517c48d46b3858a3ce2352c6510c921ad2351c61b28f91a0e1c682788d031c5c191465f90265032319c57f2bca15ea317c29b0de60bca0f0ca9d14320e1457a40f580765912077c0ef03c203d22fbc3e9028a21522dec1f7040a05ea2dcc7fd031617541ac45b38eae0c6c1b945af894a4a622b5c3db166e15ac5fe830507b22fac05a85af1896313c2f080c50c1641da2b5c56b0d5e31322d7c56b189a08bc2d783af17f916be59b95ab181608bc31c8c2b07b22fac13e807705fe024c05a80c51fa50ef63e683bc8ad716bc2b5966717f915ae59b83d917d602d42b585af2b56302c17d80c520e609f459b851b1856024c03b8fd28b5f312c1ec8beb166e084c2b58cbd1216212c59b83d917d60f6c1e68c4f183a17840c495a68b170bec06680f08ad713e459b93310ad6312a2b9c50b18cd15ae2858c328ac71b7408682de8abf002c15b454386120e149dd453d871a4a7a29bca99152e009229ac9bd13760092287c0fd1b85125e361849688570bf421544ed8cb6193436d44eb87a60ada274c2412165139e8f692030aa643620b3c16724190c76266831c891f148421b923489174b049434481a99a420c94f444b87e6204c37387f488931d4c1b744478cee1a3c23486b484c302240bf400584c6217c002886904c110fe40686fe88771b7cb57442b86ee09548ab4427990a380c2f08dfe808f011c994440b80961a0a18ec49b201657b20f4c5511f1e249481741e38cde54dc81741a38ff63cb20b3d23b0aa248d20acd5ab0a3904fe1439022825717344a64125819a2162087c1f3262504163a8859081ff23ec47840ad842e4fca01fc68f08a1009e01f80ad09f2) (ReplayFast.packedGroup 6 0x189448589231212225c5a89543059651aa076c0230032007c008853701da2acc0718a351302033454c85c109862aac110872f14ee2a745d081fd0c4a243c41a8ab5154e2a7c2ff89e5016e18a255ac413082a52ea553c5490c0603b41ef8ab294ef130c55589810e5e08840718a350826105457f80b90b162b8c41782a711b629dca3d8bc689872a640768ab317ae130c54e4a99956a038c207841315fe3c32262c4c528f51cbe27c8505152a2a72314caff01e103b607686d5153103b6076862909f21cbc54ac411082614a2314c0ed15562a642ee8629278203b45558221130103b607689e517962a9c1148a99152a17ec54f8bd7153a11ec31c8b80952b03b449289e48c53104c20a8781179103b63cc961701da2aac10b87fb153217a40d48799003e103c0088413082a2604060850b129618a4303890b286e212c4948a7681db2a640d4801f081e004420980ed0182487a076cbd7153a2a640d4801f081e0044209851b1302030454a80b7129603b423d8aa70bda5a1454f4bd78822104c372851909dd2f46390937297032a64207841317022a525e6c5ef119d2e0620c9214967702fc859468387b227721d7c22b2a190bae1b38278844f089c1d740e381c61a0c1754aaf82264dca53cc413082a29e4a1b8abe95474f1cad74a5d94da39d45854a119cea29824dac47b15c91a0e40a83d90032007c32c8653002202fc1e695bf057a4f440fa931312621f04af7868292630ce485948d78ffe188a175c0e305d60f644988969071a235c4d089310d0e25941ca896d0712104420a8e75132a051cad5899d0ffe2f144c684132a1a07c4a6389990b92062c8f991f91ed21354954493191ae2684ad5899d12ea0f6c4d289312a1a083c0fa822704564a9c4b4896504a6544c5f74931879a19641d086612b7d235e1d288d70032194ca8681f5254e1abc13c48d7902a1b9c1f9865d0cb20e643a9924503e207cc0fa81f9298e11249e887f507b60f043cb42eb81c60f6417548d588262be458c8b212a562b82424c40f082a04f42bb42eb81c6007c00880c105d5202e4ee8e7513e91f4e15e82f085d721243e99617119e202c3d783d10046006400f86590ca656fc15e81a704f24f440fa820b04064c4c1b382ea919f104c20a8eba909f142c27f8af09093103c209894b0fa627b4207841312962f1456695ab15b6285c18280b529be0f6c57047d3978a1f4c325865907b61b6a3e9c6e712621ac40ac44db89b617542f08b1289b727f42e389f889b313642f385e1160113664f985d913f9131e59d89e881c71b9c5e28a9d1302104c20a8a9901c629dca1b8aa708f62ad405c80ed88264272071c0e3155626045e28a9d153213fc07684c715662f3455a840f08261bec4a544c781da038c5558981178a2a7454c801f0022104c3c0892513ca030410980b70bd224a484f884908f6225c9fd94c7154d03b60718aab13022f1454e8a99081e1044209841509862acc0768213043227944da8bcb0bf65b3c5538a9f152a11ec20c920b086e2e2455144c393022a6427f801f081e00442098bcd0bfa17bc2fc851b13ca03045538a9f152a02dc23d8419210d03b62e083e7178a2a7427f80cf0c2a104420984150f02130c4f280b7031252dc49482a51092213c44b88f9104a20d4a1e814301da2a9c9fd82ef0b7e1f942cc8aa30292051c52e89b504d25b3c50880771529130e3c085c107ce204c5e28a9d09fe033c30a8411082a2f2c2fd8aa7153e11eca1e819311fe240c47c8855119e238449d814309b2136c3e484c30da64bbc28d8a950b2610dc55140e393022f1454e8a9909fe1974325840f0822104c20a822117a217042638aa7286e29dc07187d315661fec3c086291216212c49188d509a6235c557892913ca17d454f873f0e4a1e84252920e925302dc9f648d781c62f1454e88d509a6187c4c08a9909fe006400884110d5a1abc54a851d1422023c03b901c91ab2f442e08981178a2a7454c84ff04421f4c55987fb0c52242420a8413098e2a9ca1b8a77019e18545c0954b11aa2abc46b8aa3086e1ab454a48d78e825b7a46ac411082a1d243a38a5d1cea2a8a3e9c4150826131c553943714ee0f9c30c8bd10b8226041108bc5153a2a6427f80cf0c2a0fcc403928f0f1217cc4f287f50b7e2a7c05b818903e207ec3e98aaf0ffe2e64937806d022604540bd89b48fa7589c3a88a5d154605249b7862481c72f442e0898104422f1454e8a9909fe033c07187c909b6131646d89090c49038e4c08bc5153a2a6427f8bd10b82033c11088d501c613142638aa7003e004420984150c522e64484890b11b6212cae284db08be1f4c54a88d715664a3c060909c91af1054209943714ee17049f689e50bea2a7c356937f155d038e5e28a9d1302033c54c84ff04422f442e088d5098e2a9c30f840f0826105405980b713ca4b642fa8e8b15662a7c3bd87fb0c52242c49184c30da612fc90f91b30a3a11d407190148987104c20a84c30f42154492586fb247d131e5e885c1130208845e28a9d153213fc067847b11ae1b4c26388d591aa233c46d890f1eda136a46bcbc5153a2a6423d8bd10b822604110861f09fe033c2078413156a487c28e8bd70c52242448588db11f2235c26d943d25161f3c53b8ab312520f5c4f24bd78ffe1ab45574bd193022f1454e8a99003e)) (q (ReplayFast.packedGroup 6 0x4fc14d84bc800b23342088415000a45044e19134800b19c401b80052cc904fe466841521fa45cc338850f0656599208cc34f06a204fc0718307023225b209fc8cd003e196493b82bb21fa0b048a8411986a2221c09f88cd013610541bc829b22ee43f48b981190692431a443c09b081e221c1a7835122da198614d8660910f103c1f1841524461044906830b0136143c443929b153a45b414d809b0032004425eca2714164c8c356809087c7103c46684bd226104fe2078a19027e0f8c330939b069e038c1818abb153e46da55dc41523ad2a7e3368707153d0f8e09f8707119a103c20a927d0cda0f8c1a8828122822a7e287888b124e396a1f1c8cd21fa0a2c8af413f94321c1c39083750616233420a8a27069a2a7c09f866d07c643f48b996650aa255721f1c09b0c96194c35683e2827f026c325840f0ca61044209920d242a45b41f1939b08ea2f1409f4a9f86ea0c2c12983511416297e3a9836c9433026c2078411082a09f450c920d24460a6c8b683511387270c2874a1984fa1c1c466809b0cda28642a887271242249c44288670a1e0d44b32829b21f9286613e88cd0136104420a9235228200dc14d824b22e6217c1a88869153928560718a449387221c94d8a9c928b2a649b98b02919b555c04d486388ba133421088cd1d012186150809a8e3f116c04d80190022023a0f1c0370aa2078a2d2cad30a4b2e2c0a045238826105457e88cf298e2cdc2db8b0503e21f6c31a84d8897b0a2c8db44259642174458943418a160884b2f86248667103c2098b8124550c9e3769195242a128484640c9a4a2032490a84ad211908d692a8327242a12ac846418f803e004497440c9894a032209fca19099a487204dca9f031e2adc11a8375013604fc207841112321bec91482cf068244c211ac333081e026c09f841123da0a74898823512321bec16792288683103c04d91ed203210541a2834721ba05fc916857b0a450cce207809b203204fc54f864b0ca60d041468291050e44c48f6916d06660e4c35a4341942e063e04d840f08264854208834112321becb2a84ad211a063c4a281d92dd90d0600f8011153e026c2078985018602e484643378c9619643819148864f128c25e909c848b1feca92409b813608d654f813f130a0bec18380e31471032625f909c8137104420784150192117c91a823501360d1419383470672437c8f3816723e2059438585a4819308d40648035068a3f82064c235048a09f406442458822407c11a8415048a0a54199939b1cea2f1450f8437143109162099021082a4094208901f046a091404d840f123210147f98237153a1a24436882711761becb2a86690d72129442e84250e0a4d7c38f4235881e1044b0f8919027e1bec08ec2cf2ca9026e208840f123204fc292961f0136117c1a0409b881e1044292961f0ce20cdc08e834f0032194c20a9025201e1c2c04d827904f609f414c80e3049640441bd837910c6046448e8fe10692396c816409b882a409407e870b08264084208901f046a04fc32c8405178e3fcc125805910be206443488850142026c13283151ff63f5c16c83b52b29149608e834f0666149414e80c88a4b1044292845f23ce47c41a8916e8a4b403c80883511fe50cce00c8653052a09e208ec40f08220474196961e823b0c9419780370ce204fc199845f20220a2c1258865117620f42099021082a40941a780230cba0c8ca1b840f08223f849af811901f610941bc811d0946129407681a9128a59549d587c10c0d0cce208840f123204fc19383412c3d0c9e208901f081e105419a832706664dcc0b391f102fe437c291c16513850d0637d82cf24710cde01680371fd504fe54f9007081e10447f78337223a04fc8ef834b0682433c8d5817f02ca26e209fc01f027e09f420891bf00aa10548eb840f236e1c8433685512b4a2aec2ba9373027a4b544f480b520e90cde54f9007081e10447f7813f04fa46dc01691bf00aa10548eb82450ce228548d582a32a6a433c430834f1cea2af419b91df0aa21ada19bc40f236e19c420a91d70d6e092c19b85230a4a217c724919e90c300643298a5f04f6038c1bc8860942b103c8db8671153e401c2088fef027e09f48df8055082a475c1ba83a9071e0e841d38d8d0d6e2b1452f80ed137215442a98801043e5c2209fc0190c96194c50a8bc9223a04fc147915f235609e41c993869793103c20a8bc906820cfc8ef93570af62aea5e4c64b142a006432991ab0512457c35a939b04f2203407187530ef20e0c19a943113712f1eb1b827f2bb92a7e3588a9e970342d4253925296a31d043a396df15a52bfe5e28a52956717042ee85c5164a233c58a4aab881e104c20a92150aa2491a553d1b7094a471254fcd1500224ca400f80110df6030c8a44a9d8d12301a54cc40f082a29de9ab922b21e2154c9324a359462187c5e2851c9463088440189810c56243c41a8a3100da1ac454a8981146a0c1c20784110826526448c91c3236a129c55b4a35881e104448c8ab894632a545188acd060e02e40774a31819e0c1c07949e594e639d4587498189f214142858a95159918a627c8a9507b626942828af889870844312890f106a0fd407184c314ae18a44d244c3879a130a397c6d31ce1130e1088625121e20d41fa80e3098628c44be8629816a162a261c7fb0422) (q (ReplayFast.packedGroup 6 0x9960d4861f0c9619642078413082a15f430386db2dda428410b87fb08261054a0b80bd0ef65bd4a9241b18362130c0b585e10ff6085c9de8909112e0cac209841504ca136c0718a3d15ae50dca938a7c89b75a341c38adc84cb06a430f840f082a166c132811309b91346208841514c639d457442658bc21fec10b93bd1216212c69541b1898605ac19580230032007c00885350bc21fec10b93bd1216212c0d4861f081e104c20a8965125202dc4d994371392181c0c581b10af905ae195816b0c52269a0b5c32b02d6280409e894482d7087426187fb0656187c307840f0822104c20a816b10822114477890d2c524ef427c85c10afa04f440584db286e531c2db94b113c207ec3f289f12a961664268953913e905ae261832b082210540b58e7504ca18a44fa8147110e541a132c38701c603b41ec896913b2007c32c8011079a0afc05f82fb04c905ae0b583810d0629ba0b5c21d0ff6103c208841502d615f42e093bd121a24bc443890502da050c0a38a650b321d043b5416b822604f40b5814513b918a609e937289872744592862906562abc10e87ff0b824ef44868845098605a4443c06d013518a619589768987104420a8147028a2792195c72106562744592821d0ffe130c0038b37163218a49de85c515c118a6486892f10d225b2003c64b0cb21b6c00344c386562c943ff89d1043a1c8450288870b824ef4486892f12da0e1c07686290985221e3ff821d0c1e104420a888701c6295c1f589ad126625b41c08a731cea2c3c0a389c31212282c63280cd1349282e1f58b19298e06144d280cd1049270e3ff821d277a177c57049ad8ffe08742088413082a24444e39629163213e4a6385b7296206140fd87e515f2561c2cc8147161d25b63ff8411082a25b2443c7ff043a104420a8387110e25b63b395a3124f1d244f24887926a22bc1fd432b8656249c443480b882210543a387491015249e39085c1119a0014490822303464db419882cf22492486325801f0cb2038c15d86db112b23340174887882a044c207857686571c9c1954869870e1f52433cb071cea29a2430cba312151f561ec80ec8e4f15c4002833121ad0cae1a4832a8e3f038c4d6470b89f22a54385454bad9e152a385c9950a0a2ba2291c1370a451a263fe93f88cc30f941f580e3149d16765788bc5149d152e20784110a3611dc35893688a471cf49b944bd81c6292221cc99d016e2b6a1acc0230032007c0088534868711ec98d42db850609fc7ff4297860e02d41ac4265919a04fe02c911c8123031c8a4402f8efa419488e4007919a007c32c802e800b2334325801f0cb2001400387bf0db600be0ec83d3057a42ca003c64b0cb2001c36d802e80b3016483182cd2301016616082c720e900be46696ed2291001e3df8005800a0d2402c4005800a1d841a4865d0c96007c2078011082a15dc39f83df0f7a031c5734005919a103c0028007005e024489491ed0ce200dc09f4091881e105404883430aee1dd4581409186860166207841506562dd42a78559244500be003809b081e10542ba82db005e2a640ba809b10c24da2017c09b0a462c0c1d49368800f08ec466809b003e101420786530822104c20a826505b610e400391312272450489a914701fa19b454f85510e4e0d3c490829721fa1a243218ed10d7a4432003c26505b6001c166802f097a19c402c833b1531016616d809b00320044291805908b60a840484059882a10e402c4523813605d41d58944897b103c8db4007882a099421c82db0476026c00f8659080a103c3298411082612f4003920d242a488c91580fd0cde1c9c49088850a1e0c541a783b5052e0af48b691910d1251da003c2db013619c401b82a1000d12f604d8023081e004420a8549153205d40a081d50faa4232003c41508720b6c11d809b003e1964202840f0ca6104420984bd241a4854911922b01fa1c9c4908927110a143c18a834f076a0a5c15e916d000e464225ec41508721c7c02cc423116622f4442805888731c2c383926480b30b6c11d809b003e196420286530822104c20a934124a6499491d80fd0a1e0c541a783b5052e0af48bb919b000f0164050800685b70014466840f082a44a48f69203241219c401b870b0aa21c9c9a0892710ce046413e871e84cb0d240028415067a480c38580fd119a44a420791ed0ce210448f8809b003e101427384bd17661ce457d85232cca1adc50d885f08720a6c4348ed122d246ac16d82648a4746ac18182f7142912f6002841524061c2c07e88cd2252103c8f68671082247c404d801f080a12f413e829b2cca45a48d5885f0d120b04768918c897b10448f8841323ee026c32586530d6a11d48fe8a95099a2bd21c5c8cd081e00d40199130827f103c209841523da480c8fb920524f204fa195c40f0826105486e857721c643ac876859d0a96148a09fc4a31a2e3a1a002c8cd000a04fc0f0c1e105160a1487e41e1a23a0a048af413f800a09f418588cd013600643298411082609e49cd8bc501c60fd41818383238a46fc09f84cd239e121c37d9148827f270499181e0823319c4b324005800a221c466809b082a44748eb86712cca217c442850f069e0d44330915e800b233400f8659082a046400280e307160aec44a88850a1e45041609196800b0464443830b0136006400882f9000a) (ReplayFast.packedGroup 6 0x142a59397121223e4261943d0a462f14579936c898700142a582e30822105456881df15a639d42618a608a97170c563452385c6001457281df09a2130e1bd9612857f001415f8adb0a4613e41718801133a130ca2e452385c620040028b010b962a54578943d120622bc7b3899c857f2b6c58085cb01c6293c15f8a9515e22374341899c857f038c527801f076a196415f8adb0b96103c00884f911ba2bc428b899d1586106406180b91a7d13162909694897b104420a87470e92219a171c9a105c62c7456e850b000a2c0c2eb82210c4a243c41a80b90b16294c5e280e315ea0c1ca4c4425882610542df8e9f0b6d0b8e56e8bd715ea0014581840f08260b8c28d8ac5083210945e59687162910960028b0305c6146c56284191342007c207801114020304b6242e385c62f5c57a89a109fe007c20780110826484423d8b151796280406080b721110b8e0028b030832152c562416b8aa242b20b4c413082a1c6a002c00502d20b8c0b48add02d226842128af50a0a05ac0718a530a46273410c80050be62c5455984c4884b05a44d0816b01c6294c0668523139a2a5456e851715662b1403a834181720d020b5c169000a05ac171c763163905ae0b482e30b322bd40b584f915290b8e0b489a1019e212458e850502d70f941fa81690a46273400285f3162a104420a88032c2a29bc73a857d161a302450041698b3a21243308169171605ac04d870b132a01b4044822117aa287c4878915060a20d445780f30a86033425e416b800a15f40b48b8b0b3a21243308abd02d6265400285f3160e1ffc4fa818b0b921cf4171416b8a1a26520b4c169084a13e442486610046006400f8011124225944878221106a05ac28b809b138214d4036888682d700144248661082210544348e7512ca05ac4dc8b7f07b629ba38fc37f16fd1096208841510d239d44248661000a17cc20996ab02d2109438f416990d2104420a85930286212433080050e7a05a238fc7ff0046006400f8011139226bc4e085350b8a188c4868909125e236cb45947b0e3d2486b148bd512c921a642486610b3a00142f98b070826026c4908a9515a62ba427e886892431964329864b0cba271410e84f92c52243c41a826509f201b428b899515d22b4c443c0b9285119862ce800516162e2c4e58411082a39d45368381028a17cc589899d04321984420888702d919864ce84c30c2219844128193112b0f54545486988f64902393c40f0826252c56d459d8b3a148e29180048b3b00142ce8727109221a44e544258046006400f8011084a14d2434c9a712ca21a40118019003e004405b853490d317cc4e4950f134d0b8e171937290931d8c00247678ffe271a3b1c73d081e10542fc85748e4f00140a388870c520e1c9ed462987b603b20b4c21d081e105404d93730aea01b408985c102d24edc31345f38be6233a2cec0050afb17fc20784150e7a2f3a212c50b12c90ff620884150e8e249a1f1c0bf06575a4404841a3a2f6444c16491ae82d7197432586590ca6104420a87470e92271473a89ae812345ec88982c720d90016325801f0cb2103c008841502d604dc00288cd0aee17ec36d8090800b05ac00281a32dca0cac1f18425178a0ff455c89850ff63d9c982965087fb0e9c2128bc5171604dc32c83fd060e26844c6967306f625d41349383062e56fa212c1372dca2e2c2128af307fb1fec207841507fa4db445488ad0b8224bc488857d17561c8427c8501152a2bd43b18ae8884b28e417c936d0b82171c2f08abf166e27a21f1c16b084a068a195c16b03465b945648b8b161e2c94002832b000a2c943ff816b03465b941d38137134a10941bd8a7307c628c428e806d174207d495d4425aa8a03b21f1cac9134a546c48788351302240451a8a56834700140b58b8b026e103c20a81a3164a2c3c3ff87470aee15ec2e08721134a08849be93bc87171b7ca67432b8e8e2dfc4d241a3800a068c195864b003e196420780110826030c36d80c9142d0cae2ce87fb06562c542e3809b00da268456e8305252d0cae1c5832b04461f521c5c3850fa90cae3fd816b026e192c00f8659081e0044209832b16a2030c36d80c88657103c20a88490af617043908ef4834700143fd816b171604dc0af8549081e10540d189f514022754195809b0aee15ec03685c10e421c9c4b4838b00020884182929725724ef445c890d083e24bc1f195a2865727545008b8b13ea0cac11183850b4613e42808a9513e10cae49b80ec834700140b581370bc2085c00f8659081e104c20a857b0e424efc0d1877f0da6225415e82bb286e038c58a8a23036f0e14b46400582d604dc2078415036e15ec00289fd003e00444ce80bf016a0cc483e41b78c521f520b5c16b036e0cac4fe8425162616762fa8b36884b06dc0b5832b13fa04f45908b1d1396166c56d842517a21672341c4f9152a213a314c99d09862b6c590864b003e1964207801108261b6c06190a1290916764fe88690efe16743fc8767125a248c36a87a08b3b104420a87470e9229722ccc9a115ea033457f44dd8c26184458344db811a026a0dbc16b036e0cac56d44c3819e03342ce432b8a96099604d8019002202320dbc1a90c96196420784130db65bb406441b187ea24820b5c1b1098605ac19585e10ff6085c9de890b1096099408980bd036d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c9432e864b000a02b439f80e30e8e1d0c3a284bd12ba04ac300841324a611ec5eb84d08257101420784110826495c917923d08f611f420d841910b610f2071c1b902d2178c32e864b000a02b439f8b8f0822105473a816905c606e432e864b000a02b439f860109ba178c3fc878107ce2f5c0958aed03be245c36f8a4b01c6266427f853483bf1c943fc87812ded04ae2f187250ff204ac574943d11f224ecb5f412b8bc61e042078413082a14840959225249a23e4252893b0f4106e617181690cba192c00280ad0e7e104420a81df057e2f2c5688ad70e4a130c73a81b915a5130e0028ad102d2077c15f82e317962b5c530874901fe2b4c5c585cd0ff20d641c08425ade224b449196be866f0dd49d542bf824a27b20efc2bf024a0b8c0b489fd000a27cc39284d90ff21e040ef8c6b0f4a07760ee928483bf0494171816913fa00144f981df01c60a9c4ec42bf800a0b8c0b48ad115b61f540efc781044631aa07fc4c501fe04aa0b4c0ad15c202b42088415066e39d45878125140a0b8c0028b05094e05a458c81df129a148459088fd11e6548c15f43fd83aa2a620b4c0ad000a2c140928a05094e104420a83371cea2c3c309816905c60ff41f3841317963a2c2128b210fca2be43ff84fd0c4624344848915125e245c45786df14ae038c26189d12c0a28ac2a189a48987088c3ff83872919129e2e08b37165d0cde0568a73024a28140b482e307fa0f9c19b8bcb166e2c842e0860f0ffe2b842128af909fa188c4848915122e22bc36f84a714ad10960568125140a2b841718bcb16422f1452b852313490cde0568a73024a28140028b0505c62c6419b8b21084a172c57044259632109440080e317ae295c5708af911ba13fc4d24425884a295c26186df17ae2be2261c1930c2205a41fe83e712922284a2b4425978a038c57c837b084a22941fd821f1349109647c943d15c10cde0568b19032629cc0928a0502d20b8c0028b050b86077c58783371212245444b83bf084a22bc253c0e306f622c2212c2a714ad0cde313821d171627420b4c413082a1dec3c18e8b163104960d4865d0c960014056873f05c6008c2078011082a09940928609066e05a456b8ad121e628dc2d24169866e1e0405681a9000a049430482650cba192c39f82e3003e00442128afd02d2123e24780c10826427c5eb89b4891f02dc4c84169866e0b8c3fc87810312001458082171196549436980b302d110963fc840f08261054392925724ce48bc3d284a70aa62de44a04337815a06a400281250c12099432e864b000a1cfc5c78b04857f27445c58b0f081e10445eb96cf15f258d4564426584ca17a42f28b0484cb2b842f38ad0824b09940d4801f0022104c20a87db024a16da132c265057e531a132c26503e218d415fc01f002206a4092c0c1024909960d480ad000a007c20780110826182c212877b04ca585c063894a84cb0b8c0028adb15c22b4410b8c6a82d3001405681a90c160b8c20784130e4e2b9c4a5821718d62b82092c8cd066d02b60568415024a4a3c4b48bcd13fa088417187ff119e17049de8915115e1ffc13240ad824a2f341718169015a2b6c4c487ff18222454457826587b63d9c07640ad85c602b44008628815b0f6c0768125119e170455a8185179a0a5c056899c82d3049455a8185179a0b8c0028b0115a226443ff8572824b0afc2618169024a131c002851b15a2104420a8ab704ca2e2c2478ad2898f049415f81b397ae2b32092c01f076a008c26381a9034e130c2e9816909f2064c30882bf0c2e0f9c00c8bd703660fb4ad5822f01c208340a18125287a2374481897110a65502092c98d1482084c05b82fb024906ce00f80110352030428d8bd70ba60014207841501da158c0d9857d131a2ae457480b708321484845457d8ba650f448188532b51158e2e98598898f05a427c84c3057e0b8c00284c70b9627cc1ee8bd701da2b9440089910a6b033ca2e44c782d213e426182bf0a6a131c07180ed07ba276446e8bd713e114d600283df13e5131e15f93f705c620040b484c3057e00142638b8b13ea253448188af1ece25a2263c0230022050426387bf1531131e12e847b13e21454263425d881e104c20a92172492154c872416989860afc4048005003e00442088413281e158ca60863701da07d411680c109e214d40b489f313e225a42e5847b09fe490a0b4d4c1000a174c0b4899115ca02dc27f90a882d303b42e982e30cba192c32c8653036609744e2816913810976400825c8a6b0b8c40080050046006400f801115a227b429a85cf04bb0e1c12e4563857e130c0c9878310120b8c2e0857d17ae2b342ce8a3d01aa1f0415383bf113a21fc2b186fe8b3b503c4f680e310020a5c4c4457d8afa0afa0d9c0ed042a0b8c40081930822105473a8b8b14de0fec4568851114606cca1e8115138115f6a07840f08265bb42be459995ca50f448188530b32291446e84ff13211666ad480e28afb1f0490f416ba11205ac85244c3800a2bf415f83b505c6007c32c840f00220af4261851b1332030c55f8ad70172106482d82a7149641bc2a5c30701c5130ea0789f903122b5c2f283db01da200414b8998857f0b8c15f8b1315ae1ffc4cc850b0442148c3158a4b122a038c4578f66857f0afc26186288a47142c1108bd50172243c41a858a8987) (ReplayFast.packedGroup 6 0xafe216817a84cb099489f91c7093646e2132d1c323a2128c8da425d800a1e3c3c9961a83bf146498c41b9848609043ca83ca83670854109897e8363085c2ef850b016e2e620c7ccf918c63354b468cfc82d741c48d984bf239105a60b29006813719b4211401991560fda008c8031a49001600886af0009004600c801102d2023c04d41698d5a00120b3c0cf0a0a4eccb28412b816a038e153905481830cb454b40ad9dbe3b3a011c901288624fa00fd2951201001e3a98370800b007c0038a7d07aa007c570800501c617340b44005815a197432580050e7e038c17187251f8605ac01180c109a61fe430a801f082210543d2893b122e1d1c3a48a11003e2b4a060c40f082210540b340ad8efe05a2011c0e305c60304095801f15b602b40118169803e001c209841514fa50dc56b402385c6008c07185d911ae242c49187ff0efe1e92095c01f0365038e00f800515a1008e00f800500462b42060c725015b007c57040238046099401384f90cba192c002873f003e0b8c2088413082a2b8456b87f90e4a1dfc056852115a639d4b558b8b14c22b341ac83e90e920e042679550815b10549324023803e001c2098415286e29f200fc00705c6001432e80230c96103c00884110826105405680e309f22a54095873f02d2007c2cd943717962a44540872509f6488453c849b06665b3c2a9814121cd007e05680e30cba192c002812b0e7e06e40b4801f102613e4a068608803f13e400f840f0022104c9a583412956126c060908e82d30014056812b03721974325873f01c613e454a800705c6103c2098415031e50dc30088d506821c9424d922e8257038c27c8a95000e00142098415025605a40c794370809063e54584fd150105a609580e3015a001432e840f082610540b4818f096606c4850909b2b3a154485141b181c613e4a0796ec831f104c207921502d3038c27c940f179a04ac54a80ad000a1974011840f002210442098415093612841fe90a1210a422cace84cd21262bb42aa852120661494574412b8362038c27c801f081e0044209934b0256503c060909f0936423a095c0e309f22a54427812b09fa2632095c0071129038e0568005057e038c15f812b015a001c17180050cba192c2078413082a05a439f83410c02182ca1b8a910e4a077c926921b26ee154c0ea90e682d3001c056812b04ba0d042078413082a05a4909921b0aaa436c0c79087017a0f541ef89e082d3104c20a8169249a1574870818f213612fc3e0924a82d3103c20985510aa6439c0c787c102d10d062078413082a485c924855124ad097609580ad0f7e0d2412e42bf8256104c920840f08260afc90a851b015a10640038a79003200442908abd1716136a132c0050cba192c39f8aab02d7104c929412b803e0044095816b179a2f2c060834082d704ac5eb80ad05c6001432e864b081e05ac39f82650e4a585cb1643418c96196436d834084cb2c6423d8af882d704ac05680050cba09942fe83fd06820f3cace847b02d627e21fec5fd2dd90f3e5eb85fd13e202b4002865d068256740b5c0bd0df605aa1a0c40f08260322132c01f002224940608264836302b400380050b82172c2f281b9119e2a1c1eb89f8825702b4002812b01c7170407188cf037104ae0038413082a06c4a1b8a8b025610542099437000e4a3c4f08217156a061417187ff0c46242c4258415082650dc4f080bd036904ae1718007082a104c0d89437015a001432e864b0e7e2a44392812a836306c454a8517015a001c002834115162b0c20c83cf07fa10161eb860287fb2a5428b8ac3003e103c00883d713fa030421c9682879f02b417180050cba192c207873f0c021c8c5904341836202b4002865d0c960d0439f8601171d0d06002801f081e0044209834101860f5c301823486832e840658007068225f20d8c007000a0f3c1fe8a8115da06c430183d70c0106c617187ff015a001432e864b081e101439f8af90e4a1dfc0d8922e880b001c1ea8a8087fb11ec4cc847b05c61ffc311890f106a148c05c8a4b0a9652621a0c09b00da0d021e7cb1308f62bc2199c413082a493424d925c857f1054209924684cb103c209823482d7103c20a816a837309942f184a7140903b68f085af238d038e2eb85cb162502b617180e31002001420a8413000e2a0ca1b8afd015a27cc0c585d3052e2642056c005015a2c1400383d71505038e00280ad160a001c54183d101d902b600280071506038c4f980ad079e03b2056c005015a2f5c572899109fe0496067948481c702b4002800715061e6420a8413286e2bf42e8801f002206a4304848e815b00140038a8305c61fe436a8415082650dc57e85d1160202b43b3890b12462242056c005000e2a0c1e989f2800f06e40718005024a02b4325801f0cb2103c0088413000e1b6c061894a800f001c4f941df8826585c92c41b18bba126c25288612d6905a69189377243612b4849412b83be2e3a071c0e3037205a42f182e30e4a049432e864b000a02b439f81b102562e3a0d8c5e30ff2202c4ee81b101da0dec21240e3837205a42f1865d0c960014056873f171e038c0dc816905c61c9432e864b000a02b439f801f00220afc5e580c706650afe0dc816905c61c9432e864b000a02b439f81df8c1604ae1fe833281c7104420a8e75069e06e40b485e305c6)) (q (ReplayFast.packedGroup 6 0x8fc1208883155a1abc507825506c2452c8aa83b706b5220e16486df09861fec30783eb0e9225244418b4691ab0f64268439d85920fac121823f09160e745508aad0e8e4e245ea4419816a2d4a107c8d511ae090411e8419003a003c05f8d7f0832007400780bf10260b241218021002e196c12086d30f5e1f0424a863729822df410781f107962374565898713d614dc53d80d5016a21d246ec2c911ba259c4c58979231e25fa46ec2c9048202e483082a714fe29d44588a8488331bec20c48d791aa0074276c00f017e0f8e27683e291ab08f4120961927ee06e2467c74502f5233603495c6919702d4183942a918b06540ed46cf81621b3c15d48b1819e0c1c10f80b928ba11ec07887c9290220ba450c0dd004922561c893ee911f0c1c5ae488d8152221e02280c28a5b03ec2964869a05648a4231925e90cf1a9c12e878d034d218e348823f0cea1dcc95b95ad0d271b3433141978d2652ba002c005032d218600288c490b70014a644409800a102207ac00501e9055600281548b6b00142da478d800a1e32427c0052cad067e002819e90930014a3a4195800a0652421c00527011d3e002874e824f00140934817800a5002405c0052c351f660028b948fab001462e47bf800a34ca136c00504d91ea600295b48633001418c47a7800a51623d2c00526011bbe00286ee8f4700149444081800a02023d0c00527411e0600293848ecf00149464763800a4cca3a5c0052009054e00281528e8b00149484025800a0092331c0050cc50d7e45488a5111e225c1af47438e860b04a334743a2160b0c822471b8e36412a393c2cf1f811c8e48e92b9267d1c7e16682cf21211c6e16682cf21711c2e121823f0726297a018c407084200c49f046d5848608fc1c893828cc30b241538a590daa0f4c0d283cd13b6299c3308a5a8dab29641ea8a708d0725544ad85b912bd198610a85d50b720b2c787465d847a090481e4649840604bc0be459d842e16722cdc6490b35091610b82448cb31ff4a1243438ba20d0a329c66910c5192e3a4871e8c5349d45c84627819e4f321b0c2ff06c1061e0c385828c4b200c5d542638dce098a311c81525dd112e30b844a8c2357ac16445fd814e535a246c6e9091910c602584308be7009c79a45e7804e3c6a2f1c0271d21169600282d905924e7202bc61100ad16763fd88ca8b37194444645838d92160a2ccc7fb0f5115f63fc96628ac71434a23454b8bca441229ac38129e114961bc95488a474f3cb2745219fb2446a274c23d0482440a26ec243047e05140a38a090916287226dc21f105e20d443d88ab127e1f2418083fe86b7220443f81ef06b61f62170c879263e0b8226cca750312278a268c2c905f20bec4bf41dd8f021ff4aa181dd28c9131e26885e1098d13464fb85c713f5131e2ea8b10898b29641ce8a8c89871dec3bf87810de90d76452887b115a0fac066821f127e0d740f744bd902658821cec243047e0e7452f44a789fe2b7a247c5d315bd11f631c860685fb0bf410a9464887b277c05a897888735554079442d8ff618aa056d61909da02b2212c98300e626da20dc1512985106611e801d0482003c59d4415871e0daa1fed5431e1e0ff2209c7fd1ecd104606793f88333090c1208198815b08f412080ac881f01dc03c8962880b02d42dc43fd932e06944bc42c985920fe611f824125c903fe3a580fe85930b2451983f907fa25bc10f84051a362932202ca3b12de02e41fe961907f2101420787c120e6007432d800f0a361464ae784951e19103eb0c83e2880b25bcb0c83f914760b24519823d0482295427694851afe033c28c8a3e87fb0b241fe8a3287f358641fc43fd860e25ba1fcca3b07c60fe4526850b12dd0fe627687c1100e50e21f1c23d09d10ef628693e6859324dc4d583e3140e0fe452883a107b60f6452a89d704220b244858bef27562932164c3f914a20f6c52a87f9079a28bc3c083d913ae0f8c50383a1080a28b449b89ab07020ef411e8899124651ac3d182c9058a444a1fcc3e30d5e281a1f1c937135610145168145077a0f34517823f06fa0f8c1fc83db2b4229544eb840f082a10448b5811308260ff220ac405145a24dc4d5837d081e56844eb83db14aa05141e68a2f047e0d2439c8a43022a179c862828307f9103ead089d7126e26ac1de823d225a0d2439c90bf022a290a1fcc3a507c71014516893713560df411e801d0482003c1ec83f9067a0f8a1fcc93713560f6c1ec8a5507f2275a202c38d048608fc087c36d06d61f7408743bd877a0f644eb43bd880a0f6c52a435f877a0d7a202c1a90486005c00e823f001e101420789ab074a297c51686af140e25bc05f808b06fa02d40398fd4882717042f0881714991046121823d0699103e77784058e42090c11e8a510e4a290c1fc89ab026e0e8c1a643f987f217a451d43f9842229443fc83cd145e1e040c48243047a0fe450383a1069a044c68886d514750fe61088a510ff20f345178243047a08fc1c4840507f228b4245838d148e0d340a38be487f30f345178a510ff20844202838907f25222202c7810312210442188971096248ca3581b505961e9a1fec21127be4e3a1fcc07312dd06e627690b2834b06940dc43cf90024fe21acc2290bf6076a1a0c7fd06060fe200fc01f2a510cce348829b26c50b8e01a866d2acd) (ReplayFast.packedGroup 6 0x6345018b1707b22ac4015882f106a21ec455820f85be1f247b3402b87b22ac416482a712c209440668233041e576c58f8879114a229c43d887705ba0d6c43a80eb05aa00ac0298342841f0b2427c835b0b15059e16482a7019a09040dc81670c1e179c28c8b1e82cf0b241f58243047e07bc0a18167082a29c20b3c23f0482059c0a2835306ae273c1d3914e83730b241538881113e0b7c3e7945682cf0b241f58243047e09041dc914d113e07bc0a28355139e0e9c8c340718f3208f41209619037101be00b800f00e2083c045806f02ce02b2037c20f00e228a4037851701a9083e30882c9048608f411f824102be1b54504820f13a60f4c0978a0d054e4324881914b22f203e41a891e322f619bc19e9184841f1b545048071145218444b582c90486007411f8241001e06a405a80bf041e0f341d18a0d054e415c826835120b101c6308896b05920074120800f07aa0f7c50680bf0256274a037c96b1352086426e8017001e022c30882c9019a255c1f5823d0466090410b89d307b20f4c5078a0d0be6104c15388ad114e3fdc8bf910303de21dc072806f00e206440c682d70687208c432866a842f25ac10c84dd0c220b2406683eb003a003c0d480b5017e178c10783cd10ae2832107c1a90f32283c1f085b9034a28820ccc2c912d609544b9416782ce103c212416792d6284c03a89a882c708b4aa641418a1617749f84115844203c206ac115059203540668167003a003c0a083d507be02fc0b189ef153629fc10980b5054e21d400e865b04821254565849f20bd058e00e800f01aa059c010801709fe29ec29b82c901aa0bec0b3850509f2087c164820f054e1f147ad887d1132515ca10818913ee07b44fd4141822a03540b3814107a6058c16480d502ce13e40cc8a9b14fe0c0432c88a5112e508457595db15de142c565419981aa059c0108017003a003c27f853714f6087c3fe820e828303540b3814113de13fc4f5414181aa059c0a08163894e2bda0a0c11501aa059c0108017003a003c0a084ff0a6e0f841648301034a101456a414181aa0b2454d830107c206944f78af715361014575411587b600741ec84ec81ab0b244c581411346035408a8967079a25e4a9382a7113a21fc7ad85990c22599c4cd411587b2035606a897f0282268c4c5816709f20454111865f133504564bf87fd041e25e40d28199132e1f6c3f381150b82171ca55899a822b25fc3fe84d12506229c491953f07f903564b381b312fe085c4b3814113461ff4164898b01aa059c01383eb003a196c24a898709fa13ec4cd89832d9e258c08a898f0bda265c1a1818b11fe240c4708853115e2154b82816307f504565b689870b82259c4d1864d001e152408a84330c1242840d286d31a2625e210bc98b02ce13e44c384fd2c82266a0a0c98b02ce13e40a0898f0a62266c27e89868283262c0b384f90042193400e865b001e152424a8987086613f427d899b1306503c5be96cf12ce2db40a0899712c604542f290a108f61f04872420f859213441538e972505059e164835d019a085c0b3820f073a0edc1c589e3100651744f5438b84420b241c582fb016a162c41a890f115651b443c8ab114ea1e2c37a43b795de2a2455481a5162222c456c439d86ba085c0b3820f05920e7454489fb016a06941e882130b162c4458f88310316131c42595a6873b00740b3800f017e0b241ae8217047a0904110839d13be0bec0d283d113ee280c3979508873b0884164838b016a162c41a890f28da0e741ed8a8e873b06941e88b168717088416480b51546162a1aec21702ce083c4b3899b12f206944cb85c9079a13449f8897e842f059c10782c9042e09444b3899b0b3213441ed89a284a30bec1644217803a059c00780bf041e0b2410b838b06ba09444fd82a70ed2549a128c2c9054e0b247ad82511101085e0b3820f0592259c4c5899b042e06241538f5b110221f4488889928ae1f14315438b82ce083c164838b15de27ec1538213016a3d6ca21858a87170b24066801d02ce003c05f838b073a27bc54d880311950e7616482a715c63d6c05a887b27ea278a1c5c2c907b60d7420c8a0286bb0b24120812b13dd0d6e05c8ade82cf0f640b342518ff62444b28416791aa083c0b3899b1a3e25fa0b3c2c902ce094468f8b1f15de0f5c54482a726a23d6c23c887d25b22264a108b1084a30b2454d8ab107ae29d415393511eb611e443e92d911325084552416785920334121823f06b60d7430782210ff6094454d84c314b61b7c1ce848b141e2a841c58a930c56059c4848d2305121ab42d18aac84a31fec164887927e250b445688a50bba171c41b88e310f62404565806d01660b2411e823f048251e49798f5b1ec655dc4698827153a094437d90b286bb0b24121823d047e2aa45778a6b0ffa122ca169425161202cc45688a5106e238c43d890128f24bcc7b1806d08f210dc560835d0506094423886fb128e2b621aec23f048629ac2458b09086e2b043588a2486b70b241f5835b15522bbc3fe86150dbe50b4a1288ad114a229c471887b124651e47ad8361144a0edc5448199034a1dec58882cb122e22442cf835c876f552c3a486af16350d6e68f822105922a6c1ad8a75034a2a94a9695091212243c43d88351eb60b2ca4c435b85921b7c26187fb0442183c06683eb0486))) (q (q (ReplayFast.packedGroup 6 0x3e42075cfa3093a3ea2071c0e31d4a12ac7d140e3898212a474740d58c3218749908fc109823a72069c6170c32034c6508c8b0b9632aa069c6170c324cd42a58dfe81a3086c5c140bb81221de2056c00b002602bc04581772331027e01c94a681231cdc395866280e30fb440a871880df420ca66402b839a0252013c29d2675007607d85530a55006633880370aa21f42007c56926b500060388027059201bc17f823d003a08fc120800f013e006400083cd07b226c44ef80bf087a0e8ca71904f0502024200cc09f004e0b2403782ff04fa090c00b823d047e0904007914b220645e4141828104923fdc8bd808f2c920cf419d845b22fa4614acc90c88003006400080b307c5000601582c90552027c038802700de0bfc00c80ad01760004068402b804e0b2403782ff04fa090c00b823d047e003c8aa911104aa0b6c015866081a3027c0388027059201bc17f823d003a08fc120800f01a202fc0e983d3218626c412a86d50cc1034681d904f20620a0419d832a8177027c0388027059201bc17f823d003a08fc120800f01760f4c05f903b209e41ec140833d065502ee164823f14ea26c436a8a590856095419e9164800303e401382c900de0bfc11e801d046608fc0078707062a2224445883d017602fc0ec81a9022e0004123855b223d02ee81d904f0492095c42e40ad92b225840d283d30d05027e013806f003209f400b800f02be01cc04580ac80e3009c164806f05fe09f400b823d047e0904007809f00e20a9c8a591031fee0954140808b22f61b541d18a5a80e3009c037809f05920bfc066821f00e202cc075883701a9027e16482ff047a090404f82832769027e164823f0482027a038c027059201bc17f823f048201c404fc2a7229501c601382c900de0bfc11e8241276a009c164825500de087c17f801904fa005c120800f05020fdc452889700e2022c1538ff680e30ed41fa83e1059208f412086d5025e29c4153872f2842077453385c10f6d01be03780191346009c13e8611059208f400e8241001e0a9c4bc81a507a60f344cb8967017e25fc3bf85d50e5e0bf2037c02704fa184400b823d047e0904007809e8033009c13e86110032009c13e82c9002e08f411f8241001e0f541ef89df054e452c8818255050601c44ed402b8daa022a00cc02704fa08f400e823f001e06a41ed83d50c2202fc0d9802b031213644bc843d00de538c827883505020062015c02704fa0b2400b823d047e090400783d50c2200ac4bc82a7013f452c8818199050601c636a808b1fed00ae1ed83d5005620dc00e81a9001e02fc013827d0c220b24120812b00df0b24066801d0352003c05f802704fa184411e823f087a538c4a88283209d00ae00e81a9001e02fc013827d0c220b2411e823f115a00ac06694e3016a06e48278a7505020fda015c8ad113e009c13e8611059225fc0378978804f0b24038802713460f6c1ea83df12fe25e44b3821503121344015889f115a01be9f194568057009c03889a307aa25e4121823f10a223d4037802b061a03f44b9848b0daa1c2c4c989632a46267a037c02700e2268c1ed84d105920f544bc82a7048609048bc402b8466009c03889a307be259c120823d0486254c00e800f017e0f6c4bf821505920f544bc82a7031200ac06980d100de038c05d8823111221b440c885f047e027c0a19589049618f418981611fca0d448a94161804e01c44d183db09a20b241ea8979054e09043de91848287009c03889a307b6134416483d512f20a9c274409f847a08fc12086d305a643d432e8351013e099a071d03920ae06bc089803301f249fc40c906710be19aa037c2c90056034406981eb004e01c44d183db09a20f7c4b383d512f20624153897f042a007400780bf12a601bc11e823304820dd419e838f07ee25cc453835f10ee0c3418780e3207206d40d7906905ae00cc40f866681c7009c03889a307be259c05e89868057009c03889a307b613441ef896707aa25e40c482c9054e25fc10a806f07d606e40158375074e0e3c1fb896312e622940a2887b03de1f5c16f402b804e01c44d183df12ce0f544bc818907b613440dc82c9054e25fc10a83eb048608fc120802b12e6038c8a68f11230e0d540f740e385920fac11f824101c607bc1ab8353229d038e11f82411df20d4478b402b804e01c44d183df12ce0f544bc818907b613440dc897f042a0b241f58243047e122c1b589930286184c0f7402785920334037801d001e00ac1ed83d507be02fc0c6802701c627aca2e85090d62279a071c3df10021abc4ff40d5854e033444088ad041d009e037802b07b60f541ef801d001e02fc0c6816704a20b2406a80b501c605844568837004e51bc0c584f9150a29ec28581ed15110586a12887907ee20045448a8d098a077c1bc89b0804f02d416480cd07d6214441b81af12a251bc036802703de05844d883a72e19038e05a802b07be007400780bf04a20b2412080e2831b059c12882c9019a0fac121823f048213644f18a75016a0a9c0dc8e7b20ae41340f783570286105452d4167843e084c4f1402b80e200ac10f821315620f64501402b80e20944037802b151e06941e983cd162e280c0c580b515620634456885102cd0636a1288010d5e2c8a0b3c48f036900ae03882510592033403780d5054e059c0c481910326) (ReplayFast.packedGroup 6 0x7e60698fbb03f2583474e41f98c32187425c84a11f823cdc7cd418d9f4e059c73780531dda105c3388477086a4e941418eb700f603940c68e9c81fb07bc0b38e6f00a63bb40fc86fb1e7a3f0414682d300f63a7425280fc83f311c47bd41efa80e185c30e86291f4d063630c861d093655fa0b3c45b03de501c1118f8a8237034c7dd8ee71e923aba029c33902361fb419c87e100a61de40b38201040e1f840fc87ed262624f4196836e82cf0ce40c6834502cd06360c68201052a082c3f882f309923cf20c6c3390319080619c820703f2060208dc20b040e07e41008f2a80a70ce4105820703f20804795805301a63eec29f8339040e07e43f6834b066a05e41b78f531cde3b347d78167005208cc22d82471ef6154c08d8351182d091e0298c1884670ce40b380d31f7614fc7d78ecd03f2081c0bc805303de10c41198f7b0aa630aa029ce6f0672082c10381f904023cac0698fbb0a7e3ebc0698fbb0ada099c2b8824706721524125805305123b340b380fb1055092e19c80d31f7615c42b6824704ce092c2a4811b881a186430e8ecd02ce4e9407d8c2500aa046c31f863d0c7619a441c8fc1103623a440c8f37088214b423f8f9a84cf116c0f7823384663e2a12bcf6b1e2509460698f831f75092e0698fbb0ada3dea124d2c71166221407c87072bea19b4963819311720e04acd4247848e00d40168e56848f3afc0148e60847b1a3c22c41678416081c0fc820102cd08ce737845f1ef5088e73784611f4d085e7a08f84842b576401242138c9e506a0f7c61b0c3a00fa0eec0350995076e01a932a83730a840ba8092836b09fc79941a58e0a1c1c0d28ee68367186c30c8f4b1e823e520d7c61b0c323d647a08fb2834b3dac76e4193a58e00d473b41679e5639bc0b28ecc82c3046433894492ce1050e1c28d7882633d2c7a684cd1e8d038e74e8eed059a3cf206ac25304bd034e06a85c10fd2081c3f0861703f21fb430c80e31c1604c428f8f6b01a6050c1ea83df07b61cf40b08d85191636843e1816706ea06941b78e111ada554c1bc8c3882cf085430b86191c161e0c1f387e90fda064c70881670d5e33b41818f2882cf185c30c8e0b0c3a37d430d8e070c1a0eac1d48c3919da051c181816707ed064e10a86170c32382c3c183e70c3a37d430d8e070c1a1d1c4008b43115a229445189170b4e133c26b88cb177d050e071861701aa034c0988f6b0a3e1864705861d1bea186c703820703f218340a18e13027a0f641e9877f1b4236143fe8193036630e4aa98e110e8e06940d783a7072233b46b68341029222a445688a511e6228caa5858709a6169a0d2c2070c2e1fb41ba837b034906ce1f286170c32382c3bf861d1bea186c70382070c1a1fb40a3821b02ce24e41ba8379034b0dbc6b64167915222b447988a303de160426a85a681a7034c1ef81a48263059c071861701aa1864705861b1c0e081c3f6816107be0f6c0698c8b1b4206cc089813706760cbc0988c3906de051ca2a83791ad906ce0b385c107be034c39e857882cf038c30b80d50c32382c2e0820703f208043f6861d0286069409e83d903b63684990857906621ce419e8e1106de35b41bd8f5d1ec105860c5819319160f5c6c241318c2e02d45df40e382c2186406a81310366050c07183db036a059cb0a8505177a058407181430c3203541ed81b5026206cc0b396150a0a17245a641b5967e31d20d9cf5f17d1059e0a187e10fd21704069873d0f861b6436b80d50c320de41c3838302ce33ac2e48c6082cf081c3f686af0faa35ba0b0c13101aa1f8430c816106ea0f7c0c8936703720e1c1c181dd0d5e06ca0b0c16107be03542e081f9040218640d281dd027a1ce40ed857f0d5a577a0b0c3d901aa058411183df036a38220b0c0d50c320f7c0dc413181aa18640b0816702620582107c039105a023a098c5c1040250140988619040e186ca778e692ab2509a0eed5191c2906e66cf85c71b4906ce67885c719d506be10381f902f90666009808e82cf0f7c0cc4161836603542e087e9040e1f843f680e301a6050c4f58161191a059c1ba81af18ea0e141bd8c6118e21cf496f83710f8609bc3d04167836603540a181670446561406a80e301a6050c0b08c8d036b1d1c4bd41618fda1ccc0b086ad06ea31d4b398c76836703542e087ed0c3206a408b85c901c6034c0d98d9f036a383439986ad06ea59cc6e341b58c321fa410387e10fda1cf43e186d70db206d41c2837b19d61f546b541b58c3258542828bbc8367186406a83db022d06be1ed8142834b035430b86190332382c70985cd1bfd06660cc85d90b86383a0ccce030b8e37f20c8d583186d06363f081f92625059e1ed8c7482c30ec4399414381aa185c30c812b1c26382c2ea8c8a8257045c64785c71911045e2e485e11c1d03f630c861d2afd034e06a861901a603ae07585db1a6d03ae64485c31909038e06a86170c3218746f98df50b92320a06ac0e30c3a186406a84911f35038e30e861901aa124424e84ab0952128c07580fd0df6038caef8f8081fb1fc43f086ff1ee6185c30e94e50a3a3a4a075c61d0c32035424880fd094612a407584711f0103f637d811681ab03f406a8117893a3e9a06ac0d50d863e6a07ec6fb01ab035407180eb118203f47d184a31f0103f625d84a91ee103ae07584b50952)) (q (ReplayFast.packedGroup 6 0x50fa15fd4a3057d0b76116815102f90b5e033806301c50b562b28f44855319c49d3426f8cda4ec2136c55d120e4cf404d426781be2fc212dc7ff2cde4ab44824259871e09b212bc3ed152e07bc0d7869284a336fc7f540718e7e1c3438786f70dfa0392001c00300e1092e00188cc813f000c04f42478006218a0cbc003032d02b600180ac8473000c476423780061afa119c0030a89088e00189be842f000c3d640058006001210ac0030d0104260018108841b000caf440a580060292105c0030e31081e00195ac8403000c93941f980064f520f7c0032c4d075600192c8836b000c9d641b380061a2a0d7c0030e2d06b600187a480bb000c02e41ab80064afa0d2c0030f0d063600193608263000c940412b80061dda08dc0030ec5044e00192b68207000c96240fb80064bf2072c0030fe9038e001820c81a71fe4b5e409780061c64b0540578e9e1de2029c003119a1152018ccad025500761e083172ab5000e00180b301c5000e00e8e9d0a92000c0698fbb0c2e1864a858ecc803b3a740c680e500a61874b00801d08ba3e2a00ec61d00a658040698fbb003a00c47a480e5006e00e43f886b72a3e22cc44280571f0a03ec77f823f00be0ccc0b3834f0a1e025c7a340fb8c3a014cb0081b480af4c0c02b8f9a812f040c10a4057803a039401b951f116622fc40d80d31f7600c40ea80530072063424d84cd1e0a460c02b80951df5015e01880530fe2082c0b382f100a6034c7dd81d52ac100c60018ecc803b000c0728053003a19a433680311d5e07bc769403180a6034c7dd81d500620a7c33f949e8063034c7dd8ef325c63bda00ec18d01ca014c30e9601003a117402b401d8c3a014cb0093030072000c0c680e50fe200741998167069e00c41198ee31dca3abc08d841d099a22cc44288bf0a1e460c76e8ed90206029c424403180a60a6c992401d8c3a014cb008031003a015e1118ee28063088c76a401da606014caab818d01ca08cc772841d25ce3c12001c01d09323cfc98180031e4639f475240039dda0d1c00e930308f2000c029824b1d520b4caab8ef6803b000c7e4801d01f603942a98201006a063402980d31f7600c425884b309363e8c74781ef25c608cc0d488212a3d00c67cd80e5003a154c01a8201083e22cc442881b0cea18740299601031a082c7c58f051e1208fc199869102ce0d3c79e850f1ea61c4c19a88610e4e3bb200ec24700070634072801d000612c424d8267006206ca00ec0e50cda080401a855d084622e448e88bd107e1c840894003800603943368201006a157421188b511ca22cc30e80532c0207e40c684f90c32007401881af1e6e04c479383050a2100c6072866d040200d42ae84231172247445e883f116622140fc805300da185c30d86190e0e1cec07c82e32b2e241c18a8d530e520fa410887f900ae4acc2ce8e3a803b22fc40d861d00a65804100818d0c361864121830b1e8206bc7c28f370ce606cc0d28f0504ae3c0c36283330d220c6c331400381ca19b410080350aba108c45988bf0c3a014cb00861b0c3200c400e800304721aec04b81a526063d0a0d2c18d09f2186c30c81b3230604c42668216812f03943368201006a157421188b9123a22cc44281f9080e1c1c39d80f92b2e354c39486430ff2096c5fa4003806203943368201006a157421188b9123a22f441f88b3110a034c00187070e7603e448383150e520844a704003803a03943368201006a157421188b9123a22cc45f881b0c3a014cb00818d04ae12640d986b9012e1ca43208f8b099a120c0018440812f00c407282010aba034c7dd82510352076474181da803b03943368201006a157421188b9123a22f441f88b311d207e4029806d01f61c14961902f21d21c8c00e8d5304221e74959403185a60b2c1038031034a1e740d68096834b03943368201006a157421188b9123a014c39495570349025e30e80532c0206340728097093206cc32995571dc5025e76c832d1e2500c611b80e50cda080401a855d084622e448e88bd107e22cc44281f9031a1834383873b01f2565c4838357062a1ca410883e904b206aca358031012e227a0d6c0e50cda080401a855d084622f441f88b311d222e40fc805300da03ec38292c321d200746a98723035a4aca103c2cb01ca19b410080350aba108c45c891d117a20fc45988850e4218740299601031a044c7c58653040e0ccc1a795f50366126412bc2571e39099e072818d096612c479f93031d49092e30c861d1f9a3cdc7d2424781a63eec7e4853f1f5d08ce0c680e5093612c430c861d1de63cdc7724223aaae014a0fcc0532aae07e2103cf0109323bea0fcc1f91dd90806072818d00a6186c30e820083f3063407280530c3618740fc820188b611747988f8a83f3039408c8865117619c401a818d266e108403d81f91d4a126c9818fa283f3187430c80d31f763cdc072818d0d6e01ec2a4855d09363d547d241ef853e19fa071c0532aae038a0c6c05328c611d47d3411381ca157401a8113082e034c7dd86170c32147c961902f0af618120b3c05f0536505207ed4f71bee2f042828e1081cb3decaac805280331c1400c405383de03f40c68f7b1f4e059c73780531dda080474e80e51f36126479f90b281cb03940fc80d31f7618742938bb91f9213343378eb727490806069960d1f75) (q (ReplayFast.packedGroup 6 0x1eec305878d286a190426341798a3e18542ea8b2b181a2f9c05a817885a31e342df858901c90b1630c82d12ca9081604a84c90672118a04ac095018a1ac473381d300720a84aab800107ae029c3be42018da2198a04ad661012905e65f38bed1a7a300a04ac36d005e14e404a415383ee08140bc409584021abc04a802f0dfa13e408685fd2ad6029c07292d30e8258cc26487090b6e0874b1f837508f10256357810d0d56000419c829500860cb404a81530882171a100c6af0d620fec08686ff102616dc162853906ae1abc350810d0dfe201c16285390fc61f74ab2850f0b460f4c2cc83a704020a8a2d1c2250056166400483a72df90b1635786b107f6043437f88130b6e0b141b6835786ae0be628382f88aa315441f0436d8b465592162c6af021a1bfc3ee86b107f60ce414a8043065a02541b6844108160b122ead10f2aae0ce42ea4659851a0a1c87f464d997e181a1b1c5450c760d8c1e5464380fa03921d8c6732c121ad41d886da8bab1754276456b8af629dc2b542018d220802320c207041615ea31fc34502fd18667eb8c6f21291256b08919288f30944167847882a70dac1b681530fca137405486d088c7186428f411d823a587a162c495058a118c809463d8d1e583a31dc3ef01ca136e07d84da8c3b0cf42bf461b8a8a1a8a304cb6f059e48e4230902a89a7134cb1e45cd80fa014a2b3c7e50c11007621792f90016003400e94d7069a039438685670b261d7a268c4d108be1734268845f0e3a0b3c84b4619868a185e29385d505a243ba30ac92b05a22daa2b4d13108ba44d22b2c5650ad211741aa4613a5a602fa2b6c56d21611846b44913c8c1f55a4306c60d05823ba2306ced7059a39e22f1c6cd0bc5182636884dc8c0b1e54b1d45f3a3260b0c85345658aca0b04166905c8bcf00e496d809e888313242208708818f02940634095812a029c27545698ad20b04166905a8bc70f1c15c45b7ad8e0c1cb5345318afe16dc53b853085af002496d82d68bc30b5c13945d58a4e0594168902a8b9b0b3489b45c7a31a0b1490345218f6214822e1c6e705b20b241f985b98dae201c36c87af0b4f137407243c38fca0f0c1b742ef91f60c0c1828ba680c70fcc17782f100c606322d1c3d3018910ce00984328b3f0fcc072875d0a5516661f083c12db9162e1b8832506e5105e4a784168b0f4cec8a4458185b20b241f980e505e6137434c82788ae31b9c16c82c907e620343a780e48a6f15c447d82e70a6e0c1c5948e59116d14de6688b5b199a14dc669418d831a09e22b8ccdb060e2da22b6c2cd228515a6b4791068acb4104161910881cf039c0748fcf05823f422a8c3250795151636084db8f1e198a219c0090865079e35187590cc506c60f381b0803b007426d435381a20c1c60f8d951ab20d4ca26453f8a0a366a29cc345067205fa29bc2212d3114ce3cf86648a6331ec6ef8ddd2a1e376a206c40d229110f633e8eb481a32ccc5cd8bb701a22e1a11ac235087914b616c82c907e60abc1e3802501ca044429985390ebd0c8619083cb0f26198a295c3f3032e4c9a293d34d1fad0ace15986628a431ee407245118a224d347ea451fa1021446168920686830d041c08d5a8a1f0f140e083e089f7198c3df820b022113de2ae855b244d13b686582c3206913a68c682c3210113763ad87570cc5136e15e84d98cae0c8a26bc6cb01c9135687782cf2181134e167886889a31c7c89944cf85b20b241f982b1078a198c07186a302b90236afe808d290600ecb2344cba0fe0b34893422385b20b2417282af0445131e3af80e4898b1b7417744c38eb61d5c260c6c50cc512ae02c904705864432254d131218215648a140af878a02bca4144a7802a023a24cc0430e01118e8f7846323fd12567fc918b08c64622248c6db0f0a198a247cb2d060e01fc60f4485817a02e45a54217846e085c36d42458312091223cd02b08f2481a18fc2f310b6080c055831f0579120e080921e88ff1d7c11b42eb8d320baa23dc0b518e911e60b290ee88cb46347fd816521951106596838707020bec685443f84a6013c0d78369046e198a17cc2f9060e0bec68e443d975a0c1c6c54433802a2122212c6e70e01108e0e781c301c5107e37c86b10416121220ac41506060c145cd441d8cf65c3a20ccd8f060e2ec220bc8d116bd10564478cce84471d1411144138a1601ea207c7b3040d103602295fe880b1ac45aa42f9973a0be45b943fd807257fa1fdd6cb060e0be45b843eb814a030a1f3c19501c50f963a587c2817f00041eb80be87c7497c89e82cf239d0f5e3a2883a87772e1c5db837b17350ad615a80248773448c93d91e4876f35446a791d2833f067c2dd43b18f5e06ca1a8c3512add0ea63ee87eb0dfd0e7685b9269235d0e2e15d960929ce523c21f435fa35644a413f916886bb449c8d4827f22cd0d6e142828b21f50d5eb17852086ab50bc059874322360b1c8bf4017802a005c009869d10cd0d4e62f8b9a865f0cbc313425d87de09740724351a8063d021a5d051050241fa0d0c1a1033a00921a1c3bb0a06143467b434186f20e1c6b7424f849e1b6a19ad30f1a82472424d91ba865f0ddc12a84da86371434008431583ea5102189d629260a540a187c7ff044201dc232430d824604cc2d242ff89121e44b5184f685fb0e44a3842e39012) (ReplayFast.packedGroup 6 0x13ea04ac0d1000619cc5aa840507f6091404a834525f2183c00183450d42034437986f90df619cc00084ab015e1b14b5885e30d9e198c0ea886f0d46114448c4095848a034400180952ad2183419c955702a5095e33986da812b091420280d1000619cc04a825709564b2ca734257848a025406884ab16aa1a8420283fb00061bcc37c86fb0ce6000436294e72d36178c33180130d46081c22b89192aae0ab2122cb55080a0fec26486a101a2000c37986f90ce600040b2834509561b14a7394690cc6004cafe863b0eae09ec19d82a282cb03440018245095613b419c955709d2149c0b282c31ff5091637986fb0ce61b14a7396b10d9e002c00995fd10de3b0c217891884631a7c379867310c2107c95340d1acc2000c37980d116aa576411895fb0de6576496980bf0056596c0bd423180061bcc0688b552bb2221c1f986fb2c1a590437c8673000208c4183824504b21ab434f84770766095cab993cf27a24b94291959f03fa167c20f82d106c61b043cb425981a2000c3798b552bb20fcc18386fb2c1a590411888870df219cc000841512321a3cadb8257279d091606880030de62d54aec83f3060e0b3c37d960d2c8208c49698887264a1be4339800104a20b04122869f08ee119412bc3f3015e1b142fe824b0cc616043519326848b034400186f316aa57641f98307059e4b4c37d960d2c820bbc20a88f70a0e105a068c0030de6000412b82592bb24b4c12280bf02ee034212cd62504ae0e9c35880030df65834b2094e904ae1bcc05f8259014618a424a425780061ac4a7286a10d5e1becb06964101661bcc37c86730002399c12b83f32bb24b4c15b8299098a4b94a6282b10a8a567cadb86631232081c10583d30a610ade0018257056e1bccaec92d30d62399ca7286af0df60a8c13482c5279e56dc48c848f040a46341608250858b000c3798257056e576496983f30d421be433980010d8a520c33183c1040e0d3215bc295008614cc972425780061bcc3588e6729ca1bec26483fb1232095c969801301463b0a12bc0030df653a412b8495067223da12bc6b100061becb0696410b6e0be41fd402b840623641794003805624dc001411da5b607e2060c2ef068614342808303173d000e0609149023a000c5aa83f30056095cb2d82d707224a9212bc6e72bb24b4c95392e503ea080c1fe817a823b0304001802b16aa04748a44135918622da08ec6e72bb24b4c05fc0bf007205fa060c02b012b0ce412c402b826a00ac0018095023a204419c932926260f34060800b03ea4e44375402b805604720acc2bd2b7e1a44ae8402b800604d41e683392676043404a802b02b254340fa82f1199203245fd8305166904d608e8003059e00ac0ac40958006035c015809502b2443a04ac00316aa025408e40d781ae0c1417b8b2a823b00ac8a44095a6520f342af402b80064c9404a82c5005600bc1f985fd0dce04aa015c003012a0b1408e8811262607d440880010d4e1a7437393d1254e095c015800925490476162809500064c9416786ad0dce024caec92d308f1035e5f982fb16510256b308353021a000c9928b55076604d404a82eb005e0fcc2fe82e501ca112c40382310a1e083204ac00301ae1aa45aa83f3021a5764183835307664c9400092a7298a4b940fa8203012a18e45e380c507be14da06bc00316aa0fcc08695d9060e4c9420a82b700061054b048b5507e60434aec8307264a531497295bf2b6e035c08e4353821a000c99282c507e65764969830708f2598416743079226179a167c2cf060e0c145fb42cf96620c0c59442b7a70e031433b81cd03820ada162c0032cc22d5212cd5570c7d091641482030e8a0bcc042829902fd056619c955708c5035e022879e812b0ac41e084dd06e5007605a824480070074aab800305364a9c06b95fb2291007600e829d012a03a48a4401d8006056400e914902f30a541a28315254d00760ac80030d62025440992ef0a3256dcad583f30d5e043435586a102f20a8c95090b7221e09a4135848f05ca134497c93c9085e0074005800d03f607cca6b84cf06b256f41f04179812a000c40992ef0a321ac4205834502b256dcad58179058a08120acc09501d3204cb19409580061ac404a862301d20a64a62815881d30254001930b052a4524b308095812a000c07480d1068a4522074c09501d20a748a440e9812a000c35086b122920a541a292a7298a05e41d6820508160b1204ac0030d5e0434aec92d3012a03460bf8299254e07d41018828812b1ac400183570532531435092a7075a0dd404a86af021a57649698001018a076416788c1008a1bfc3fb87dd07c6182412c86af0d620d4c07480d0859f047430e841909aa12a427b82cf067a49b21abc6b10d5e1aac0018095054608c408695d925a611e410280c503824ad415bc3f3023a134cadb8ee10dfa037c9e780e30bfa163c0724205983e0c1c59940958d5e043424c8003812a26f404a91490a7202548a48003012a0ce41a283d902f21322001c09522921ac4205800282f3185c2884003868e1aac1a2820507b60f34357810d102a1bfc27c83392a1a07c49d583ed052a025435086b100020d5c2bf851f0c2e15ac001851d0b6a08cc0bc801b056d0d5e19c86ab068a081414a832d021e0d1c1ed950d03e24eac40a83ed0d5e043435080010c0e))))) (q (q (q (ReplayFast.packedGroup 6 0xd320a9c69b299904fe6658cdb06f6341a09ac0031fcd049e346875e8223574415c407f80fe30bc609837b183d043e36b86d90e96169a073c7af0d821b6a06bcdc71a5a37246c5881d1b05034635e831c8183000c0d140958dda46da03fc07f06f20e1c6b3408d800604fa025c03521790126ac580491a523082024c34111d5000e00180d10096555c2554003800624dc024400380060ce402582c080070234025804900061be498981f527a2035c04a804b01a212ac02580030df2012498981f527a21ab465d80d10df64cec23b84e9065a420c1c48381021e32c417d8b56812b012c0688095068a12aa04ac08d0096000c37c8049262607d49e880d702ca0792046c08d07420122046c04b01a2023414a84aa811b0a8c0018049011a0f6c127408d8006012c37c8049262607d49d586b101a21bcc37d86c310de18a42f9404b8006012433983ed012a02340578401041a02ac0259482812b023400186c500920fb437986f90ce60004a8681f303ea4a9c3488663035e0254058c4dd06dd0256024808d2a1a08ac000800303ea4a9c34886730d8a198c04a804b02b10256953869104a60124ad580d100061bec00086b10d5e0e543178295048a18445b0809516de0b3484a84611fad02565998bb7170e57cc5da408d80060124339946900970f4475a404980061bcc37c867300020254025808d0d621a7c19d804927a24b940fe820301b64a942e1843f06de1f941e5812707c10126001809507e602bc02580c100920c340ea4049811a1ac406096cf00061bcc37c809507e60004339869f0d8a198c0d7812302b20bbc058804b068a034437d84770c222d847cf80490ada0444310822301cd048e26e943081cf000c37c809507e61bcc0008673011a1a7c362866304161ac4356813502b2039c4028b83174a17245a44111898a4a9c15781f50fb1030604686b10096025400186f3018210cc9bd40c1811a1ac416780010006025405886f90de619cc34f86ad026a012c1a280d10df611dc7cf80492c820bbc10e8b610182094caf982b101cf2d5c1818b8481831b1400084c5063e2f1c31d893d16b61d044bd40b18ce61a7c36286630d620fcc37986f90df602c403582e5083e16041e3939481630fcc26292a70a8a1a8c295408d8006012c1a2809501a21be437d808d082a02c49e793d106aa56dc0fa80c10aca3e7c31b40b18ce61b140a987af1d690236001804b068a025406886fb0d5e02349e892e506aa0a6414d82692d22039c1868b2c811b012c19d808d0006025402580b1061a18ba058c0030df6023400080950d4219cc3628663048a012c97c83450546246413580030ce6012c97c809501a2000409781230266009415780b107c21f0411a408d8006025402586f3011a10cca69408d8002000c04a86a10ce61b1433182450d5e012c1a286fb0546094c134808d25f22462046c00300960d1406886fb040a123c265934917362edc2928b8680970254025808d0d6204449e892e501b64a941c8817984062132088c0950096023400180af02f21be41f986f3000219cc34f86c50cc6082c0d7802b02220944358833901a208c41c8827b02b109461f9808702ee169410642318d3e1ac41f986f30df21bec3398477009a169442d823100d60bac156417980061be404a83f30de60004339808d0d3e1b143318207035e1ac4025834d23964ca418a92df00124a94953408d8096025400186f30df219cc000808d04b24f44972820301b61a449c392a5087e0eac224408d8096025404693d125ca07d4101829928b5023604a804b011a1a841f980030de61be433980010d8a198c0d78207074e0d32046c3392aae05e2025c09501a2000c046955900961ac435682cf2676094416083b30b8610f2025c08d012a034400186f90df60004025841504b24cec9e793d106aa07d494e80c080970254046955901a2000c37d86af00964b9414a829904d20d54b4880e71659012e0018095011a1bcc0258299098a09ee1ea843c809700040018095011a012c35086730d8a198c37c83f30de6081c0d7834c80971be437983f30ce61a843628663035e02bc3578339052a012c21884c5254e0c7c10180db0a590236046827b056e0b0606884aa856f0004358809527a2036c97292a500061be4379869f0ce610fc37d833923961acc23b42b18b863ad213dc27b00061be404a83f30de60004339808d0d3e1b143318207035e1ab435882b10866022c00594830c7613741d9834c856309ec00080030ce6023434f86c50cc61ac416786ad012a0fcc06886f30df21bec23b825100560ecc2d98367083e0ab631d939484a30944166852684f7000c339808d0d624ca4005948307aa3ad2046c09501a2000c37986f90df619cc000808d082a09649e793d125ca56dc10180db0d224e1c952843f0aca0ce4224425987e61bcc37c86730d8a054ca6b83c7001613140ac93290d224e1c123843f07260d320a9c3f30df219cc2b881b32719023604a80d100061bec3578153011a4f3c97283552b6e0a6414d826901ce15941dd9690811b000400180950d4219cc3628663048a1be41f986f30416081c0a986fb0c8229dc20c8919054210cc046424587e61bcc37c86fb0ce656dc06f93950c36237a0a9c6a1012a0fcc00186f30df219cc0008295098a587495392e505620abc1e0820301b6) (ReplayFast.packedGroup 6 0x6360f7818c817f02fc05043b98c9a15ea19ac3350d9d0d8e1b1947f20f10d8e25284ad20dd0d4e8db9075097e47721a0c56922790cd6a768100865f430c8ac855322b90c7e1a9912a861f477c8db855723b50b1e8919185058e41ea183c26d2221088e8d491a322ae46948bd8223234d022e897808a84bb203412e430186120cba17fc71b07710bf600192968447117411142ef8a1a0c3a136c03504d9045e2ef811685d7195c2cd42b387f21d9a158c6e905fd099e0a782fc84a300dca8f420d8db21b5c0008662840b0fcc10640238602008a0f0c2252949068e0019064832b13cc8414193a17a43241639030823b2e7429f8da081a30b9c676409986120042045c2b32bf60264049846f0d3e022c37986732396116c15980d1032a3ac40d1811d0666064c36280030141068e159808b012611bc8e58473013203440ca8eb1064d065637984ef0d86064e1ed825681a31a7c35686f30ce604741d94099856657ec049846f01161be404c931303ea2fc499883ed08e61ab433991cb0566000475880e702060c9c158806d05d613740d14099812611bc0c9863903ea2fc404586f9281a5904239869f0d5a19cc8e5845b056600040688eb122ea065432b86c510c2101404c419581261ab48ba86f90de618e40fb8673042e07d4239869f0002095c33182eb0bf2082c95393650795064e049847308de1a7c356808b0de619cc8e582b300da034408e83330345047600082ef05621b6a068c69f0d5a1bcc33986f900020c9c75886c304ce1014102893d068102868df9181239e4714050915e817f41d48e784a123890296183831f19410266889906d234646948d4917b234e0264068408b80020474045880725561bfc97787f30326021c04181e1017e05dc0b880a50472065497640bf8116201c97786ff03c2524408e83a90326020c356810d0d2a555c239941d017e02a419a935504a1078608e846f0752064c356808b100e1bfc086869525de555c23981e102ee05c42c190b283c34d540f083198d9e42ca0c9c08b2aae0accafd81928567002c9a24193900e1bfc97780e1a91e42ca05fc00125da1e9c05f408b8326059c070811d0116021caab84730d5a0acc0bb8171014a030a159c3a90c2650741d780a9014e2d5419a82519b4603020c9c0e1023a022c0438424830f0c6496f82b281c3022caab80e1102a08ac37f931302e2061c85940e1832604740458083010e555c00081a121662d540b3811d010611cc23786ad07521b3c0f0817702e2160c37f84ef0fc602ac07080e283c30d8ca0e8da30785064e08e846f0752022c04180872aae11cc000862304ce06840f0817504a2064c1dd92e4832703dc0af8483067a000c1dc905307de064c1fdd11523760b4c83743ef800642f486982d320610786041869f00020eb419985a1000a0b02045c9bd007220b404541a383c2068a1f1cdff1bde14145dd43d1a44e48ac2ad90dc879746ac273838a878741b48d491a3234a46bc32991a686330e4418c42e9a22e446487b911b0142440a052c2e9014a1f8c37f4201800208020a1d15905024452056c1431aba0dfc6da40ab815602b21ddc39106650ede19983ada54e0c36186817887171f2c1d642b98af615fc2fa8546823b066415c9557076e203437f838b0fe606648598039122604721dbd55705720664b0482bb041e42ca00fc50d003d0eb666a8b63060232e20ccc00b03310ae61d4809305721b9c219808f007a00e49c5844b0c520eda15cd39529da531415c9286872b35a42158d9c86a74bd41a943799b820dfc6b1436b897647421aecb450ff637020eac1d506b902c6058823f06d50db62b0860a86c70d8c83c93e920e50d8e1b191b5097e474a1b1c4b9096646ea1afc28b200d07560ea8383071236f21aeccd71a0a0e1c5ff435b841616521acccfb198a3352085c10b01c50d5e37080bb8d3a203405d435398420ddc60a4343901a1de205dc40901750d068d491a3096641b218fc5e50bd238e218ed6e70f010c5e32b86cd024e0392172c2e5268d08063c0820085af0b5c80491610506447a183c61f19460c1a18ac60b0b5615ea183c4270bb2176c647430580fa04aa181c6d9100e1e843a586a285f71a6c17cc68f253e11420a9c153253d079e0f380e485ef210c09542ef87e2201c08786fe85d708fc3f284dd02610b963f281e6855b0d741ad82ac859b0b348d542e18d52198a16bc6591fea09fc7f642d1978e40a2167c4b723b507860f0835e859b40441469128858b01f408941a1832a068207dc64f0cae1d7c07d406f80de122a161cd9d1a3e37fa160c3e105730c5cb6e42b781d6382c6ff85cf191503ae48d80ea85631b14046425987c20f0c12c42af840e1cfa14dc003235506de14d91ce831f380c0c78d9d190a38040db8dfe855b446c8ad828123510a6e8e2849d23b509ee0c1900284d7000c8379115058e45f2134c6731d69097e034815108b107f66d181fc84b70f8412cc3170795093e001941921ed091621084b30a2506860d083e0846b1914328873e84631b7c17042238936028635e80a083af0f8419286048143028426681d71e09087666e8d8b1e2a0ddc12f8d64840b0fc433184dd035e5c020feccd119da33947ab8cb683cb1b3407241d598b6308a0d1ccc319da2fec12d8cee82cb33b468f8cd082b30fbc1e081130256)) (q (ReplayFast.packedGroup 6 0x4b04ac040eb81d607dc1284311a79e1a6c15990d505d90be67ed90031ffe09b480642f580e6401a06cc0d911410bae27a80d9092d0b9e19482ea85cb07cc2d9416982d2165215bc17b01c7072c0df80e284a303ac20c82b6847330ac67080731761073e3ee81ce83ef0adc2e585e519550296052842681a3339c67c873101a1073e3f287eb03cd05a63f287eb0fde079a09cc391011504966cd8b9d18423694039842481d3031409c81c707d503760e781c30471030e361825681731e342df40b59b1e37145d88de1024a3732056c0ad06b1014e0298c0105c9014e5df80b5191500b6016834504a1009612580e300a6036401240a99aca362c1bd8dca80ff1374a0e402d82fe00b2021c485269d00b6001802d0086011c35886af0d4203a414d93ab0ce61bcc37d8813000201fc48c80a907e24a7c08782f9007e1b6ca758489059902a60248b2d01721424839407f800201fcb2583f1021e39fc04a403f807e115c00980dd092e21ba021c16903ee0bd40fb82510086030c0548003030d07de14d82e7005a0c4435880492c9607dc28c82fb00063fba188c29b05ce45d217ac00306a50b9e9d5802c85cb11ec5ce42cd90de10c406e845682d31abc023402d805a0a8c14d800322be0d140b490cf236e0cb41a3919f23be414cb21429180020c7203dc07b207509c65b28b4116d216745ac425996b62d944788b6884a30a8c02341e5aad60794ad842498ffe51ca068ccd525c233e202cc05901a1091631e8663109e0d6a0fbd29f075224641b8868f2995061e55391dc823b107c08e411fa84600fa02cc2e70e6a2d92023c059008e4cec0c381f7048a0004128808c808f01640c381f7101e1becb10818703ee016413882452756000c08f88931de2398c00081f103e6094412c8047017605a4361824884b30cac3e082591981091637d824484e31ab40fb40bd84e202f405c8b4e84e33acc6424245912603120fec8130c6907de02c818703fa204c37d929d03ee0ec20fec1872d9e116c02c8673000607f40c393ab0c3e204c37d86f30d3e18e4000940d2c8207c43e083e10f4618ec148893d048a4cec138832a8523130c12d4245a0da468c8d49349048a19c43369113068e46c20fec18701d31bec0fe405981d2161c0748059053503a60748186851f128c8e44271887a20243e0863083fb5834b2041ab8df612f20d1c27102fd024612081130121061e0c3802d02fe011c14781a30d5a00040d586fb0de63bbc12893d103fa000437982510df60d54148886f0d8602ea148c6ad0c5107f65aa80b3008244eca72886f1cc62d7466f8ce3199e32d42828803285906ae016817f035607f2138c12f0189061e0c3802d02fe07f6023812f03ab03140464187805a0a3c0c381ab0ce64e34ab486f9270e06cc95385e2830f0904016869f0d52061c1f8814f03561b1437c86f30cc606bc05841ab805a05fc14781ab03f9061e016817f051e06ac0c3827103aa1bcc37d9287254e539c367801310de08f2138c02d02fe07f602391488357090402080a72ad61d140d541878d521a7c1208291005a05fc023828f03464c5c0fb8225296a0b340fe929f09021d74138818683fb07f423885170202000c1ce816b1b450b36354869f04821b1437c86f30cc6082c17241fd82a24ffc15283a90b2e11a49438483254e10540fe4291875e00b2147c1f527850a263968b6684a31b1405d41a3805a05fc02381a283ab1bec23b813726b5061e099818682d346ac0b490ce83470b341af82cd05220a3a08cc1b30cc501668a483450231015637882f4805b000c000802d2676447402a86ad0176068ca7286c500b10156001802d267644748d5828f200e111c8df805503461bec37991cf08c20754ae18b291b1a05a433790cf0692477a0eac887018a028c1ec82e703a9068e001911d081a068a016c251000646ac00086ad017600b49928047219e05a408c86fb0d86398c124c095184d046600190cf236e0d4c1a3832d23be414c124919e805b1a9c34e86ad0006401c8db802d051e447408c886511760a2437d8e63239e33745ae850b19c50a26001911d0cae46dc03e81a323ba45240538d6102264b4c8e290532cd9094600191b7200e46ac12880470cf2433c0b483110d6a4e1c347915f1fde0a245fc43118006011c867845b068e0cb48ef873b233d094600191b723560a3c88e86710232219445d825120ea452437d8e630842473a128c003236e46ac147911d0232217c44282512c120c4437d8e63239e2d742098ce28623000c88e81a3014e0af496983b5079a0f04867893d233e0d3c07c831084a3000c88e811910ca22ec8d5845b00f6094406283d903aa175c225d60d23b50bd606f82f484eb1a4413a4323ac1a15fa072c0e5032e1d7a089c6c90d9a044a083c107064511068418476832b06549a9428fa00e0a3c88e435f86be3faa218c7a909dd10be7008d9d1776339c6198dfb10024b42215c0d119a2004467644258ff651ca20fc41f0a1613f45cf441f8eda2e9a20cc54b194105065b18cfd19aa050467c44179d5613ca1e5c1d1038a038a190c57f079615ea127c24f22c506760ce8320836f07340e080e2814306dc050410b8fd6159a083c107021510569538b5487f315ec2bf86330b523e321e5c5ad0a8d0f0e080816a86c70f04859416b86c605aa1ddc6c709ad) (q (ReplayFast.packedGroup 6 0x46640386750f561b5c379840f023105260a48160832f4aac3144195a2220b6c8aa41938a324aaa0c1c08b200d05de0a391e882eb0e6424041678126401a0b0c515088611aca4984f482b7094c29e4157843201d4400838729b24fe20a4c51508861f7c128411380fa044a09dc093008d04e60458046826f004c00592f0824b156425d816082470a5414f802c8217003425340fb8a6a211c97f40f7a68608b41258519045a54ec22940e586e20292070c5890d2e1c543af40d182962162064c7cd0ec9030e06480c2818f065c22b40c3996e33746728cc3087633a2058d55f123102be03e80c6814719b47fe4097a706084c058407b87821364b4d406fa37647948d0826d21a501560b38440802301bc09b807b004200441d38391265a17d402a9557015e06a40af854908b6000c84c83ef03ba067202ac69f044a0004a0f93430b7a11dca77844f04964a1c04b874504be1a1499480a32d26015418c407b80de04dc2bd932d2d9e004401083250d5201ec29782912a2a181a03dc021002201ec0378137265a15ec354869f018a0e44b6783ab0002030c041808701c2201c1ea80d107e61b9c2908641024d034606886fe81c30ee40da87b507c20ad433140c38042004403d806f026e0e9c2bd8339018a0e44b6783ab000216f423b80c3100e0f5440b80e50dce0346b8c893081874a1c062837501a1025e004800b001a08f41fc969280df01ec008802100021ac435686a901160ecc23b83f1012e04f42bf857b0186056c19c806e818704f42bf85f50af60ecc1f880011e820f4cb0681c503a2092c11e80c31d5624c2061c195018613cc104409786720084062914880f701ec0108011102a0e8c1d080010d52022c37f84770dc20a44173923680f70f640108011102a0e8c1d0862301161bfc23b86850012004cabd932901c1014e25791ba8023004409b857f0af611d437b86fd283e16f402982250bea113c04b4053802204dc23a85bd0dfa15fc2e0857b07220e8c1d5815f0a2e146c27c854900420dd422d8001018a01ec1ea956f0672000c07b80e700a503de81d906f20620aa483540118a2e146c01080f70d621ab423683b3299a0cec1d983f10dfa1bdc27c83750afe190407d85ff0bea0ae400d8e690926004207dc0c506724522037c3252c1a0f2c037804d2bcd0046001816b002103de010800107da0e9440a838d06760f6c1ec807b8dee1aa434f851b0afe15ec32087bb0c0e198c03d852f062d039e00183c3216500462158011177e38446d08c391bea01cc5a284108187042c1b9820302ae5a4c11e40ab84f6060c7f4827f1fe101ee34f86a90772181c18a820080230044092406380f641ba010c6b10041013e0018d26805700ac88a90cd257a4672015c6b70246448a010c6ad067a0084403845b00021a7c3798817021e00ac8e580e701164d8c0af8177074602bc1ea87c107be0c9403186dd0afe2d5482980bd009d00ae01080010de61a7c087820d0db21b5c40386fb06ea11dc21a928700560cec3e083db2ae618c42bf83b316aa16f482982cf060637ec6ff8d6902923802010c0210186022c07391cb015e057c09c833301ee06a41e980fb2ad202aa07dd1cb08b64b945aa909920a609aa055c0ab290503de01086fb1f6a030c0458001010e020c0d083e10f4609a42a840e782ea022a061c0210746022a010c0210746030c19d81510de61be43398001089e16f49a182450d8a1b042a840c38676030a068c2d104b1030e01083a307221bec23b869f283e0344112817b04be030cb4940d18df20f8407d8256809f04ec16340218de61be434f86fb00020ce41928021009e122c1d983d908020f3431c86d3018a09c2010c6fb0d3e0c1c1c6832506760ce437986f90ce60dd422d825729d63ad407386c305564b9420290530042503407b82d101a103de0d490530afe0ae4b0680f7012a064c0ed91b680430f840eb825b018a00842a3832107f50c1e37c83b304ae53ac183404f8ce6094cb1182ab009e0912183c3ed071a11fa155c253009e1b1411b836704e9039610580e484d7064c0ee826a836b075c30340af82ee02cc15583b080c70fcc03184c5015e06d2091c6b7060e42f203fc12300fd105603e8206836306c42b94271ab8209c208bc083119d00c608b8031191632bc2e88caa87730ee430543fba3b20254217431d863a2f4c27f8e1a863b13f42858bc28247090c09141418282339a0c9c0030325067600183fa821f0fc40874117822e0c72010c021033904e61c781388483090426043158f120c5218bc6c9062d043e403810e8487090c21f40718cea01c2209cd5f198d10363aa936a8033006488d4055882e01520f4d1fb240247d48f581e920fd0ec60b8808707d50bc637782f0873b171462c437f870a0dfc5c2431d8dc60c721b8d0cf23be156c8ed435f8b22164c3ee965c86b743b4935855524c50966ae0825886b31a6c27981f6839301f40d941bd839206f402e4353a54603aa1a7c0d902aa13c2188d58101bf4f3c18840db91be036c06f845286230c4434d86452c990cb689191650506403200cd1d5236a00648e6431d9c26174c723427185a209c20b4c2d119a900ae1f9820b063a00ac0b441498e9205242c295752c0504ee83590310e7641ba094c12902760092194c31121050c7699382f284a34ff494e41f79dc2) (ReplayFast.packedGroup 6 0x1f411941ad80fa0852084c07d0211069603e81f8834301f40d7419f80fa069208dc07d0235064e5a68c8d1906092464541918d4a195208fc559023d062610c945283031d4c9918331073e0d0a0b0c22d08b64b5c808817f030257c42b7814d23da117caaf91f082b3086c0ff409f80fa027a09ec7e509b504ae03e822507cd00160a7800482531b9405c412780fa0faa08fc55721e103e68909119093e0ba204dc003049d00d613e803480f30364278403591ce01dc03c8b3480531c1c014809b03b6354c3ce879b006a22ca04ec4df26290146008851c806b09b439d8211110a57dc0c495f501f208ec01a8407024e0efc08f8051013a2062093c89b125e59ba08fc5f7126a59ba08ec35b0ab6153c93240a387a213dc2ac926a80bb01f402e409b8146026a08cc3650bc1043e1be8255052503263e280c8820710cc04740eb8ca24b7c13c40e980fa03a2072c07d03590386409819281bb09e4328823f0c8a0bc413940db878e056206bc039069d02fe1c781528173003c37f40b59db644448d082d320d502b62ca85930d2e1152050c2251189027e0958046812b03140dd807d067e071c0978095027a30640914095813e011a040c4bb051d018e0c885dd0739013e13c8651020d010e2868042809320041c283091e49010e3ff8077087100fe0fa820302c100665d88dc51b9a13fc05a400f801e006436286730db6012414c86f307aa1b7200cc00f0d62013ca72804905324b94021829d0542028435086af00fa1bec37c86f30ce6000410488c7018a040caaf80b1281a1d7c105820729d61e6494783d507ba00fc00180d70a522ebc00c404f801e012414e808c8087003c024829d05420a6405086a10d5e1ac413e807d0df61be437986730002013c040820b2b92198c12082b30d8608dc070858d0a52246404a81f7281a0c9c001804300c5025646380dd0189020602786f30002003c350807d0606012414e86b10df619cc040866304821b0c360809506be14a474a862906aa5394975833d0af50256339800f0d4202040248241053a1ac405c86f900fa0004339800f0d42020433182370b1e1b0436180490482013c37983030d621bec19e80952662503494e81f10aa1025674a80010af6025430394372bdd02560e581bf025102063798001001e1a8403e830329d5013e37d96410de6000400786a100fa028435786b10df219cc027820b0cc61b0c11b80e10129013e00780490d6219cc027833d0101013e3798001001e1a8403e83030ce61b6c3618eeb001e1ac4a09804e810315d497c8578809319cc37d80812c821be494e81f50de602b427a80bf001e01fc0f9940d018a12f499880a10d5e1ac403e821701b6195c36281270b26572402440db8ce61bec04087032c8102fe3618f3703da1b6a056c00f0df60204b20807f0df24a740fa81f301421a8435786b100fa1bcc3398001042e038405686c30db609142f7803e815b5a4c1ac8b968103003c03f80a1001e1a8435786b104fa01f437d86f90de619cc00080ad0412040c040875f023e082c0d7820729d614a43cc8629017e44f492d921d03c6498200cd0ab003102fe33992f924fd020600780ad0d621bec04080958a52025205cd4e50119020603e80010ce6003c35082090206073c36286f90de60c0c05680a10d5e1ac437d80e103ba0a8caac960100c221bc222848d03ea4c4c040804f0aea0d242bb408180023a540408b3d00930c9c024832a815b003c35086b100fa1bec37c86f30ce6000436180ad19921b3c3d181e701b60cd2056c673001e1ac403e86f30df2000435086c30cc6082c37d82090db6079c01f928f03a900fe01f82eb1e6d028600086f3001e1a8408786b100fa1bec37c867304121b6ca7581030d861b143ae82cd0142100ca06929d03e2096a050c6b1012b18a4013407f8d62102c09140278006473a007c00303661a7c356807d0df61be4379800100fe02540108473004e003c08c820d0f82082c04b833b07be15e49a1835323b5025e1ed83b2804f4cc4b6783b2801f06cc04a802108d21bec33986db0d8614a403f86f31d6a09d4356807d00021a7c104810329d6049c23980270df2028400780b906da02b404b40b98d5a0f640e840ad806214bc15780e4812f025c8e840a18a5200045c48593076607ec0f983d9017200c48e7847d012f0b5c02c40958366011c04583af00fe0ccc23784730d5a1bec33980a10db6025c3618da3012a583413240a1800219cc0d9869f0412011c04583af2d9e021c041847300fe1ab403e86f90de6046410687c107be082c1878575033e03ac05691ac812f1b6c75a86c3044501fe0d9869f00fa1be43798673000216e405080470116020c04383af00fe053c0d086c50d82096c002822529f6025a050c1b3004211a4379807d000216e434f845b0df619cc10486db1d6a040c36183670142583405f40a188b6028207ec0fd023a0e1402c42098d8212420d9c07d0ce6082436d87af0365082603e86fb0df21bcc33980010c9e195c36186c5046e58243b88751008e04ec1669557041e12f40fbc62906a906ce37c86730002040c0d984090d69077606f86f90de619cc347832903ee3b84188829929a21624121836e83b7157413741d788de502a0e8c127089e0eca091c29d0245071603a8b5e8057434401541b5807207e20b0c03b02f9)))) (q (q (ReplayFast.packedGroup 6 0x3c01b9148815b2d143b540a98f1a16ec29d85b4806f00dca5a802e814714741588602810b0a3414390ba80cb0b6416486ee80530194014408380ca2092025c1d3216500de0e99148806700cc0259114806700dc01990cc80a7020c8e9805323c1020e04191b5096a46e2041c4b106d501a61e880a3023e43b2020c1d50c0d009633a84150cc500560348015008206ec0e3802480e319d437e82c503921ad2032c0031e75006eaab827d01160064112800106ea01c401c81c103ae069402e847500ca0ab400d80d7126e1ab407e4071810a0a14140903b00e2448413e808b00320b2c8818083026e13aa041c27d06ea020c1564085800643dc001916305a6413a041c375126e0ea4a0e8da30d5a20340cb4071aab201c4041828b0286458c25f904e810740dc87c84bf220101c61408285224240ec25f911480cb021c04187a707ad004e0048013022d0066b6781ab00320ce4112806500e20e9c8a480390386069200cc2250c92019403880b7016208940be80bf010a023c9d5810d02c63cc40a785f10bf6042405693f70006030c00c8a7709ce0d1c35780a91aaa107407340c3a1561bec0919148817f0764038408580e2019411280b7016205f40a7800b010a02fc25e862d254e4f44a6b8130817f019403880b7016208940be803902c617c40058493007a02149d5810d029e17ec08480ad2a9e12f45aa84f90df605ac05f8ce7072a02ba05fc86b09ce0cbc14080c2816f00040048013029a038c1eb40b1800204b40b7812a815b019405f94a280cb0194038c22503f901962fd85f100e205440328597171210342274071825e05fc1d5812f02fe01c411285fb0be202b406c93f7074e02c49e4819114ed02c61fa8163003101c609782250bf617c405680d907ea4fdc0bf844d283e05349e480b101ee2364038877514ee3fbc95380b680e34d0c9e4941f02fe0fd40388a771fde08141d3838a81ef11340a680f7016103662fd93c927ee17ec2f883d9025e113c0bf844d029e036411280ad07560534058817f00e229dc46c8339074e05a206ccd8f1b2236646c98d5901fe0f4c6c040ad85aa507c084406582a20004112844d03ba048409681bf00ca036401280ad0ca217aa086c12f05b902fe11285fb03f902be00180ae816f1abc1c540af817e3484057810d181602dc1c186af197102fe1ed8d4907b231b405780bf0d5a34ba05fc0b7066e35143fd810d18162ddc05f856281e301d410c890d121e211441a816d03d6062205bcd35016e34840998c6d01e20f746a440f181e2351405b8d2116ee043460587fb0bba051c65c807305f9051e11380ae826703c46a280b71a4202bc0d485df074a0f6c30591ac81e302dc690822f2a3a02ba05bcb77021a302c10c83f7115a20dc09980f11a5e01d40a3931101de34e469a80b718da08a4aa6414796ee142469a4133821a302c5bb8d4504320fdc456891102661892086c0af075602bc777810c822b1d341a1410d821a0e2c6908cb9015e060468683772355043635780ae81e31ab4057c10d1a4202bc49b8c0a815f043469080f116ee02bc4868845028e01cc65c83a1053502be6a380af021a34846598d4516ee0454b144147815e04346908cb31a8a052427c8146829302bc0868d211966351440a8b77028e14140948d38828f03c46a38b770ffe541c0f58003288904365bb815b16ee087c6a3880101e2051c6a28813015e146c08683ff115224bc69c81492daa350a0adc0cf02b613fc69a415b815e051c6a2851b1026351c4008b771196078a086c10d0171051e0789615026704545bb40f1815e351c5bb80f1028e34841c38c0b2d9e04ca0a3c0f116ee0cdc099cd45022b142c69a40f186ea351c0788c0b070e34849d583d907b6031405e80a50c16000c83b40f19a6a02bc6a396cf1a8a24dc690838506f632e4686808904ce31b42ef800327e102be0a38d471a5e02bc6058b7700ea06c469c80cf0a0603c400181891066211447988730a6a59e46868d43080632e41c4815b052503c60578c0b1a5e2ddc0d88d390a06351c690800302ad02be0d88d391a5e351c0578d45126e000c6908b770a061ffc110862b121e20d4067831b022a51cc1bd806d1a1a099c63680bf816e34d2024c21f009102be49b81b11a8e000c6908801045a34e46978b77102618d469a80bf1a8610dc078837506f6343444a812f05f6053c0998c6d015e5b22078cb77043e033c28183ff27f222a4036807711e6058465c94330736343205fcd3510022ddc10f8d39019e34bc2818151057e02fc1ff93f9115a01b441b953b01e202dc63681bf1fde072c76140bf870a0dec65c80bf1a1906c60bb81479a8a34bc69a814716ee348428680031a3d051e6a38d450ffe34bc5bb814719725514605807507b206c46364147926e34bc6a38d4516ee0bbc21a864b1a1a01dc11087ff18160e24959814683c7503463641778a321b9440980b8828f53346a1411d8436051c0bb8841108a23bc45485850f8e0ffa08cc11d06b643c42a690ea80fb01f408c410780fa041a027c07d009d06f603e81bc836b01f40da40f780fa03da063c07d018d077603e82b681c701f407141db80fa09120eac07d0845009603e8024812301f404841b780fa06da0e8c07d0775063603e818c839f01f417b407180fa01c20e5c07d049506ce03e8246835f) (ReplayFast.packedGroup 6 0xf2415e403f8dce000401f83050d3a00dc02495d70d9a1dc412e80b680930e4c01fc6ad0d3a00dc01f8753068602449e8830d027500fe35680370dce0004024813b0666040c01f82f280e30d84438810e80972d9c5d483771719012640686a70d3a027caeb813d0d9a02da018c037027100b601b8046804717b459c4007800e000c5a6804917d200c4630807302cd001e0248be9000e008c6438b4d006231840168c8b0ffe4b42016c003000e00b45a6804917d208640118c87006231840399411108a22a472a8cb318e90126003803118c2008c6438747169a012406a4031800e00c463a8801005a008c643874700062d3410f8f2480630e8414d802d800e00b45f48389016100b601680c718e900b600383850161008e003802d18ea008c1c3803117d1008e0118c770096322c0168c7500060c6c5a6404b90262d340118c77000e00b463a809d17d2000c0ab850319061b9427c80b8805b2d340258375005a4eac645402d8046001c0258375005a31c463b80030ffe031c110850d2a3654345f4890f03ea01d41c4883501e63184066826318d1012e0168c71004631dc00380030096322c3ff850d2a3603c43438be88097008c63b804b17d201d4011804b005a31c4001840302cd012e117802d072e31c2016c023005a2fa406a8023005a2fa45a68c77000e000c04e837b077a322a016cc77000e0e040a2802d19160fa40018b4d0a6a086407d8841061621ec02587c910021fe463a8c8f2b5631a406682df01060a941538185281231ca025c00719ea2d32016c0070ffe513c5a64023800e000c5a68023191600b463a80bf17d20e1ca818313115214144978c831726580c638402d8d62008c6458b4d000e1d840018c61126e2fa403981930a2e110ca8b8bf118d2080c016933918e100b61c48749120a051412a9658804732cc003800318ea02fcadd880117d20e1c1ff88a9108a008c01694cd02b231c2016c6b1005a02fc045402d98ea001c05f8be9070e000c40080230c7207ccadd83ff115221cc3b0803718c2111c1498253005a0ecc3ae858a804702fc5f48b4d00e602c2003c04b00fe001c1d78be8800f32343568c8d009600dc630800719061b940118b4d044231dc2868071085a0f6c647407180e22d3440680031212243c0788897106a0df40798c71019a07bc1e68c690ef6514463940078096001c0588071969a01cc49b8be8800f3234025807f169a008c282822100064c44417887b00e2318404a8c712a1a20344f5800303e607d4003844904a63d8c63486e727a207bc0d086cd10150256001827d2a1a08ac0458be906fa400203fc04b074a3232025cc75169a008c00180c3009631da038c6af1919008e64680031916008c5f48b4d0d5a31dc03a8071191e01fc6418503019e00dc630809518ea1ff41c193f8812b01fc6418b4d0d5a31dc281802317d201d410c8003262220cc46493d7190e00dc630882f10f656ac634817506c231c203fc6ad18ee008c5f4880f0a325534372933103e607d463a969309ea10d44f58003006e1a9c6308383023a321c3a881d103b501c6356880f13d601fcb208037001e1a7435388430dee01c41f2407f80462fa45a686ad18ee01d400185f900fe00dc897900680ff1ab463b8023000600dc9e480931cc5008e3578c61263213e45a696cf02c631dc6418077004631a4ad58c750c4e20bc41a88db115601fc1bb809480ff2d3410f80cf00060ffc03f87c927ca321a011c16319065b3c63b86af18c24c6427c802301ab24dc63a40238dbe2d3403b83010046035463840c784565a7a018c375169a000c1fa80bf18ee00c4646809d1916012e2868d1e80630fd405f8c77169a000c00081510ea2106cb1c880d0ef21c4440580370c7a1a9c370819f0096190c116878d191600c428693f0817f030c63a8b4d0006054404e8c8b017e0dd41c2837b18c231c494f875d2c0e2e4c1298c691906033411840bf8ec202fca45874100062d3410f88011e49030e3568c8c817f000c6468801169a087c1ff88ad1222027464584432ca2320a04ecb4d02c65b3c6418c77013a01fc03b80b1806e318204ec37506f6054c6384095ab1e31c203fc21f0006033c03f841126220f3c3e4882f191a236ca43841a80ff14142818c8b2d9e31da035d1bb0b5e46ca030d557008d012e0008151262e4d1c0be8061033203d200ac037002a231c243804680831474049819900324bb200ac3a50756022c1c98015101a0004734869d0d4e230437b86ad060a1dc43ba863b0f1a01040d695d716aa01fc7f780c5035239a446381af020a05740748a7704720be2020c0010fca04f40f240158d5a0314020869d0002025400781c7037600542e684e501ca012a020c46d0d3a027402095310a322dea020c69d013a0004593851d0d5e139435388c1128601ac3ba81cf060a15fc2bd878d29a20102035c80d005a02c403587e50319027673488c7101a11b405f84e30c8617f404e80c3001e000401b869d0d4e3b0c24388430f1a02c406f80e1035e18041d2877500d20e2c69340c388ce512a04ec1d1013902fe3f28751018d02de08882bc81631a9c01b880d005a1de40d9832880ff0cf419d8322806f02c403f80368163000c35880b1081602c400786ab0d624ad48a440b1801e048c8a48123219e003c8ee827d223a46dc092844a806f)) (q (ReplayFast.packedGroup 6 0x1401b84bd01250066b6786b10115001601b851b03321464020800f001a01d4aab8005057642ca00bc05d05f9004ea6282ba800f00dc00986ad19ce371400380771775001e6e28013000e37fc5dd80171dde367400f803f015d005e0018182800f37140098ce7002e022c0038bbb00065c546ce838320022b3c0bb8def0a06033c8e786890032380a00bcdc500263bbc6ce8bbb19ce00fc0ef80af1bde0c04ac78d688027339c0018e011776004c8e780171b8a01dc00d8dff0a3237bc0678029126e367401083ce8053000c67380171b8a2eec03b818280372eec03b80030ffe0884021862b019603344868915015e21cc45792a70a86094c6ce8293126e0e24003401799ce2eec0018013239e146c6ff801700e6001c49b8d9d0042026200bce010006473c28d8dff0ffe145c6f794731775004e00984f9177600ac6f785031b8a00a4b678ce7000e000c03980b90dce02bc3708acf0d52005c0388d69253a006c172402b802605dc014c4f90252020a009cce700062eec009808b05ea001a009c813100e37fc40a8d9d1776087c0108ce71c02150c456891100060ef46e287f7277a063c2e08012804b00943b98058804703b4040806a8043339c1c28e00803b007423885170a361ab40078339006e000c19e833b00a2414c0109149018a583400440218006025c1d983d9014a031430580bd20ed007623885170a3613e40078339071a000c19e833b00a2414c011802f0202061a00dd4152b1a015200cc6f7039d004e097800880171ab4112800b01120f7c00483d30026076444a80191aaa08d405b808c803305e495380d1112a0d3403d808c80272254199400b8672098401a40098016022401a800b0112000c0008225002600241ef80a107b20f4c44a8019003a1c840108203029605c40a883fd02aa0d341a8804f020e15e408c82ed29d6050400d80c08043000400482250026018200ec0010012089400980a1024e007400580890006000411280130012028444a814b02e205440aa834d06a2012424381d70af2046413291c100f237ba00ec00b011201b40008009044a004c05080b307be0f6444a8019067a1ab414d80030096104c6d1805d0a160bf42ee80ef027e20d4455887906f1002e0008225002600240508895283e05fc46783a7014e03740bf800300020024112801301420cf4192833903520dc4019845b00420be400e802a801308940098895003206a422d8087089e05ec0bf803d00120e8c001800b03c20f7c1928045067a008495280690afe050417c801d80de0cb4055819500520072005c087089e05fc112817b001200f4a0f800b002622540ec83d3009a10a4007806300ae09e407580470c9e1f4a031d41f2bc642ca009c0010025018609380a080bb200c1ae405783f601f201ec33900790036356800c806b0ce4030402ba13200aa011c00305850076042931c800f008c59a803518720f6c1ec83cd187a001c00e8c1a806b008cb3380031966024c01a90068047017401186ad00ad01766108c3900fe018c032805c80c7308461c8803006e2fec59a8003187645d42a188ad12220ef461380632ca230c2031cc21006e2fec59a8c391876150c454892f22ea26ec001869f0d52003c048854125c2018c39085c107c9024661d880700c730e461089bb000602b497087470b8253fc0318c35033602a203fcb3500061b9437b8c310a0a473a032c0370ea61dc418f829a80bb2cd43568c270a1a1a74353880d1376000c08d86430f1a018c9f84057806e00d40498003200d008e01b8b35184230ec8ba8801004630dc02b851b10262ce4a0685c100fe001a02bcc21006e45d459a821f000630ec72a88ad106e2fec613862702ee30c2011cb35043e000c61d8e55115a20dc454892f006e2fec0118c270c4e30c428c964103da17b461e857d1865008e59a821f000630ec72a88a7124622a4497851b004630cc59c81ed0b8230f406987250191011e0328276807b093401e8046802f1a7c170400d806e024c1d5803700c200dc0498181066600340bc800f033200041ab90b301b6578a006c0370076024c0b9808f00ba003c1a2800d078a42ca006c03701263bbc01b803b281606e400681150216024c0b794c302e6554c9ac86a70002203402b8199025e023c02e9559001e017c1a283e106861e649ba83db07aa000c0d382e3056216c4051862903d2487c0b2821d06820d2c14082d322e1003601b803b011e024c0b9805d001e06e4353869d101a1dbc00686570226074410081bd002d003600080ba8013003400483a7071e0572041c31d07c5016633a805880cf019c01b941511b2001203fc18b052d00d64738035038a2fea03ac64f0c8e0162025c28906fe012a02cc0370d690126aac8046806700ccaef847308d2116c02288c1111a03140ec81cd295600dc023933b000657fc09388d9239e0164007813501360a0c07c403380022304aef8469008a22347348078805b0ed4019836307de02d417f40058062012440388150fba1b9c000802d08660eb419980050581012601b8061001e4bbc01b86e7009200b423a803b02050126024834d001e4bbc01b803f0dce19d4016912f08ea4e1c0bc82f2809300dc0248047001e4bbc01b83b7225d0126373800f25de00dc01f802d026e44bc23a8103029e582401d817d03ea247c9e883690c86) (q (ReplayFast.packedGroup 3 0x3c8a44003800603140e98033067a0ce40078005006e076486881c1039a15fc49280070032008c02984e109be06d40db8fef00ce0b446704005818a074c01981d9067a43440078011000e00740294001806200040448225025e00341ec800500da002c0048895053617042ff804b1b46005c209400d8d5a0052005c12f0015000600d815f0002003c01b95572ab2066400f800d00ea004c02f86950d22023c012803b000642cc0ce83ef05fe0af42ae802c8027007c0068075006e0664aab8005001e006400990b2803f00dc107401b806e024a00ac00500321b940068037002a00e402d40198c52147401340058032) (ReplayFast.packedGroup 0 0x37006a001400380030001001e00181a30061000600080c4800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33747 : (runProg 6 (evenMask 217) (s33747,get4 s33747 0) p33747).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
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
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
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
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h72 h86 h88 h90 h94 h102 h108 h116 h120
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33747 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3271 63),(R Z6794 u88 88),(R u1 Z5 1)⟩,⟨(R u79 Z750 79),Z4184,Z7672,(R u79 Z750 79)⟩,⟨(R u94 Z1644 94),Z4935,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R Z2395 u102 102),(R Z5800 u102 102),(R Z2395 u102 102),(R Z2395 u102 102)⟩⟩,⟨⟨Z175,Z3542,(R (R Z6977 u44 44) u108 108),Z175⟩,⟨Z972,Z4484,Z972,Z972⟩,⟨Z1892,Z5153,Z1892,Z1892⟩,⟨(R u113 Z2575 113),Z6050,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3739,Z7186,(R u65 Z437 65)⟩,⟨Z1190,Z4660,Z1190,Z1190⟩,⟨Z2035,Z5299,Z2035,Z2035⟩,⟨Z2912,Z6264,Z2912,Z2912⟩⟩,⟨⟨(R Z616 u108 108),(R Z4008 u72 72),(R (R (R Z7406 u44 44) u88 88) u108 108),(R Z616 u108 108)⟩,⟨Z1404,(R Z4812 u72 72),Z1404,Z1404⟩,⟨(R Z2211 u44 44),Z5653,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3128 63),Z6564,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3324,(R (R Z6858 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R u15 Z767 15),Z4234,Z7753,(R u15 Z767 15)⟩,⟨Z1735,(R Z5003 u102 102),Z1735,Z1735⟩,⟨Z2469,Z5826,Z2469,Z2469⟩⟩,⟨⟨(R u1 Z213 1),Z3596,Z7014,(R u1 Z213 1)⟩,⟨(R u116 Z1016 116),Z4530,(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z1928,Z5174,Z1928,Z1928⟩,⟨(R u120 (R u116 Z2680 116) 120),Z6087,(R u120 (R u116 Z2680 116) 120),(R u120 (R u116 Z2680 116) 120)⟩⟩,⟨⟨Z486,Z3842,(R Z7213 u88 88),Z486⟩,⟨Z1280,Z4720,Z1280,Z1280⟩,⟨Z2084,Z5457,Z2084,Z2084⟩,⟨Z2965,(R (R Z6331 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z658 79),(R Z4044 u72 72),(R Z7499 u88 88),(R u79 Z658 79)⟩,⟨(R u90 Z1431 90),(R Z4852 u72 72),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2312,(R Z5721 u102 102),Z2312,Z2312⟩,⟨Z3198,Z6623,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3432,Z6908,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4340,(R (R Z7798 u44 44) u108 108),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1788,Z5031,Z1788,Z1788⟩,⟨(R u49 Z2515 49),Z5859,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3644,(R (R Z7048 u44 44) u108 108),(R (R Z295 u72 72) u102 102)⟩,⟨(R u22 Z1077 22),Z4574,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z1944,Z5237,Z1944,Z1944⟩,⟨(R u113 Z2731 113),Z6134,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z507,Z3878,(R (R Z7278 u44 44) u108 108),Z507⟩,⟨(R u90 Z1329 90),(R Z4751 u72 72),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2131,Z5487,Z2131,Z2131⟩,⟨Z3018,(R Z6394 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u94 Z705 94),Z4092,(R Z7538 u88 88),(R u94 Z705 94)⟩,⟨(R u94 Z1478 94),(R (R Z4874 u72 72) u102 102),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2348,Z5752,Z2348,Z2348⟩,⟨(R u94 Z3223 94),(R (R Z6684 u44 44) u108 108),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3489,Z6939,(R u65 Z118 65)⟩,⟨Z938,(R Z4436 u102 102),(R (R Z7826 u44 44) u108 108),Z938⟩,⟨Z1825,(R Z5064 u102 102),Z1825,Z1825⟩,⟨(R u113 Z2539 113),Z5992,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R Z349 u72 72),Z3684,Z7146,(R Z349 u72 72)⟩,⟨Z1154,(R Z4620 u102 102),Z1154,Z1154⟩,⟨Z2007,Z5270,Z2007,Z2007⟩,⟨(R u127 (R u120 Z2834 120) 127),Z6198,(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨Z567,Z3971,(R Z7316 u88 88),Z567⟩,⟨Z1366,(R Z4776 u72 72),Z1366,Z1366⟩,⟨Z2167,Z5606,Z2167,Z2167⟩,⟨Z3071,Z6472,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z728 15),Z4144,(R Z7562 u88 88),(R u15 Z728 15)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R Z4899 u72 72),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨Z2364,Z5773,Z2364,Z2364⟩,⟨(R u127 Z3251 127),(R (R Z6743 u44 44) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3293 127),(R Z6802 u88 88),(R u65 Z19 65)⟩,⟨(R u79 Z754 79),Z4202,(R (R Z7681 u44 44) u108 108),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4958,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2399 u102 102),(R Z5806 u102 102),(R Z2399 u102 102),(R Z2399 u102 102)⟩⟩,⟨⟨Z187,Z3560,Z6994,Z187⟩,⟨Z978,Z4498,Z978,Z978⟩,⟨Z1911,(R Z5160 u102 102),Z1911,Z1911⟩,⟨(R u49 Z2610 49),Z6063,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3758,Z7193,(R u65 Z447 65)⟩,⟨Z1199,Z4678,Z1199,Z1199⟩,⟨Z2043,Z5431,Z2043,Z2043⟩,⟨(R u49 Z2930 49),(R (R Z6276 u44 44) u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4016 u72 72) u102 102),Z7424,(R u15 Z621 15)⟩,⟨Z1414,(R Z4833 u72 72),Z1414,Z1414⟩,⟨Z2229,Z5694,Z2229,Z2229⟩,⟨(R u127 Z3153 127),(R (R Z6583 u44 44) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3352,(R (R Z6874 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R u79 Z788 79),Z4250,(R (R Z7761 u44 44) u108 108),(R u79 Z788 79)⟩,⟨Z1754,Z5013,Z1754,Z1754⟩,⟨Z2478,Z5831,Z2478,Z2478⟩⟩,⟨⟨(R u65 Z227 65),Z3616,Z7018,(R u65 Z227 65)⟩,⟨(R u22 Z1027 22),Z4538,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z1932,Z5181,Z1932,Z1932⟩,⟨(R u120 (R u116 Z2685 116) 120),Z6100,(R u120 (R u116 Z2685 116) 120),(R u120 (R u116 Z2685 116) 120)⟩⟩,⟨⟨Z492,Z3854,(R (R Z7233 u44 44) u108 108),Z492⟩,⟨(R u90 Z1317 90),(R Z4734 u72 72),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2104,Z5462,Z2104,Z2104⟩,⟨(R Z2990 u26 26),(R Z6354 u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z671,Z4054,(R Z7505 u88 88),Z671⟩,⟨(R u90 Z1435 90),(R Z4857 u72 72),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2326,Z5726,Z2326,Z2326⟩,⟨(R Z3203 u30 30),Z6648,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3451,Z6915,(R u65 Z70 65)⟩,⟨(R u22 Z877 22),Z4348,Z7804,(R u22 Z877 22)⟩,⟨Z1799,Z5036,Z1799,Z1799⟩,⟨(R u113 Z2527 113),Z5879,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),Z3654,(R Z7068 u88 88),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨(R u22 Z1083 22),Z4588,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z1950,Z5245,Z1950,Z1950⟩,⟨(R u113 Z2739 113),(R (R Z6150 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3882,Z7292,(R u15 Z531 15)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R Z4757 u72 72),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨Z2136,Z5493,Z2136,Z2136⟩,⟨(R u63 Z3025 63),Z6418,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u94 Z709 94),Z4104,(R Z7544 u88 88),(R u94 Z709 94)⟩,⟨Z1491,(R Z4879 u72 72),Z1491,Z1491⟩,⟨Z2352,(R Z5757 u102 102),Z2352,Z2352⟩,⟨(R u63 Z3234 63),(R (R Z6688 u44 44) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3498,Z6945,(R u65 Z129 65)⟩,⟨Z948,Z4452,(R (R Z7844 u44 44) u108 108),Z948⟩,⟨(R u116 Z1847 116),(R Z5093 u102 102),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u49 Z2547 49),Z6006,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z372,Z3697,(R (R Z7153 u44 44) u108 108),Z372⟩,⟨Z1171,Z4628,Z1171,Z1171⟩,⟨Z2016,(R Z5279 u102 102),Z2016,Z2016⟩,⟨(R u127 Z2846 127),(R (R Z6214 u44 44) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z3980 u72 72),(R (R Z7338 u44 44) u108 108),(R Z587 u44 44)⟩,⟨Z1382,(R Z4783 u72 72),Z1382,Z1382⟩,⟨Z2171,(R Z5618 u102 102),Z2171,Z2171⟩,⟨(R (R Z3095 u44 44) u52 52),Z6477,(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨(R u15 Z734 15),Z4152,Z7643,(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z4912 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2368,Z5779,Z2368,Z2368⟩,⟨(R u127 Z3255 127),Z6754,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3297 127),(R (R Z6824 u44 44) u108 108),(R u65 Z23 65)⟩,⟨(R u15 Z759 15),Z4212,Z7741,(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4980,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5812 u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨Z191,Z3578,Z6999,Z191⟩,⟨Z987,Z4512,Z987,Z987⟩,⟨(R Z1918 u102 102),Z5165,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6075,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨Z455,Z3762,(R Z7202 u88 88),Z455⟩,⟨(R Z1256 u26 26),Z4694,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2053 u56 56),Z5442,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u113 Z2946 113),Z6299,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4024 u72 72),(R (R Z7448 u44 44) u108 108),(R u15 Z632 15)⟩,⟨(R u90 Z1423 90),(R Z4838 u72 72),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R Z2236 u108 108),Z5711,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3164 127),Z6604,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3393,(R Z6887 u88 88),(R u1 Z42 1)⟩,⟨(R Z810 u72 72),Z4324,Z7768,(R Z810 u72 72)⟩,⟨Z1762,(R Z5021 u102 102),Z1762,Z1762⟩,⟨(R Z2501 u108 108),Z5838,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u65 Z239 65),Z3620,(R (R Z7027 u44 44) u108 108),(R u65 Z239 65)⟩,⟨Z1064,Z4550,Z1064,Z1064⟩,⟨Z1936,Z5209,Z1936,Z1936⟩,⟨(R u120 (R u116 Z2692 116) 120),Z6110,(R u120 (R u116 Z2692 116) 120),(R u120 (R u116 Z2692 116) 120)⟩⟩,⟨⟨Z498,Z3861,(R (R Z7252 u44 44) u108 108),Z498⟩,⟨(R u94 (R u90 Z1321 90) 94),(R Z4740 u72 72),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨Z2112,Z5468,Z2112,Z2112⟩,⟨(R u90 Z3001 90),(R Z6366 u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z693,Z4074,(R Z7511 u88 88),Z693⟩,⟨Z1439,(R Z4861 u72 72),Z1439,Z1439⟩,⟨Z2330,Z5731,Z2330,Z2330⟩,⟨(R u94 Z3213 94),Z6667,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3456,Z6925,(R u1 Z89 1)⟩,⟨(R Z913 u86 86),Z4362,(R (R Z7810 u44 44) u108 108),(R Z913 u86 86)⟩,⟨Z1812,Z5042,Z1812,Z1812⟩,⟨(R u113 Z2531 113),Z5939,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3665,(R Z7091 u88 88),(R u15 Z314 15)⟩,⟨(R u22 Z1092 22),(R Z4596 u102 102),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z1983,(R Z5259 u102 102),Z1983,Z1983⟩,⟨Z2750,Z6162,Z2750,Z2750⟩⟩,⟨⟨(R u79 Z545 79),Z3886,(R (R Z7302 u44 44) u108 108),(R u79 Z545 79)⟩,⟨Z1343,(R Z4764 u72 72),Z1343,Z1343⟩,⟨Z2144,Z5505,Z2144,Z2144⟩,⟨(R u127 Z3050 127),(R (R Z6431 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u94 Z713 94),Z4120,(R Z7548 u88 88),(R u94 Z713 94)⟩,⟨(R u94 Z1530 94),(R Z4884 u72 72),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2356,Z5763,Z2356,Z2356⟩,⟨(R u63 Z3239 63),Z6716,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨Z152,Z3508,(R Z6951 u88 88),Z152⟩,⟨Z960,Z4466,Z960,Z960⟩,⟨(R u116 Z1856 116),(R Z5118 u102 102),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u49 Z2551 49),Z6014,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z377,Z3718,(R (R Z7166 u44 44) u108 108),Z377⟩,⟨(R Z1179 u88 88),Z4636,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2025,(R Z5284 u102 102),Z2025,Z2025⟩,⟨(R u127 Z2852 127),Z6227,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z599,(R Z3992 u72 72),Z7381,Z599⟩,⟨Z1392,(R Z4803 u72 72),Z1392,Z1392⟩,⟨Z2181,Z5626,Z2181,Z2181⟩,⟨(R u116 Z3106 116),Z6540,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u79 Z742 79),Z4160,(R (R Z7655 u44 44) u108 108),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z4920,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2378,(R Z5790 u102 102),Z2378,Z2378⟩,⟨(R u127 Z3260 127),Z6769,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3317,(R (R Z6843 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R u15 Z763 15),Z4224,Z7746,(R u15 Z763 15)⟩,⟨Z1723,Z4989,Z1723,Z1723⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5818,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3591,Z7009,(R u1 Z200 1)⟩,⟨(R u116 Z1005 116),(R Z4520 u102 102),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z1923,Z5170,Z1923,Z1923⟩,⟨(R u113 Z2635 113),(R (R Z6082 u44 44) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z482 u26 26),Z3773,(R Z7207 u88 88),(R Z482 u26 26)⟩,⟨(R u90 Z1264 90),Z4708,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u120 Z2064 120),Z5450,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u113 Z2955 113),Z6311,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4032 u72 72),(R (R Z7481 u44 44) u108 108),(R u79 Z647 79)⟩,⟨Z1427,(R Z4848 u72 72),Z1427,Z1427⟩,⟨Z2241,Z5716,Z2241,Z2241⟩,⟨Z3177,(R (R Z6611 u44 44) u108 108),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3412,Z6902,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4332,(R (R Z7789 u44 44) u108 108),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1773,(R Z5025 u102 102),Z1773,Z1773⟩,⟨(R Z2505 u108 108),Z5849,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u22 Z263 22),Z3637,Z7036,(R u22 Z263 22)⟩,⟨(R Z1071 u86 86),Z4560,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1940,Z5215,Z1940,Z1940⟩,⟨(R u49 Z2706 49),Z6123,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u90 Z502 90),Z3868,(R (R Z7267 u44 44) u108 108),(R u90 Z502 90)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R Z4746 u72 72),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨Z2119,Z5481,Z2119,Z2119⟩,⟨(R u90 Z3007 90),(R (R (R Z6382 u44 44) u88 88) u108 108),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R Z697 u30 30),Z4084,(R Z7527 u88 88),(R Z697 u30 30)⟩,⟨(R Z1468 u30 30),(R (R Z4868 u72 72) u102 102),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2343,Z5739,Z2343,Z2343⟩,⟨(R u94 Z3219 94),(R (R Z6675 u44 44) u108 108),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3464,Z6934,(R u1 Z104 1)⟩,⟨Z925,Z4422,Z7817,Z925⟩,⟨Z1817,Z5050,Z1817,Z1817⟩,⟨(R u113 Z2535 113),Z5962,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3675,(R (R Z7113 u44 44) u108 108),(R u79 Z341 79)⟩,⟨Z1129,(R Z4606 u102 102),Z1129,Z1129⟩,⟨Z1999,Z5266,Z1999,Z1999⟩,⟨(R u120 Z2790 120),Z6176,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u79 Z556 79),Z3927,(R Z7310 u88 88),(R u79 Z556 79)⟩,⟨Z1356,(R Z4772 u72 72),Z1356,Z1356⟩,⟨Z2154,Z5598,Z2154,Z2154⟩,⟨(R u127 Z3061 127),Z6444,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u94 Z717 94),Z4132,(R Z7556 u88 88),(R u94 Z717 94)⟩,⟨(R u94 (R u90 Z1538 90) 94),(R Z4890 u72 72),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨Z2360,Z5768,Z2360,Z2360⟩,⟨(R u63 Z3247 63),Z6729,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z161,Z3531,(R Z6957 u88 88),Z161⟩,⟨Z967,Z4476,Z967,Z967⟩,⟨Z1871,Z5149,Z1871,Z1871⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6042,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩⟩,⟨⟨(R u1 Z414 1),Z3733,Z7178,(R u1 Z414 1)⟩,⟨(R u22 Z1184 22),Z4648,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2030,Z5294,Z2030,Z2030⟩,⟨(R u120 (R u116 Z2896 116) 120),Z6235,(R u120 (R u116 Z2896 116) 120),(R u120 (R u116 Z2896 116) 120)⟩⟩,⟨⟨Z612,(R Z4002 u72 72),(R Z7398 u88 88),Z612⟩,⟨Z1400,(R Z4807 u72 72),Z1400,Z1400⟩,⟨(R Z2185 u108 108),Z5636,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3120 u108 108),(R (R Z6551 u44 44) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z746 79),Z4172,Z7663,(R u79 Z746 79)⟩,⟨(R Z1628 u30 30),Z4927,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2386,(R Z5795 u102 102),Z2386,Z2386⟩,⟨(R u63 Z3265 63),Z6781,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u63 Z3274 63),(R Z6796 u88 88),(R u1 Z8 1)⟩,⟨(R u79 Z751 79),Z4186,(R (R Z7673 u44 44) u108 108),(R u79 Z751 79)⟩,⟨(R Z1657 u88 88),Z4954,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2396 u102 102),(R Z5801 u102 102),(R Z2396 u102 102),(R Z2396 u102 102)⟩⟩,⟨⟨Z176,Z3543,Z6980,Z176⟩,⟨Z973,Z4488,Z973,Z973⟩,⟨Z1894,(R Z5157 u102 102),Z1894,Z1894⟩,⟨(R u113 Z2577 113),Z6052,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3741,(R Z7188 u88 88),(R u65 Z440 65)⟩,⟨(R u22 Z1193 22),Z4668,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2037,Z5303,Z2037,Z2037⟩,⟨(R u49 Z2917 49),Z6272,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z617 u108 108),(R Z4010 u72 72),(R Z7409 u88 88),(R Z617 u108 108)⟩,⟨Z1411,(R Z4826 u72 72),Z1411,Z1411⟩,⟨(R Z2212 u44 44),(R Z5663 u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3140 63),Z6574,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3325,(R (R Z6864 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R u15 Z768 15),Z4236,(R (R Z7754 u44 44) u108 108),(R u15 Z768 15)⟩,⟨Z1736,Z5008,Z1736,Z1736⟩,⟨(R Z2475 u44 44),Z5827,(R Z2475 u44 44),(R Z2475 u44 44)⟩⟩,⟨⟨(R u65 Z221 65),Z3613,Z7015,(R u65 Z221 65)⟩,⟨(R Z1017 u88 88),Z4532,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z1929,Z5177,Z1929,Z1929⟩,⟨(R u116 Z2681 116),Z6095,(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨(R u90 Z488 90),Z3847,(R Z7214 u88 88),(R u90 Z488 90)⟩,⟨Z1287,Z4730,Z1287,Z1287⟩,⟨Z2086,Z5458,Z2086,Z2086⟩,⟨Z2976,Z6344,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z659 79),(R Z4046 u72 72),(R Z7502 u88 88),(R u79 Z659 79)⟩,⟨(R u90 Z1432 90),(R Z4853 u72 72),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2318,(R Z5723 u102 102),Z2318,Z2318⟩,⟨(R Z3199 u30 30),Z6624,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3433,Z6909,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4342,Z7799,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1796,Z5032,Z1796,Z1796⟩,⟨(R u49 Z2524 49),Z5862,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z3645,(R Z7054 u88 88),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨(R u22 Z1079 22),Z4576,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z1945,(R Z5238 u102 102),Z1945,Z1945⟩,⟨(R u113 Z2732 113),Z6138,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z512,Z3879,(R (R Z7283 u44 44) u108 108),Z512⟩,⟨(R u90 Z1330 90),(R Z4753 u72 72),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2133,Z5488,Z2133,Z2133⟩,⟨(R u63 Z3019 63),(R Z6398 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z706,Z4096,(R Z7539 u88 88),Z706⟩,⟨(R u94 Z1480 94),(R Z4876 u72 72),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2349,(R Z5753 u102 102),Z2349,Z2349⟩,⟨Z3224,(R (R Z6685 u44 44) u108 108),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3493,(R (R Z6941 u44 44) u108 108),(R u65 Z126 65)⟩,⟨Z939,Z4440,(R (R Z7833 u44 44) u108 108),Z939⟩,⟨Z1831,Z5066,Z1831,Z1831⟩,⟨(R u113 Z2540 113),Z5994,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z365,Z3686,(R (R Z7147 u44 44) u108 108),Z365⟩,⟨Z1155,Z4622,Z1155,Z1155⟩,⟨Z2009,Z5273,Z2009,Z2009⟩,⟨(R u127 (R u120 Z2837 120) 127),Z6200,(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨Z568,(R Z3974 u72 72),(R Z7318 u88 88),Z568⟩,⟨Z1371,(R Z4777 u72 72),Z1371,Z1371⟩,⟨Z2168,Z5607,Z2168,Z2168⟩,⟨(R (R Z3092 u44 44) u52 52),(R (R Z6474 u44 44) u108 108),(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨(R u15 Z730 15),Z4146,(R Z7563 u88 88),(R u15 Z730 15)⟩,⟨Z1553,(R Z4900 u72 72),Z1553,Z1553⟩,⟨Z2365,Z5774,Z2365,Z2365⟩,⟨(R u127 Z3252 127),Z6744,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3294 127),(R Z6804 u88 88),(R u65 Z20 65)⟩,⟨(R u79 Z755 79),Z4204,Z7733,(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4959,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2400 u102 102),(R Z5807 u102 102),(R Z2400 u102 102),(R Z2400 u102 102)⟩⟩,⟨⟨(R Z188 u72 72),Z3561,Z6995,(R Z188 u72 72)⟩,⟨Z981,Z4500,Z981,Z981⟩,⟨Z1912,(R Z5161 u102 102),Z1912,Z1912⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6066,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨(R u65 Z449 65),Z3759,Z7195,(R u65 Z449 65)⟩,⟨Z1235,Z4680,Z1235,Z1235⟩,⟨Z2045,Z5432,Z2045,Z2045⟩,⟨(R u49 Z2932 49),Z6287,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4018 u72 72),Z7427,(R u15 Z622 15)⟩,⟨(R Z1416 u26 26),(R Z4834 u72 72),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2230,(R Z5708 u102 102),Z2230,Z2230⟩,⟨(R u127 Z3154 127),(R (R Z6584 u44 44) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3355,(R (R Z6876 u44 44) u108 108),(R u1 Z38 1)⟩,⟨(R u79 Z790 79),Z4252,(R (R Z7762 u44 44) u108 108),(R u79 Z790 79)⟩,⟨(R Z1759 u102 102),Z5014,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2479 u44 44),Z5833,(R Z2479 u44 44),(R Z2479 u44 44)⟩⟩,⟨⟨(R u65 Z232 65),Z3617,Z7020,(R u65 Z232 65)⟩,⟨(R u22 Z1031 22),Z4540,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z1933,Z5183,Z1933,Z1933⟩,⟨(R u120 (R u116 Z2686 116) 120),Z6102,(R u120 (R u116 Z2686 116) 120),(R u120 (R u116 Z2686 116) 120)⟩⟩,⟨⟨(R u90 Z495 90),Z3858,Z7236,(R u90 Z495 90)⟩,⟨(R u90 Z1318 90),(R Z4736 u72 72),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2107,Z5463,Z2107,Z2107⟩,⟨(R u90 Z2995 90),(R Z6356 u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z676,Z4062,(R (R (R Z7507 u44 44) u88 88) u108 108),Z676⟩,⟨(R u90 Z1436 90),(R Z4858 u72 72),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2327,Z5727,Z2327,Z2327⟩,⟨Z3208,(R (R Z6654 u44 44) u108 108),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3452,Z6916,(R u65 Z71 65)⟩,⟨(R Z888 u26 26),Z4352,Z7806,(R Z888 u26 26)⟩,⟨Z1800,Z5038,Z1800,Z1800⟩,⟨(R u113 Z2528 113),Z5907,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z300,Z3656,(R (R Z7077 u44 44) u108 108),Z300⟩,⟨(R u22 Z1086 22),(R Z4590 u102 102),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z1977,Z5246,Z1977,Z1977⟩,⟨(R u113 Z2743 113),(R (R Z6151 u44 44) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z539 79),Z3883,(R Z7293 u88 88),(R u79 Z539 79)⟩,⟨(R u90 Z1334 90),(R Z4758 u72 72),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2141,Z5495,Z2141,Z2141⟩,⟨(R u63 Z3037 63),Z6420,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z710,Z4108,(R Z7545 u88 88),Z710⟩,⟨Z1499,(R Z4881 u72 72),Z1499,Z1499⟩,⟨Z2353,(R Z5759 u102 102),Z2353,Z2353⟩,⟨(R u63 Z3235 63),Z6695,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3500,(R Z6946 u88 88),(R u65 Z130 65)⟩,⟨Z949,Z4454,(R (R Z7845 u44 44) u108 108),Z949⟩,⟨Z1848,Z5094,Z1848,Z1848⟩,⟨(R u49 Z2548 49),(R (R Z6010 u44 44) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z374,Z3703,(R (R Z7158 u44 44) u108 108),Z374⟩,⟨Z1174,Z4630,Z1174,Z1174⟩,⟨Z2019,(R Z5280 u102 102),Z2019,Z2019⟩,⟨(R u127 Z2847 127),(R (R Z6215 u44 44) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z3982 u72 72),Z7342,(R Z588 u44 44)⟩,⟨Z1388,(R Z4800 u72 72),Z1388,Z1388⟩,⟨Z2172,(R Z5620 u102 102),Z2172,Z2172⟩,⟨(R (R Z3096 u44 44) u52 52),Z6478,(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4154 u102 102),Z7645,(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z4914,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2369,Z5784,Z2369,Z2369⟩,⟨(R u127 Z3257 127),(R (R Z6759 u44 44) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 (R u120 Z3298 120) 127),Z6827,(R u65 Z24 65)⟩,⟨(R u15 Z760 15),Z4214,Z7742,(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4981,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5813 u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨(R Z192 u72 72),Z3579,Z7000,(R Z192 u72 72)⟩,⟨(R Z995 u52 52),Z4514,(R Z995 u52 52),(R Z995 u52 52)⟩,⟨(R Z1919 u102 102),Z5166,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2632 113),Z6076,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z459,Z3763,(R Z7203 u88 88),Z459⟩,⟨(R Z1259 u26 26),Z4696,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2056 u56 56),Z5443,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u113 Z2947 113),Z6300,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4026 u72 72),(R (R Z7469 u44 44) u108 108),(R u15 Z634 15)⟩,⟨(R u90 Z1424 90),(R Z4841 u72 72),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2237 u108 108),Z5712,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3165 127),Z6607,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3394,Z6891,(R u1 Z43 1)⟩,⟨Z811,Z4326,(R (R Z7777 u44 44) u108 108),Z811⟩,⟨(R Z1763 u102 102),(R Z5022 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2502 u108 108),Z5839,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨Z247,Z3632,(R (R Z7029 u44 44) u108 108),Z247⟩,⟨Z1065,Z4552,Z1065,Z1065⟩,⟨Z1937,Z5211,Z1937,Z1937⟩,⟨(R u116 Z2693 116),(R Z6114 u88 88),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u90 Z499 90),Z3863,Z7255,(R u90 Z499 90)⟩,⟨(R u90 Z1322 90),(R Z4741 u72 72),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2113,Z5471,Z2113,Z2113⟩,⟨Z3003,(R Z6368 u88 88),Z3003,Z3003⟩⟩,⟨⟨(R Z694 u30 30),Z4076,(R Z7523 u88 88),(R Z694 u30 30)⟩,⟨Z1445,(R Z4863 u72 72),Z1445,Z1445⟩,⟨Z2338,Z5732,Z2338,Z2338⟩,⟨Z3214,Z6668,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3458,(R (R Z6927 u44 44) u108 108),(R u1 Z91 1)⟩,⟨Z917,Z4364,(R (R Z7811 u44 44) u108 108),Z917⟩,⟨Z1813,Z5043,Z1813,Z1813⟩,⟨(R u113 Z2532 113),Z5947,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3670,(R Z7093 u88 88),(R u15 Z317 15)⟩,⟨(R u22 Z1095 22),(R Z4600 u102 102),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z1989,Z5260,Z1989,Z1989⟩,⟨Z2753,Z6164,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z550 79),(R Z3895 u72 72),Z7305,(R u79 Z550 79)⟩,⟨Z1344,(R Z4766 u72 72),Z1344,Z1344⟩,⟨Z2145,Z5508,Z2145,Z2145⟩,⟨(R u127 Z3051 127),(R (R Z6432 u44 44) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u94 Z714 94),Z4122,(R Z7550 u88 88),(R u94 Z714 94)⟩,⟨(R u94 (R u90 Z1532 90) 94),(R Z4885 u72 72),(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨Z2357,Z5764,Z2357,Z2357⟩,⟨(R u63 Z3241 63),(R Z6717 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨Z158,Z3510,(R Z6952 u88 88),Z158⟩,⟨Z964,Z4468,Z964,Z964⟩,⟨(R u116 Z1860 116),(R Z5129 u102 102),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6022,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩⟩,⟨⟨Z378,Z3719,Z7169,Z378⟩,⟨(R Z1180 u88 88),Z4642,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2027,Z5285,Z2027,Z2027⟩,⟨(R u120 (R u116 Z2886 116) 120),Z6228,(R u120 (R u116 Z2886 116) 120),(R u120 (R u116 Z2886 116) 120)⟩⟩,⟨⟨Z602,(R Z3998 u72 72),(R (R Z7383 u44 44) u108 108),Z602⟩,⟨Z1393,(R (R Z4804 u72 72) u102 102),Z1393,Z1393⟩,⟨Z2182,Z5627,Z2182,Z2182⟩,⟨(R u116 Z3108 116),Z6544,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u79 Z743 79),Z4164,Z7656,(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z4922,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2380,(R Z5791 u102 102),Z2380,Z2380⟩,⟨(R u127 Z3261 127),(R (R Z6774 u44 44) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3318,Z6844,(R u65 Z28 65)⟩,⟨(R u15 Z764 15),Z4228,Z7747,(R u15 Z764 15)⟩,⟨Z1729,(R Z4993 u102 102),Z1729,Z1729⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5819,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3593,Z7010,(R u1 Z201 1)⟩,⟨(R u116 Z1006 116),Z4522,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z1925,Z5171,Z1925,Z1925⟩,⟨(R u113 Z2636 113),(R (R Z6083 u44 44) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3774,(R Z7208 u88 88),(R Z483 u26 26)⟩,⟨(R u90 Z1265 90),Z4714,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u120 Z2073 120),Z5454,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u113 Z2956 113),Z6323,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4034 u72 72),(R (R Z7482 u44 44) u108 108),(R u79 Z648 79)⟩,⟨Z1428,(R Z4849 u72 72),Z1428,Z1428⟩,⟨Z2295,(R Z5717 u102 102),Z2295,Z2295⟩,⟨Z3182,(R (R Z6612 u44 44) u108 108),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3417,(R Z6903 u88 88),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4334 u102 102),(R (R Z7790 u44 44) u108 108),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1783,(R Z5027 u102 102),Z1783,Z1783⟩,⟨(R u49 Z2509 49),Z5853,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R u22 Z264 22),Z3639,Z7037,(R u22 Z264 22)⟩,⟨(R Z1072 u86 86),Z4564,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1941,Z5220,Z1941,Z1941⟩,⟨(R u49 Z2707 49),Z6130,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z503,Z3873,Z7270,Z503⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z4747 u72 72),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2121,Z5483,Z2121,Z2121⟩,⟨Z3008,(R (R (R Z6383 u44 44) u88 88) u108 108),Z3008,Z3008⟩⟩,⟨⟨Z702,(R Z4086 u102 102),(R Z7529 u88 88),Z702⟩,⟨(R Z1469 u30 30),(R (R Z4869 u72 72) u102 102),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2344,Z5743,Z2344,Z2344⟩,⟨Z3220,(R (R Z6676 u44 44) u108 108),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3465,Z6936,(R u65 Z115 65)⟩,⟨Z926,Z4426,(R (R Z7818 u44 44) u108 108),Z926⟩,⟨Z1818,Z5052,Z1818,Z1818⟩,⟨(R u113 Z2536 113),Z5978,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3680,Z7129,(R u79 Z343 79)⟩,⟨Z1130,(R Z4608 u102 102),Z1130,Z1130⟩,⟨Z2001,Z5267,Z2001,Z2001⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6178 u88 88),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z557 79),Z3931,(R Z7313 u88 88),(R u79 Z557 79)⟩,⟨Z1357,(R Z4773 u72 72),Z1357,Z1357⟩,⟨Z2155,(R Z5599 u102 102),Z2155,Z2155⟩,⟨(R u127 Z3062 127),Z6462,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z719,Z4138,(R (R (R Z7557 u44 44) u88 88) u108 108),Z719⟩,⟨(R u94 (R u90 Z1539 90) 94),(R Z4894 u72 72),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨Z2361,Z5769,Z2361,Z2361⟩,⟨(R u127 Z3248 127),(R Z6734 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z162,Z3536,(R Z6958 u88 88),Z162⟩,⟨Z969,(R Z4478 u102 102),Z969,Z969⟩,⟨Z1873,Z5150,Z1873,Z1873⟩,⟨(R u113 Z2572 113),Z6043,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3735,Z7181,(R u1 Z415 1)⟩,⟨(R u22 Z1185 22),Z4652,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2031,Z5296,Z2031,Z2031⟩,⟨(R u120 (R u116 Z2897 116) 120),Z6236,(R u120 (R u116 Z2897 116) 120),(R u120 (R u116 Z2897 116) 120)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4003 u72 72),(R Z7399 u88 88),(R Z613 u108 108)⟩,⟨Z1401,(R Z4808 u72 72),Z1401,Z1401⟩,⟨(R Z2186 u108 108),Z5639,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3124,(R (R Z6552 u44 44) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z747 79),Z4174,Z7667,(R u79 Z747 79)⟩,⟨(R Z1629 u30 30),(R Z4928 u102 102),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2387,(R Z5796 u102 102),Z2387,Z2387⟩,⟨(R u63 Z3267 63),(R (R Z6788 u44 44) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3291 127),(R Z6799 u88 88),(R u1 Z9 1)⟩,⟨(R u79 Z752 79),Z4188,(R (R Z7678 u44 44) u108 108),(R u79 Z752 79)⟩,⟨Z1659,Z4955,Z1659,Z1659⟩,⟨Z2397,(R Z5802 u102 102),Z2397,Z2397⟩⟩,⟨⟨Z181,Z3553,Z6992,Z181⟩,⟨Z975,Z4494,Z975,Z975⟩,⟨Z1896,(R Z5158 u102 102),Z1896,Z1896⟩,⟨(R u49 Z2607 49),Z6054,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3746,Z7190,(R u65 Z441 65)⟩,⟨(R u22 Z1194 22),Z4672,(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2039,Z5308,Z2039,Z2039⟩,⟨(R u49 Z2920 49),(R (R Z6274 u44 44) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z618,(R Z4012 u72 72),(R Z7410 u88 88),Z618⟩,⟨Z1412,(R Z4827 u72 72),Z1412,Z1412⟩,⟨(R Z2214 u44 44),(R Z5676 u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3151 127),Z6580,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3327,(R (R Z6869 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R u79 Z785 79),Z4238,Z7758,(R u79 Z785 79)⟩,⟨Z1737,Z5010,Z1737,Z1737⟩,⟨(R Z2476 u44 44),Z5828,(R Z2476 u44 44),(R Z2476 u44 44)⟩⟩,⟨⟨(R u65 Z225 65),Z3614,Z7016,(R u65 Z225 65)⟩,⟨Z1023,Z4534,Z1023,Z1023⟩,⟨Z1930,Z5178,Z1930,Z1930⟩,⟨(R u116 Z2683 116),Z6096,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨Z489,Z3848,(R (R Z7222 u44 44) u108 108),Z489⟩,⟨(R u94 (R u90 Z1315 90) 94),Z4732,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2087,Z5459,Z2087,Z2087⟩,⟨Z2977,Z6346,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z660 79),(R Z4048 u72 72),(R Z7503 u88 88),(R u79 Z660 79)⟩,⟨(R u90 Z1433 90),(R Z4854 u72 72),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2319,(R Z5724 u102 102),Z2319,Z2319⟩,⟨(R Z3200 u30 30),Z6628,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3434,Z6910,(R u65 Z68 65)⟩,⟨Z864,Z4344,Z7801,Z864⟩,⟨Z1797,Z5034,Z1797,Z1797⟩,⟨(R u113 Z2525 113),Z5864,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z3647,Z7056,(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨(R u22 Z1080 22),Z4584,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z1946,Z5240,Z1946,Z1946⟩,⟨(R u113 Z2733 113),Z6139,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z518 15),Z3880,(R (R Z7285 u44 44) u108 108),(R u15 Z518 15)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z4755 u72 72),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2134,Z5490,Z2134,Z2134⟩,⟨(R u63 Z3023 63),Z6402,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u94 Z707 94),Z4098,(R (R (R Z7541 u44 44) u88 88) u108 108),(R u94 Z707 94)⟩,⟨(R u94 Z1481 94),(R Z4877 u72 72),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2350,(R Z5754 u102 102),Z2350,Z2350⟩,⟨(R u63 Z3232 63),(R (R Z6686 u44 44) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3495,Z6942,(R u65 Z127 65)⟩,⟨Z940,Z4448,(R (R Z7836 u44 44) u108 108),Z940⟩,⟨(R (R Z1843 u44 44) u52 52),Z5089,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2541,Z5999,Z2541,Z2541⟩⟩,⟨⟨Z366,Z3690,Z7148,Z366⟩,⟨Z1167,Z4624,Z1167,Z1167⟩,⟨Z2010,(R Z5277 u102 102),Z2010,Z2010⟩,⟨(R u127 (R u120 Z2840 120) 127),Z6204,(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨Z579,(R Z3976 u72 72),(R Z7319 u88 88),Z579⟩,⟨Z1375,(R Z4780 u72 72),Z1375,Z1375⟩,⟨Z2169,(R Z5608 u102 102),Z2169,Z2169⟩,⟨(R Z3093 u52 52),(R (R Z6475 u44 44) u108 108),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u15 Z731 15),Z4148,(R Z7566 u88 88),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z4903 u72 72),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2366,Z5775,Z2366,Z2366⟩,⟨(R u127 Z3253 127),Z6749,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 (R u120 Z3295 120) 127),(R Z6805 u88 88),(R u65 Z21 65)⟩,⟨(R u79 Z757 79),Z4206,(R (R Z7736 u44 44) u108 108),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4962,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2401,(R Z5809 u102 102),Z2401,Z2401⟩⟩,⟨⟨(R Z189 u72 72),Z3572,(R (R Z6996 u44 44) u108 108),(R Z189 u72 72)⟩,⟨Z982,Z4506,Z982,Z982⟩,⟨Z1913,(R Z5163 u102 102),Z1913,Z1913⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6071,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3760,(R (R Z7197 u44 44) u108 108),(R u65 Z450 65)⟩,⟨Z1247,Z4688,Z1247,Z1247⟩,⟨Z2048,Z5436,Z2048,Z2048⟩,⟨(R u113 Z2940 113),(R Z6294 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4020 u72 72),(R (R Z7429 u44 44) u108 108),(R u15 Z630 15)⟩,⟨(R u90 Z1421 90),(R Z4836 u72 72),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2231,Z5709,Z2231,Z2231⟩,⟨(R u127 Z3162 127),Z6586,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3357,(R (R Z6877 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u79 Z791 79),Z4318,Z7764,(R u79 Z791 79)⟩,⟨(R Z1760 u102 102),Z5015,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2494,Z5834,Z2494,Z2494⟩⟩,⟨⟨(R u65 Z233 65),Z3618,Z7021,(R u65 Z233 65)⟩,⟨(R u22 Z1032 22),Z4546,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1934,Z5186,Z1934,Z1934⟩,⟨(R u120 (R u116 Z2690 116) 120),Z6103,(R u120 (R u116 Z2690 116) 120),(R u120 (R u116 Z2690 116) 120)⟩⟩,⟨⟨Z496,Z3859,Z7237,Z496⟩,⟨(R u94 (R u90 Z1319 90) 94),(R Z4738 u72 72),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2108,(R Z5464 u102 102),Z2108,Z2108⟩,⟨Z2997,(R Z6362 u88 88),Z2997,Z2997⟩⟩,⟨⟨Z682,Z4064,(R Z7508 u88 88),Z682⟩,⟨Z1437,(R (R Z4859 u72 72) u102 102),Z1437,Z1437⟩,⟨Z2328,Z5728,Z2328,Z2328⟩,⟨Z3211,(R (R Z6655 u44 44) u108 108),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z87,Z3454,Z6917,Z87⟩,⟨(R u90 Z904 90),Z4354,Z7807,(R u90 Z904 90)⟩,⟨Z1808,Z5040,Z1808,Z1808⟩,⟨(R u113 Z2529 113),Z5915,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3661,(R Z7085 u88 88),(R u15 Z308 15)⟩,⟨(R u22 Z1088 22),(R Z4592 u102 102),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z1978,Z5247,Z1978,Z1978⟩,⟨(R u113 Z2744 113),(R (R Z6152 u44 44) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z543 79),Z3884,Z7294,(R u79 Z543 79)⟩,⟨(R u90 Z1338 90),(R (R Z4759 u72 72) u102 102),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2142,Z5499,Z2142,Z2142⟩,⟨(R u127 Z3045 127),Z6424,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u94 Z711 94),Z4116,(R Z7546 u88 88),(R u94 Z711 94)⟩,⟨(R u94 (R u90 Z1527 90) 94),(R Z4882 u72 72),(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨Z2354,Z5761,Z2354,Z2354⟩,⟨(R u63 Z3237 63),Z6712,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z141,Z3505,(R Z6947 u88 88),Z141⟩,⟨Z951,Z4456,(R (R Z7848 u44 44) u108 108),Z951⟩,⟨(R u116 Z1850 116),Z5095,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u49 Z2549 49),(R (R Z6011 u44 44) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z375,Z3710,(R (R Z7163 u44 44) u108 108),Z375⟩,⟨(R Z1176 u88 88),Z4632,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2022,(R Z5281 u102 102),Z2022,Z2022⟩,⟨(R u127 Z2849 127),(R (R Z6216 u44 44) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z3984 u72 72),(R (R Z7357 u44 44) u108 108),(R Z590 u44 44)⟩,⟨Z1389,(R Z4801 u72 72),Z1389,Z1389⟩,⟨Z2179,(R Z5621 u102 102),Z2179,Z2179⟩,⟨(R (R Z3097 u44 44) u52 52),Z6486,(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4156 u102 102),(R (R Z7647 u44 44) u108 108),(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z4916,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2375,Z5785,Z2375,Z2375⟩,⟨(R u127 Z3258 127),Z6760,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 (R u120 Z3299 120) 127),Z6840,(R u65 Z25 65)⟩,⟨(R u15 Z761 15),Z4216,(R (R Z7743 u44 44) u108 108),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4982 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5816 u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨(R Z193 u72 72),Z3581,(R (R Z7004 u44 44) u108 108),(R Z193 u72 72)⟩,⟨(R u116 Z1000 116),Z4516,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R Z1920 u102 102),Z5167,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2633 113),Z6078,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z472,Z3764,(R Z7205 u88 88),Z472⟩,⟨(R Z1260 u26 26),Z4704,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2061,Z5446,Z2061,Z2061⟩,⟨(R u113 Z2952 113),Z6302,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4028 u72 72),Z7472,(R u79 Z645 79)⟩,⟨Z1425,(R Z4845 u72 72),Z1425,Z1425⟩,⟨(R Z2238 u108 108),Z5713,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3166 127),Z6608,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3395,(R (R Z6896 u44 44) u108 108),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4328,(R (R Z7782 u44 44) u108 108),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1765,(R Z5023 u102 102),Z1765,Z1765⟩,⟨(R Z2503 u108 108),Z5841,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u22 Z261 22),Z3633,(R (R Z7030 u44 44) u108 108),(R u22 Z261 22)⟩,⟨Z1069,(R Z4554 u102 102),Z1069,Z1069⟩,⟨Z1938,Z5212,Z1938,Z1938⟩,⟨(R u116 Z2697 116),Z6118,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z500,Z3864,(R (R Z7260 u44 44) u108 108),Z500⟩,⟨(R u90 Z1323 90),(R (R Z4742 u72 72) u102 102),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2115,(R Z5474 u102 102),Z2115,Z2115⟩,⟨(R u90 Z3004 90),(R Z6375 u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R Z695 u30 30),Z4080,(R Z7524 u88 88),(R Z695 u30 30)⟩,⟨Z1447,(R Z4864 u72 72),Z1447,Z1447⟩,⟨Z2339,Z5736,Z2339,Z2339⟩,⟨Z3215,Z6670,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3460,(R Z6932 u88 88),(R u1 Z92 1)⟩,⟨Z922,Z4366,Z7813,Z922⟩,⟨Z1814,Z5045,Z1814,Z1814⟩,⟨(R u113 Z2533 113),Z5954,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3671,(R Z7094 u88 88),(R u15 Z320 15)⟩,⟨(R (R u22 Z1097 22) u30 30),(R Z4602 u102 102),(R (R u22 Z1097 22) u30 30),(R (R u22 Z1097 22) u30 30)⟩,⟨Z1990,Z5261,Z1990,Z1990⟩,⟨(R u22 Z2773 22),Z6172,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u79 Z551 79),Z3903,(R Z7307 u88 88),(R u79 Z551 79)⟩,⟨Z1349,(R Z4769 u72 72),Z1349,Z1349⟩,⟨Z2146,Z5587,Z2146,Z2146⟩,⟨(R u127 Z3056 127),Z6434,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z715,Z4124,(R Z7551 u88 88),Z715⟩,⟨(R u94 (R u90 Z1533 90) 94),(R Z4888 u72 72),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨Z2358,Z5766,Z2358,Z2358⟩,⟨(R u63 Z3242 63),Z6719,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨Z159,Z3527,(R (R (R Z6954 u44 44) u88 88) u108 108),Z159⟩,⟨Z965,Z4470,Z965,Z965⟩,⟨(R u116 Z1863 116),(R Z5139 u102 102),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6030,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩⟩,⟨⟨Z379,Z3722,Z7173,Z379⟩,⟨Z1181,Z4644,Z1181,Z1181⟩,⟨Z2028,Z5287,Z2028,Z2028⟩,⟨(R u120 Z2888 120),Z6230,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z605,(R Z4000 u72 72),(R (R Z7390 u44 44) u108 108),Z605⟩,⟨Z1394,(R Z4805 u72 72),Z1394,Z1394⟩,⟨(R Z2183 u108 108),Z5628,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u116 Z3112 116),Z6547,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u79 Z744 79),Z4168,Z7660,(R u79 Z744 79)⟩,⟨Z1606,Z4924,Z1606,Z1606⟩,⟨Z2381,(R Z5792 u102 102),Z2381,Z2381⟩,⟨(R u127 Z3263 127),Z6775,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3320,Z6849,(R u65 Z29 65)⟩,⟨(R u15 Z765 15),Z4230,(R (R Z7749 u44 44) u108 108),(R u15 Z765 15)⟩,⟨Z1733,Z4995,Z1733,Z1733⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5823,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R u1 Z206 1),Z3594,(R (R Z7011 u44 44) u108 108),(R u1 Z206 1)⟩,⟨(R u116 Z1011 116),Z4524,(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨Z1926,Z5172,Z1926,Z1926⟩,⟨(R u120 (R u116 Z2678 116) 120),(R (R Z6084 u44 44) u108 108),(R u120 (R u116 Z2678 116) 120),(R u120 (R u116 Z2678 116) 120)⟩⟩,⟨⟨(R Z484 u26 26),Z3823,(R (R (R Z7210 u44 44) u88 88) u108 108),(R Z484 u26 26)⟩,⟨(R u90 Z1268 90),Z4716,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R (R Z2078 u72 72) u102 102),(R Z5455 u102 102),(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u113 Z2958 113),Z6328,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4036 u72 72),(R Z7491 u88 88),(R u79 Z656 79)⟩,⟨Z1429,(R (R Z4850 u72 72) u102 102),Z1429,Z1429⟩,⟨Z2300,(R Z5718 u102 102),Z2300,Z2300⟩,⟨Z3188,Z6615,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3418,Z6905,(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4336 u102 102),Z7793,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1786,(R Z5028 u102 102),Z1786,Z1786⟩,⟨(R u49 Z2511 49),Z5855,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u22 Z267 22),Z3641,(R Z7039 u88 88),(R u22 Z267 22)⟩,⟨(R Z1074 u86 86),Z4568,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1942,Z5221,Z1942,Z1942⟩,⟨(R u49 Z2719 49),Z6131,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u90 Z504 90),Z3874,(R (R Z7273 u44 44) u108 108),(R u90 Z504 90)⟩,⟨(R u94 (R u90 Z1327 90) 94),(R Z4749 u72 72),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨Z2122,Z5484,Z2122,Z2122⟩,⟨(R u90 Z3010 90),(R (R (R Z6384 u44 44) u88 88) u108 108),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u94 Z703 94),(R Z4088 u102 102),(R Z7530 u88 88),(R u94 Z703 94)⟩,⟨(R Z1470 u30 30),(R (R Z4871 u72 72) u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2345,Z5748,Z2345,Z2345⟩,⟨(R u94 Z3221 94),(R (R Z6682 u44 44) u108 108),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3467,Z6937,(R u65 Z116 65)⟩,⟨Z935,Z4428,Z7822,Z935⟩,⟨Z1819,Z5053,Z1819,Z1819⟩,⟨(R u113 Z2537 113),Z5990,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3682,(R (R Z7132 u44 44) u108 108),(R u79 Z344 79)⟩,⟨Z1150,(R Z4616 u102 102),Z1150,Z1150⟩,⟨Z2002,(R Z5268 u102 102),Z2002,Z2002⟩,⟨Z2806,Z6184,Z2806,Z2806⟩⟩,⟨⟨Z562,Z3950,(R Z7314 u88 88),Z562⟩,⟨Z1361,(R Z4774 u72 72),Z1361,Z1361⟩,⟨Z2156,Z5601,Z2156,Z2156⟩,⟨(R u127 Z3063 127),Z6464,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4140,(R (R (R Z7559 u44 44) u88 88) u108 108),(R u15 Z726 15)⟩,⟨(R u94 Z1542 94),(R Z4896 u72 72),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2362,Z5770,Z2362,Z2362⟩,⟨(R u127 Z3249 127),Z6738,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨Z164,Z3538,(R (R Z6966 u44 44) u108 108),Z164⟩,⟨Z970,(R Z4480 u102 102),Z970,Z970⟩,⟨Z1879,Z5151,Z1879,Z1879⟩,⟨(R u113 Z2573 113),Z6044,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3737,(R (R Z7183 u44 44) u108 108),(R u1 Z426 1)⟩,⟨Z1187,Z4656,Z1187,Z1187⟩,⟨Z2032,Z5297,Z2032,Z2032⟩,⟨(R u120 (R u116 Z2902 116) 120),Z6255,(R u120 (R u116 Z2902 116) 120),(R u120 (R u116 Z2902 116) 120)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4004 u72 72),(R Z7401 u88 88),(R Z614 u108 108)⟩,⟨Z1402,(R Z4809 u72 72),Z1402,Z1402⟩,⟨Z2187,Z5643,Z2187,Z2187⟩,⟨(R u63 Z3126 63),Z6555,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4176,(R (R Z7668 u44 44) u108 108),(R u79 Z748 79)⟩,⟨(R Z1630 u30 30),Z4930,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2390,(R Z5797 u102 102),Z2390,Z2390⟩,⟨(R u63 Z3268 63),Z6791,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u127 (R u120 Z3292 120) 127),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u1 Z18 1)⟩,⟨(R u79 Z753 79),Z4194,(R (R Z7680 u44 44) u108 108),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4957 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2398 u102 102),(R Z5803 u102 102),(R Z2398 u102 102),(R Z2398 u102 102)⟩⟩,⟨⟨Z182,Z3555,Z6993,Z182⟩,⟨Z976,Z4496,Z976,Z976⟩,⟨Z1897,(R Z5159 u102 102),Z1897,Z1897⟩,⟨(R u49 Z2609 49),Z6062,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3756,Z7192,(R u65 Z446 65)⟩,⟨(R u22 Z1196 22),Z4676,(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2041,Z5312,Z2041,Z2041⟩,⟨(R u49 Z2921 49),(R (R Z6275 u44 44) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4014 u72 72) u102 102),Z7411,(R u15 Z619 15)⟩,⟨Z1413,(R Z4828 u72 72),Z1413,Z1413⟩,⟨Z2215,Z5683,Z2215,Z2215⟩,⟨(R u127 Z3152 127),(R (R Z6582 u44 44) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨Z35,Z3328,Z6870,Z35⟩,⟨(R u79 Z787 79),Z4248,(R (R Z7759 u44 44) u108 108),(R u79 Z787 79)⟩,⟨Z1753,(R Z5012 u102 102),Z1753,Z1753⟩,⟨(R Z2477 u44 44),Z5830,(R Z2477 u44 44),(R Z2477 u44 44)⟩⟩,⟨⟨(R u65 Z226 65),Z3615,(R (R Z7017 u44 44) u108 108),(R u65 Z226 65)⟩,⟨(R u22 Z1025 22),Z4536,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1931,Z5179,Z1931,Z1931⟩,⟨(R u120 (R u116 Z2684 116) 120),Z6098,(R u120 (R u116 Z2684 116) 120),(R u120 (R u116 Z2684 116) 120)⟩⟩,⟨⟨(R u90 Z491 90),Z3849,Z7231,(R u90 Z491 90)⟩,⟨(R u90 Z1316 90),(R Z4733 u72 72),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2096,Z5460,Z2096,Z2096⟩,⟨(R Z2989 u26 26),(R Z6352 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z669,Z4052,(R Z7504 u88 88),Z669⟩,⟨(R u90 Z1434 90),(R Z4855 u72 72),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨Z2321,Z5725,Z2321,Z2321⟩,⟨(R Z3201 u30 30),(R (R Z6636 u44 44) u108 108),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3437,(R (R Z6912 u44 44) u108 108),(R u65 Z69 65)⟩,⟨(R u22 Z876 22),Z4346,(R (R Z7803 u44 44) u108 108),(R u22 Z876 22)⟩,⟨Z1798,Z5035,Z1798,Z1798⟩,⟨(R u113 Z2526 113),Z5865,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3649,(R (R Z7063 u44 44) u108 108),(R (R Z298 u86 86) u102 102)⟩,⟨(R u22 Z1082 22),Z4586,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1948,Z5243,Z1948,Z1948⟩,⟨(R u113 Z2738 113),Z6147,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z519 15),Z3881,(R (R Z7286 u44 44) u108 108),(R u15 Z519 15)⟩,⟨(R u94 (R u90 Z1332 90) 94),(R Z4756 u72 72),(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨Z2135,Z5492,Z2135,Z2135⟩,⟨(R u63 Z3024 63),Z6416,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z708,Z4100,(R Z7542 u88 88),Z708⟩,⟨(R u94 Z1482 94),(R Z4878 u72 72),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2351,(R Z5756 u102 102),Z2351,Z2351⟩,⟨(R u63 Z3233 63),(R (R Z6687 u44 44) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3496,Z6944,(R u65 Z128 65)⟩,⟨Z941,Z4450,Z7839,Z941⟩,⟨Z1845,Z5091,Z1845,Z1845⟩,⟨(R u49 Z2546 49),Z6002,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z369,Z3691,Z7151,Z369⟩,⟨Z1168,Z4626,Z1168,Z1168⟩,⟨Z2015,(R Z5278 u102 102),Z2015,Z2015⟩,⟨(R u127 (R u120 Z2841 120) 127),Z6212,(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨Z586,(R Z3978 u72 72),Z7336,Z586⟩,⟨Z1376,(R Z4782 u72 72),Z1376,Z1376⟩,⟨Z2170,Z5615,Z2170,Z2170⟩,⟨(R Z3094 u44 44),(R (R Z6476 u44 44) u108 108),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z732 15),Z4150,(R (R Z7600 u44 44) u108 108),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z4906,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2367,Z5778,Z2367,Z2367⟩,⟨(R u127 Z3254 127),(R Z6750 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3296 127),(R (R Z6813 u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z758,Z4210,Z7740,Z758⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4965,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5810 u102 102),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨(R Z190 u72 72),Z3575,Z6997,(R Z190 u72 72)⟩,⟨Z984,Z4510,Z984,Z984⟩,⟨Z1917,(R Z5164 u102 102),Z1917,Z1917⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6072,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R u65 Z452 65),Z3761,Z7200,(R u65 Z452 65)⟩,⟨Z1248,Z4692,Z1248,Z1248⟩,⟨(R Z2051 u56 56),Z5439,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u113 Z2943 113),Z6298,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4022 u72 72),Z7432,(R u15 Z631 15)⟩,⟨(R u90 Z1422 90),(R Z4837 u72 72),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2235,Z5710,Z2235,Z2235⟩,⟨(R u127 Z3163 127),Z6594,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3392,Z6886,(R u1 Z41 1)⟩,⟨(R u79 Z794 79),Z4322,Z7765,(R u79 Z794 79)⟩,⟨(R Z1761 u102 102),Z5019,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2496,Z5837,Z2496,Z2496⟩⟩,⟨⟨(R u65 Z237 65),Z3619,(R (R Z7022 u44 44) u108 108),(R u65 Z237 65)⟩,⟨Z1063,Z4548,Z1063,Z1063⟩,⟨Z1935,Z5189,Z1935,Z1935⟩,⟨(R u120 (R u116 Z2691 116) 120),Z6104,(R u120 (R u116 Z2691 116) 120),(R u120 (R u116 Z2691 116) 120)⟩⟩,⟨⟨(R u90 Z497 90),Z3860,Z7249,(R u90 Z497 90)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z4739 u72 72),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2110,Z5466,Z2110,Z2110⟩,⟨(R u90 Z2998 90),(R Z6363 u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R Z692 u30 30),Z4072,(R Z7510 u88 88),(R Z692 u30 30)⟩,⟨Z1438,(R Z4860 u72 72),Z1438,Z1438⟩,⟨Z2329,Z5730,Z2329,Z2329⟩,⟨(R u94 Z3212 94),(R (R Z6656 u44 44) u108 108),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩⟩,⟨⟨⟨Z88,Z3455,(R Z6918 u88 88),Z88⟩,⟨(R u90 Z905 90),Z4356,(R (R Z7808 u44 44) u108 108),(R u90 Z905 90)⟩,⟨Z1809,Z5041,Z1809,Z1809⟩,⟨(R u113 Z2530 113),(R (R Z5935 u44 44) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3663,(R (R (R Z7090 u44 44) u88 88) u108 108),(R u15 Z309 15)⟩,⟨(R u22 Z1089 22),(R Z4594 u102 102),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z1980,Z5258,Z1980,Z1980⟩,⟨(R u113 Z2745 113),Z6154,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z544 79),Z3885,Z7295,(R u79 Z544 79)⟩,⟨Z1341,(R Z4761 u72 72),Z1341,Z1341⟩,⟨Z2143,Z5504,Z2143,Z2143⟩,⟨(R u127 Z3049 127),(R (R Z6430 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z712,Z4118,(R (R (R Z7547 u44 44) u88 88) u108 108),Z712⟩,⟨(R u94 Z1529 94),(R Z4883 u72 72),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2355,Z5762,Z2355,Z2355⟩,⟨(R u63 Z3238 63),Z6714,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨Z146,Z3506,(R Z6949 u88 88),Z146⟩,⟨Z952,Z4464,Z952,Z952⟩,⟨(R u116 Z1854 116),Z5098,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u49 Z2550 49),(R (R Z6012 u44 44) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z376,Z3716,(R (R Z7165 u44 44) u108 108),Z376⟩,⟨(R Z1177 u88 88),Z4634,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2024,(R Z5283 u102 102),Z2024,Z2024⟩,⟨(R u127 Z2850 127),Z6218,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z593,(R Z3990 u72 72),(R (R Z7365 u44 44) u108 108),Z593⟩,⟨Z1390,(R Z4802 u72 72),Z1390,Z1390⟩,⟨Z2180,(R Z5623 u102 102),Z2180,Z2180⟩,⟨(R u116 Z3099 116),Z6539,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u15 Z741 15),Z4158,Z7650,(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z4917,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2377,(R Z5789 u102 102),Z2377,Z2377⟩,⟨(R u127 Z3259 127),Z6762,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 Z3300 127),Z6842,(R u65 Z26 65)⟩,⟨(R u15 Z762 15),(R Z4220 u102 102),Z7744,(R u15 Z762 15)⟩,⟨Z1712,Z4984,Z1712,Z1712⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5817,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨(R u1 Z195 1),Z3589,Z7007,(R u1 Z195 1)⟩,⟨Z1004,(R Z4518 u102 102),Z1004,Z1004⟩,⟨(R Z1922 u102 102),Z5168,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2634 113),Z6080,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z480 u26 26),Z3765,(R Z7206 u88 88),(R Z480 u26 26)⟩,⟨(R u90 Z1262 90),Z4706,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u120 Z2062 120),Z5447,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u113 Z2953 113),Z6303,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4030 u72 72),(R (R Z7474 u44 44) u108 108),(R u79 Z646 79)⟩,⟨Z1426,(R Z4847 u72 72),Z1426,Z1426⟩,⟨(R Z2240 u108 108),Z5715,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3175,(R (R Z6610 u44 44) u108 108),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3397,Z6901,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4330,(R (R Z7787 u44 44) u108 108),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1770,(R Z5024 u102 102),Z1770,Z1770⟩,⟨Z2504,Z5843,Z2504,Z2504⟩⟩,⟨⟨Z262,Z3635,Z7032,Z262⟩,⟨(R Z1070 u86 86),(R Z4556 u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1939,(R Z5213 u102 102),Z1939,Z1939⟩,⟨Z2700,Z6122,Z2700,Z2700⟩⟩,⟨⟨(R u90 Z501 90),Z3866,Z7263,(R u90 Z501 90)⟩,⟨(R u90 Z1324 90),(R Z4744 u72 72),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2116,(R Z5479 u102 102),Z2116,Z2116⟩,⟨(R u90 Z3006 90),(R Z6378 u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R Z696 u30 30),Z4082,(R (R (R Z7526 u44 44) u88 88) u108 108),(R Z696 u30 30)⟩,⟨Z1464,(R Z4866 u72 72),Z1464,Z1464⟩,⟨Z2342,Z5738,Z2342,Z2342⟩,⟨Z3217,(R (R Z6674 u44 44) u108 108),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3462,Z6933,(R u1 Z100 1)⟩,⟨Z924,Z4368,Z7814,Z924⟩,⟨Z1815,Z5047,Z1815,Z1815⟩,⟨(R u113 Z2534 113),Z5960,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3672,(R (R Z7102 u44 44) u108 108),(R u79 Z340 79)⟩,⟨(R (R u22 Z1100 22) u30 30),(R Z4604 u102 102),(R (R u22 Z1100 22) u30 30),(R (R u22 Z1100 22) u30 30)⟩,⟨Z1993,Z5264,Z1993,Z1993⟩,⟨(R u120 Z2781 120),Z6174,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R u79 Z555 79),Z3907,(R Z7308 u88 88),(R u79 Z555 79)⟩,⟨Z1355,(R Z4771 u72 72),Z1355,Z1355⟩,⟨Z2153,Z5591,Z2153,Z2153⟩,⟨(R u127 Z3057 127),Z6442,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u94 Z716 94),Z4130,(R (R (R Z7552 u44 44) u88 88) u108 108),(R u94 Z716 94)⟩,⟨(R u94 Z1536 94),(R Z4889 u72 72),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2359,Z5767,Z2359,Z2359⟩,⟨(R u63 Z3244 63),(R (R Z6726 u44 44) u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨Z160,Z3528,(R Z6955 u88 88),Z160⟩,⟨Z966,Z4472,Z966,Z966⟩,⟨(R Z1866 u108 108),(R Z5148 u102 102),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6034,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩⟩,⟨⟨Z406,Z3724,(R Z7174 u88 88),Z406⟩,⟨(R u22 Z1183 22),Z4646,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2029,Z5288,Z2029,Z2029⟩,⟨(R u120 (R u116 Z2891 116) 120),Z6232,(R u120 (R u116 Z2891 116) 120),(R u120 (R u116 Z2891 116) 120)⟩⟩,⟨⟨Z608,(R Z4001 u72 72),(R (R Z7391 u44 44) u108 108),Z608⟩,⟨Z1399,(R Z4806 u72 72),Z1399,Z1399⟩,⟨(R Z2184 u108 108),Z5630,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u116 Z3115 116),(R (R Z6550 u44 44) u108 108),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u79 Z745 79),Z4170,(R (R Z7662 u44 44) u108 108),(R u79 Z745 79)⟩,⟨(R Z1627 u30 30),Z4926,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2384,(R Z5794 u102 102),Z2384,Z2384⟩,⟨Z3264,(R Z6779 u88 88),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3323,(R (R Z6851 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R u15 Z766 15),Z4232,Z7752,(R u15 Z766 15)⟩,⟨Z1734,Z5002,Z1734,Z1734⟩,⟨Z2454,Z5824,Z2454,Z2454⟩⟩,⟨⟨(R u1 Z207 1),Z3595,Z7012,(R u1 Z207 1)⟩,⟨(R u116 Z1012 116),Z4528,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z1927,Z5173,Z1927,Z1927⟩,⟨(R u120 (R u116 Z2679 116) 120),Z6086,(R u120 (R u116 Z2679 116) 120),(R u120 (R u116 Z2679 116) 120)⟩⟩,⟨⟨(R Z485 u26 26),Z3830,(R Z7211 u88 88),(R Z485 u26 26)⟩,⟨Z1273,Z4718,Z1273,Z1273⟩,⟨Z2083,Z5456,Z2083,Z2083⟩,⟨Z2961,(R (R Z6330 u44 44) u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z657 79),(R Z4042 u72 72),(R (R (R Z7496 u44 44) u88 88) u108 108),(R u79 Z657 79)⟩,⟨Z1430,(R Z4851 u72 72),Z1430,Z1430⟩,⟨Z2304,(R Z5720 u102 102),Z2304,Z2304⟩,⟨Z3194,Z6622,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3420,Z6907,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4338,Z7797,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1787,Z5030,Z1787,Z1787⟩,⟨(R u49 Z2513 49),Z5858,(R u49 Z2513 49),(R u49 Z2513 49)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3642,Z7041,(R (R Z294 u72 72) u86 86)⟩,⟨Z1075,Z4572,Z1075,Z1075⟩,⟨Z1943,Z5236,Z1943,Z1943⟩,⟨(R u113 Z2727 113),Z6132,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u90 Z505 90),Z3875,Z7276,(R u90 Z505 90)⟩,⟨(R u90 Z1328 90),(R Z4750 u72 72),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2130,Z5486,Z2130,Z2130⟩,⟨Z3012,(R Z6386 u88 88),Z3012,Z3012⟩⟩,⟨⟨Z704,Z4090,(R (R (R Z7534 u44 44) u88 88) u108 108),Z704⟩,⟨(R Z1471 u30 30),(R (R Z4872 u72 72) u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2347,Z5749,Z2347,Z2347⟩,⟨(R u94 Z3222 94),(R (R Z6683 u44 44) u108 108),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3488,Z6938,(R u65 Z117 65)⟩,⟨Z937,Z4432,(R (R Z7825 u44 44) u108 108),Z937⟩,⟨Z1822,Z5058,Z1822,Z1822⟩,⟨(R u113 Z2538 113),Z5991,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3683,(R (R Z7140 u44 44) u108 108),(R u79 Z346 79)⟩,⟨Z1153,(R Z4618 u102 102),Z1153,Z1153⟩,⟨Z2004,Z5269,Z2004,Z2004⟩,⟨(R u63 Z2826 63),Z6194,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z565,Z3955,(R (R (R Z7315 u44 44) u88 88) u108 108),Z565⟩,⟨Z1364,(R (R Z4775 u72 72) u102 102),Z1364,Z1364⟩,⟨(R Z2158 u44 44),Z5604,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3068,Z6470,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z727 15),Z4142,(R (R (R Z7560 u44 44) u88 88) u108 108),(R u15 Z727 15)⟩,⟨(R u94 (R u90 Z1545 90) 94),(R Z4897 u72 72),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨Z2363,Z5772,Z2363,Z2363⟩,⟨(R u127 Z3250 127),Z6742,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z165,Z3540,Z6975,Z165⟩,⟨Z971,Z4482,Z971,Z971⟩,⟨Z1886,Z5152,Z1886,Z1886⟩,⟨(R u113 Z2574 113),(R Z6046 u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3738,Z7184,(R u65 Z434 65)⟩,⟨Z1188,Z4658,Z1188,Z1188⟩,⟨Z2034,Z5298,Z2034,Z2034⟩,⟨(R u120 (R Z2909 u88 88) 120),Z6260,(R u120 (R Z2909 u88 88) 120),(R u120 (R Z2909 u88 88) 120)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4006 u72 72),(R Z7404 u88 88),(R Z615 u108 108)⟩,⟨Z1403,(R Z4811 u72 72),Z1403,Z1403⟩,⟨(R Z2188 u108 108),Z5648,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3127 63),Z6563,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4182,Z7671,(R u79 Z749 79)⟩,⟨Z1631,Z4933,Z1631,Z1631⟩,⟨Z2393,(R Z5798 u102 102),Z2393,Z2393⟩,⟨(R u63 Z3270 63),(R Z6793 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33747 ok33747)
